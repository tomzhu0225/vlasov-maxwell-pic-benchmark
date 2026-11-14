"""Infer all three physical parameters from anonymous energy and axial-field measurements."""
import argparse
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path


def read(p):return json.loads(p.read_text())
def save(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def stringify(a):return [[str(x) for x in row] for row in a]
def qpair(z):return tuple(map(Q,z))


def reference(root,dest):
    from observable_solver import InitialEnergy
    sc=InitialEnergy(read(root/'reference-readout-02/initial-components.json'),
                     read(root/'exterior-shell-01/PHYSICAL_ACCURACY_CONTRACT.json'))
    d=read(root/'extended-readout-03/flux-bands.json')['endpoint'][-1]
    terms=[(-Q(b),-Q(a))for a,b in d]
    assert all(a>0 for a,b in terms)
    with (root/'probe-precision-01/n64.csv').open(newline='') as f:raw=list(csv.DictReader(f))
    mag={}
    for sign in [1,-1]:
        vals=[[Q(float(v[k]))*sign for k in ['low_T','high_T']]for v in raw if int(v['sign'])==sign]
        mag[str(sign)]=stringify([sorted(x)for x in vals])
    kinetic=[tuple(200000000000*sc.mc2*x for x in band) for band in sc.kinetic]
    save(dest,dict(field=stringify(sc.terms),kinetic=stringify(kinetic),decline=stringify(terms),probes=mag))


class Model:
    def __init__(self,ref):
        self.field=list(map(qpair,ref['field']))
        self.kinetic=list(map(qpair,ref['kinetic']))
        self.decline=list(map(qpair,ref['decline']))
        self.probes={k:list(map(qpair,v)) for k,v in ref['probes'].items()}
        assert all(0<a<=b for a,b in self.field+self.kinetic+self.decline)
        assert self.kinetic[0][1]<self.kinetic[1][0]

    @staticmethod
    def quadratic(terms,n,b,side):
        return terms[0][side]*n*n+terms[1][side]*n*b+terms[2][side]*b*b

    def D(self,n,b,side):return self.quadratic(self.decline,n,b,side)

    def H(self,n,b,f,side):
        return self.quadratic(self.field,n,b,side)+n*((1-f)*self.kinetic[0][side]+f*self.kinetic[1][side])

    def errors(self,meas,param):
        n=Q(param['number'])/200000000000;b=20*Q(param['tesla']);f=Q(param['hot_fraction'])
        bos=Q(0)
        for sign,trace in meas['probes_T'].items():
            for v,band in zip(trace,self.probes[sign],strict=True):
                y=Q(v)*int(sign)
                bos=max(bos,*[abs(y-n*x)/(n*x) for x in band])
        h=max(abs(Q(meas['initial_J'])-self.H(n,b,f,i)) for i in (0,1))
        d=max(abs(Q(meas['decline_J'])-self.D(n,b,i)) for i in (0,1))
        return [bos,h,d]


def train(m,obs,truth,protocol):
    errors={k:m.errors(v,truth[k]) for k,v in obs.items()}
    worst=[max(v[i] for v in errors.values()) for i in range(3)]
    grids=[[Q(s)/100 for s in protocol['magnet_thresholds_pct']],
           [Q(s,10**6) for s in protocol['initial_thresholds_uJ']],
           [Q(s,10**6) for s in protocol['decline_thresholds_uJ']]]
    eps=[next(v for v in c if v>=w) for w,c in zip(worst,grids)]
    return dict(budgets=list(map(str,eps)),maxima=list(map(str,worst)),per_case={k:list(map(str,v)) for k,v in errors.items()})


def lower_endpoint(fn,value,l,h,iterations=32):
    # First x with fn(x)>=value. Returning the lower bisection endpoint
    # encloses the inverse even when the rational root is not representable.
    if fn(h)<value:return None
    if fn(l)>=value:return l
    for _ in range(iterations):
        mid=(l+h)/2
        if fn(mid)<value:l=mid
        else:h=mid
    return l


def upper_endpoint(fn,value,l,h,iterations=32):
    if fn(l)>value:return None
    if fn(h)<=value:return h
    for _ in range(iterations):
        mid=(l+h)/2
        if fn(mid)>value:h=mid
        else:l=mid
    return h


def infer(model,data,budgets,strips=128,magnetic=True):
    eb,eh,ed=map(Q,budgets);H,D=Q(data['initial_J']),Q(data['decline_J'])
    nl,nh=Q(1,2),Q(1)
    if magnetic:
        for sign,trace in data['probes_T'].items():
            for val,(lo,hi) in zip(trace,model.probes[sign],strict=True):
                y=int(sign)*Q(val)
                nl=max(nl,y/((1+eb)*hi));nh=min(nh,y/((1-eb)*lo))
    if nh<nl:return None
    cut=[nl+(nh-nl)*j/strips for j in range(strips+1)]
    boxes=[]
    for a,z in zip(cut,cut[1:]):
        args=(Q(1,2),Q(1))
        bl=lower_endpoint(lambda b:model.D(z,b,1),D-ed,*args)
        bh=upper_endpoint(lambda b:model.D(a,b,0),D+ed,*args)
        if bl is None or bh is None or bl>bh:continue
        lo=lower_endpoint(lambda b:model.H(z,b,Q(3,5),1),H-eh,bl,bh)
        hi=upper_endpoint(lambda b:model.H(a,b,Q(2,5),0),H+eh,bl,bh)
        if lo is None or hi is None or lo>hi:continue
        fl=max(Q(2,5),(H-eh-model.H(z,hi,0,1))/(z*(model.kinetic[1][1]-model.kinetic[0][1])))
        fh=min(Q(3,5),(H+eh-model.H(a,lo,0,0))/(a*(model.kinetic[1][0]-model.kinetic[0][0])))
        if fl<=fh:boxes.append(((a,z),(lo,hi),(fl,fh)))
    if not boxes:return None
    ans=[(min(row[i][0] for row in boxes),max(row[i][1] for row in boxes)) for i in range(3)]
    return dict(normalized_outer_intervals=stringify(ans),accepted_strips=len(boxes),charge_partition=strips)


def main():
    p=argparse.ArgumentParser(description=__doc__);sp=p.add_subparsers(dest='action',required=True)
    q=sp.add_parser('reference');q.add_argument('root',type=Path);q.add_argument('output',type=Path)
    q=sp.add_parser('train')
    for n in ['reference','records','known_corners','protocol','output']:q.add_argument(n,type=Path)
    q=sp.add_parser('estimate')
    for n in ['reference','records','budgets','output']:q.add_argument(n,type=Path)
    q.add_argument('--energy-only',action='store_true');q.add_argument('--strips',type=int,default=128)
    q=sp.add_parser('reveal')
    for n in ['estimates','records','key','reference','budgets','protocol','output']:q.add_argument(n,type=Path)
    a=p.parse_args()
    if a.action=='reference':reference(a.root,a.output);return
    m=Model(read(a.reference));obs=read(a.records)
    if a.action=='train':
        save(a.output,train(m,obs,read(a.known_corners),read(a.protocol)));return
    if a.action=='estimate':
        if a.output.exists():raise FileExistsError(a.output)
        eps=read(a.budgets)['budgets'];ans={k:infer(m,d,eps,a.strips,not a.energy_only) for k,d in obs.items()}
        save(a.output,dict(estimates=ans,measurement_sha256=digest(a.records),reference_sha256=digest(a.reference),
            budgets_sha256=digest(a.budgets)));return
    est=read(a.estimates);eps=tuple(map(Q,read(a.budgets)['budgets']))
    assert read(a.protocol)['truth_sha256']==digest(a.key) and est['measurement_sha256']==digest(a.records)
    key=read(a.key)['params'];result=[]
    for k,tr in key.items():
        x=Q(tr['number'])/200000000000,20*Q(tr['tesla']),Q(tr['hot_fraction'])
        err=m.errors(obs[k],tr);v=est['estimates'][k]
        intervals=list(map(qpair,v['normalized_outer_intervals'])) if v else []
        result.append(dict(case=k,eligible=all(y<=b for y,b in zip(err,eps)),errors=list(map(str,err)),
            contains_all=bool(v) and all(l<=a<=h for (l,h),a in zip(intervals,x)),
            widths_normalized=[float(h-l) for l,h in intervals],truth=list(map(str,x))))
    save(a.output,dict(cases=result,all_covered=sum(v['contains_all'] for v in result),
        all_eligible=sum(v['eligible'] for v in result),frozen_estimates_sha256=digest(a.estimates)))
    print([(v['case'],v['eligible'],v['contains_all'],v['widths_normalized']) for v in result])


if __name__=='__main__':main()

import CertifiedExteriorReference
import OAI.Analysis.VlasovMaxwell.Geometry.CrossCLM

noncomputable section
open Set MeasureTheory OAI.RVM CertifiedExteriorReference
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CertifiedRigidMaxwell

def electricOp (b : Vec) : Vec →L[ℝ] Vec :=
  -(ContinuousLinearMap.id ℝ Vec)+(innerSL ℝ b).smulRight b
def magneticOp (b : Vec) : Vec →L[ℝ] Vec := -crossCLM b
def displacement (b : Vec) : (ℝ × Vec) →L[ℝ] Vec :=
  (ContinuousLinearMap.snd ℝ ℝ Vec)-(ContinuousLinearMap.fst ℝ ℝ Vec).smulRight b
def translating (L : Vec →L[ℝ] Vec) (g : Vec → Vec) (b : Vec) : Field := L ∘ g ∘ displacement b
def charge (b : Vec) (H : Vec →L[ℝ] Vec) : ℝ := dot b (H b)-∑ i : Fin 3, H (basis i) i
def source (g : Vec → Vec) (b : Vec) (x : Vec) := charge b (fderiv ℝ g x)
def field (g : Vec → Vec) (b : Vec) : Electromagnetic :=
  ⟨translating (electricOp b) g b,translating (magneticOp b) g b,
    fun p => (source g b (displacement b p)) • b⟩

theorem electric_apply (b v : Vec) : electricOp b v = -v+dot b v • b := by
  simp [electricOp,dot_eq_inner]
theorem magnetic_apply (b v : Vec) : magneticOp b v = -cross b v := rfl

def curlLinear (H : Vec →L[ℝ] Vec) : Vec := WithLp.toLp 2
  ![H (basis 1) 2-H (basis 2) 1,H (basis 2) 0-H (basis 0) 2,H (basis 0) 1-H (basis 1) 0]

private theorem expand (H : Vec →L[ℝ] Vec) (b : Vec) (i : Fin 3) :
    H b i=∑ j : Fin 3,b j*H (basis j) i :=
  clm_sum_basis ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).comp H) b

theorem rigid_identities (b : Vec) (H : Vec →L[ℝ] Vec)
    (sym : ∀ i j : Fin 3, H (basis i) j=H (basis j) i) :
    electricOp b (H (-b))-curlLinear ((magneticOp b).comp H)= -(charge b H • b) ∧
    magneticOp b (H (-b))+curlLinear ((electricOp b).comp H)=0 := by
  have s10 := sym 1 0
  have s20 := sym 2 0
  have s21 := sym 2 1
  constructor <;> ext i <;> fin_cases i <;>
    simp [curlLinear,charge,ContinuousLinearMap.comp_apply,electric_apply,magnetic_apply,dot,cross,
      Fin.sum_univ_three,expand H b,PiLp.add_apply,PiLp.neg_apply,PiLp.sub_apply,PiLp.smul_apply,
      s10,s20,s21] <;> ring

theorem translating_time (L : Vec →L[ℝ] Vec) {g : Vec → Vec} (hg : Differentiable ℝ g)
    (b : Vec) (t : ℝ) (x : Vec) :
    deriv (fun u => translating L g b (u,x)) t=L (fderiv ℝ g (displacement b (t,x)) (-b)) := by
  have line : HasDerivAt (fun u : ℝ => x-u • b) (-b) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const b) using 1 <;> simp [Pi.sub_def]
  exact (L.hasFDerivAt.comp_hasDerivAt t ((hg _).hasFDerivAt.comp_hasDerivAt t line)).deriv

theorem translating_curl (L : Vec →L[ℝ] Vec) {g : Vec → Vec} (hg : Differentiable ℝ g)
    (b : Vec) (t : ℝ) (x : Vec) :
    curl (fun y => translating L g b (t,y)) x=curlLinear (L.comp (fderiv ℝ g (displacement b (t,x)))) := by
  have hshift : HasFDerivAt (fun y : Vec => y-t • b) (ContinuousLinearMap.id ℝ Vec) x := by
    simpa using (hasFDerivAt_id x).sub_const (t • b)
  have components (i j : Fin 3) :
      spatialPartial (fun y => translating L g b (t,y) i) x j=L (fderiv ℝ g (displacement b (t,x)) (basis j)) i := by
    let co := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i
    have HD := co.hasFDerivAt.comp x (L.hasFDerivAt.comp x ((hg _).hasFDerivAt.comp x hshift))
    unfold spatialPartial
    change fderiv ℝ (co ∘ L ∘ g ∘ (fun y : Vec => y-t • b)) x (basis j)=_
    rw [HD.fderiv]
    rfl
  simp only [curl,curlLinear,components,ContinuousLinearMap.comp_apply]

theorem gradient_symmetric {phi : Vec → ℝ} (hf : ContDiff ℝ ∞ phi) (x : Vec) (i j : Fin 3) :
    fderiv ℝ (gradient phi) x (basis i) j=fderiv ℝ (gradient phi) x (basis j) i := by
  have h (i j : Fin 3) : fderiv ℝ (gradient phi) x (basis i) j=
      spatialPartial (fun y => spatialPartial phi y j) x i := by
    have eq : (fun y => spatialPartial phi y j)=(fun y => gradient phi y j) := by
      funext y;exact (gradient_apply _ _ _).symm
    rw [eq]
    let co := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) j
    change _=fderiv ℝ (co ∘ gradient phi) x (basis i)
    rw [fderiv_comp x co.differentiableAt ((contDiff_gradient hf).differentiable (by simp) x),co.fderiv]
    rfl
  rw [h i j,h j i,spatialPartial_comm hf]

theorem gradient_regular {phi : Vec → ℝ} (hf : ContDiff ℝ ∞ phi) (b : Vec) :
    Regular (field (gradient phi) b) := by
  let g := gradient phi
  have hg : ContDiff ℝ ∞ g := contDiff_gradient hf
  have dg := hg.differentiable (by simp)
  have smooth (L : Vec →L[ℝ] Vec) : ContDiff ℝ 1 (translating L g b) :=
    L.contDiff.comp ((hg.of_le (by simp)).comp (displacement b).contDiff)
  have dcont := hg.continuous_fderiv (by simp)
  have sc : Continuous (source g b) := by
    have hq (v : Vec) : Continuous (fun x => fderiv ℝ g x v) := dcont.clm_apply continuous_const
    unfold source charge
    simp_rw [dot_eq_inner]
    exact (continuous_const.inner (hq b)).sub (continuous_finsetSum _ (fun i _ =>
      (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).continuous.comp (hq (basis i))))
  refine ⟨(smooth _).contDiffOn,(smooth _).contDiffOn,fun _ _ => ((sc.comp (displacement b).continuous).smul continuous_const).continuousOn,?_,?_⟩
  · intro t _ x
    change deriv (fun u => translating (electricOp b) g b (u,x)) t-curl (fun y => translating (magneticOp b) g b (t,y)) x=_
    rw [translating_time _ dg,translating_curl _ dg]
    exact (rigid_identities b _ (gradient_symmetric hf _)).1
  · intro t _ x
    change deriv (fun u => translating (magneticOp b) g b (u,x)) t+curl (fun y => translating (electricOp b) g b (t,y)) x=_
    rw [translating_time _ dg,translating_curl _ dg]
    exact (rigid_identities b _ (gradient_symmetric hf _)).2

end CertifiedRigidMaxwell

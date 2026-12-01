"""Part 1: Rigorous python-flint (Arb) outward enclosures for Pilot 4 (0%-free-pulse pair plasma)."""
import argparse
from fractions import Fraction as F
import json
import math
from pathlib import Path
import sys
import time
from flint import arb, acb, ctx

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from flint_cert_core import (
    acb_sq_tight, arb_to_dict, certify_2d_panel, certify_3d_panel,
)


def _double_fact(n):
    r = 1
    for j in range(n, 0, -2):
        r *= j
    return r


def build_pilot4_context(K=14):
    """Certify exact moments (beta_x, <gamma>, <gamma-1>) and solid-harmonic multipole tables."""
    ctx.dps = 34
    p0 = acb(1)
    ap_m = acb(4) / 10
    zr_exact = arb(21) * arb.pi() / arb(2048)
    pi_half = acb.pi() / 2

    def int_g(t, a):
        st = t.sin(); ct = t.cos(); r = st
        A = 1 + (p0 + ap_m * r) ** 2; B = 1 + (p0 - ap_m * r) ** 2
        sa = A.sqrt(analytic=a); sb = B.sqrt(analytic=a)
        return (ct ** 10) * (st ** 2) * (acb(2) / 3) * (A + sa * sb + B) / (sa + sb)

    def int_vx(t, a):
        st = t.sin(); ct = t.cos(); r = st
        A = 1 + (p0 + ap_m * r) ** 2; B = 1 + (p0 - ap_m * r) ** 2
        sa = A.sqrt(analytic=a); sb = B.sqrt(analytic=a)
        return (ct ** 10) * (st ** 2) * (5 * p0 ** 2 - 1 - ap_m ** 2 * r ** 2 + sa * sb) / (3 * p0 * (sa + sb))

    g_mean = (acb.integral(int_g, 0, pi_half, rel_tol=1e-28) / acb(zr_exact)).real
    beta_x = (acb.integral(int_vx, 0, pi_half, rel_tol=1e-28) / acb(zr_exact)).real
    k_mean = g_mean - arb(1)

    C = arb(299792458)
    QE = arb("1.602176634e-19")
    EPS = arb("8.8541878188e-12")
    ME = arb("9.1093837139e-31")
    LENGTH = arb(1) / arb(1000)
    det = arb(1) - beta_x ** 2
    gamma_b = arb(1) / det.sqrt()
    c_foc2 = (gamma_b * arb(20)) ** 2 - arb(16) ** 2
    pref = arb("1e12") * QE * gamma_b / (arb(4) * arb.pi() * EPS * C * LENGTH ** 2)
    fac_flux = EPS * C ** 2 * LENGTH ** 3 * pref ** 2 * beta_x

    # Exact rational Legendre polynomials P_0 .. P_{2K-1} and multipole coefficients d_k, c_k
    P_poly = [[F(1)], [F(0), F(1)]]
    for n in range(2, 2 * K):
        p_prev, p_pp = P_poly[-1], P_poly[-2]
        cur = [F(0)] * (n + 1)
        for i, c in enumerate(p_prev):
            cur[i + 1] += F(2 * n - 1, n) * c
        for i, c in enumerate(p_pp):
            cur[i] -= F(n - 1, n) * c
        P_poly.append(cur)
    d_k_f = [F(1)]
    for j in range(K):
        d_k_f.append(d_k_f[-1] * F(2 * j + 3, 2 * j + 14))
    c_k_f = [d_k_f[k] / (2 * k + 1) for k in range(K + 1)]

    q1_arb, qp_arb, q1_abs, qp_abs = [], [], [], []
    for k in range(K):
        poly = P_poly[2 * k + 1]
        q1 = [d_k_f[k] * poly[2 * m + 1] for m in range(k + 1)]
        qp = [c_k_f[k] * (2 * m + 1) * poly[2 * m + 1] for m in range(k + 1)]
        q1_arb.append([arb(v.numerator) / arb(v.denominator) for v in q1])
        qp_arb.append([arb(v.numerator) / arb(v.denominator) for v in qp])
        q1_abs.append([abs(arb(v.numerator) / arb(v.denominator)) for v in q1])
        qp_abs.append([abs(arb(v.numerator) / arb(v.denominator)) for v in qp])

    return dict(
        K=K, beta_x=beta_x, g_mean=g_mean, k_mean=k_mean,
        C=C, QE=QE, EPS=EPS, ME=ME, LENGTH=LENGTH,
        gamma_b=gamma_b, c_foc2=c_foc2, pref=pref, fac_flux=fac_flux,
        d_k_f=d_k_f, c_k_f=c_k_f, q1_arb=q1_arb, qp_arb=qp_arb,
        q1_abs=q1_abs, qp_abs=qp_abs,
    )


def eval_real_e1_ip(ctx_d, x1, rp2):
    gb, cf2, K = ctx_d["gamma_b"], ctx_d["c_foc2"], ctx_d["K"]
    q1_a, qp_a = ctx_d["q1_arb"], ctx_d["qp_arb"]
    tx1 = gb * x1
    r2 = tx1 * tx1 + rp2
    r = r2.sqrt()
    u = (tx1 * tx1) / r2
    inv_r2 = arb(1) / r2
    q = cf2 * inv_r2
    s1 = arb(0); sp = arb(0); qk = arb(1)
    for k in range(K):
        v1 = q1_a[k][-1]; vp = qp_a[k][-1]
        for m in range(k - 1, -1, -1):
            v1 = v1 * u + q1_a[k][m]
            vp = vp * u + qp_a[k][m]
        s1 += qk * v1; sp += qk * vp; qk *= q
    inv_r3 = inv_r2 / r
    return x1 * s1 * inv_r3, sp * inv_r3


def bound_complex_e1_ip(ctx_d, x1_c, rp2_c):
    gb, cf2, K = ctx_d["gamma_b"], ctx_d["c_foc2"], ctx_d["K"]
    q1_b, qp_b = ctx_d["q1_abs"], ctx_d["qp_abs"]
    tx1 = acb(gb) * x1_c
    r2 = acb_sq_tight(tx1) + rp2_c
    assert r2.real > 0, f"r2 crossed branch cut: {r2}"
    r_lo = r2.real.lower().sqrt()
    assert r_lo > 0
    inv_r2_hi = (arb(1) / (r_lo * r_lo)).upper()
    inv_r3_hi = (inv_r2_hi / r_lo).upper()
    u_hi = ((abs(tx1).upper() ** 2) * inv_r2_hi).upper()
    q_hi = (cf2.upper() * inv_r2_hi).upper()
    s1_hi = arb(0); sp_hi = arb(0); qk = arb(1)
    for k in range(K):
        v1 = q1_b[k][-1]; vp = qp_b[k][-1]
        for m in range(k - 1, -1, -1):
            v1 = v1 * u_hi + q1_b[k][m]
            vp = vp * u_hi + qp_b[k][m]
        s1_hi += qk * v1; sp_hi += qk * vp; qk *= q_hi
    return (abs(x1_c).upper() * s1_hi * inv_r3_hi).upper(), (sp_hi * inv_r3_hi).upper()


def eval_certified_probe_e(ctx_d, x1, x2, x3):
    """Evaluate exact E_aniso (T = E/c) for unit N_s=1e12 with rigorous multipole tail."""
    gb, cf2, K = ctx_d["gamma_b"], ctx_d["c_foc2"], ctx_d["K"]
    rp2 = x2 * x2 + x3 * x3
    e1_p, ip_p = eval_real_e1_ip(ctx_d, x1, rp2)
    r2 = (gb * x1) ** 2 + rp2
    r = r2.sqrt()
    q = cf2 / r2
    assert q.upper() < 1
    dK = arb(ctx_d["d_k_f"][K].numerator) / arb(ctx_d["d_k_f"][K].denominator)
    tail1 = (dK * (q ** K) / ((arb(1) - q) * gb * r2)).abs_upper()
    tailp = (dK * (q ** K) * (arb(K + 1) / (arb(1) - q) + q / (arb(1) - q) ** 2) / (r2 * r)).abs_upper()
    pref = ctx_d["pref"]
    return (pref * (e1_p + arb(0, tail1)),
            pref * x2 * (ip_p + arb(0, tailp)),
            pref * x3 * (ip_p + arb(0, tailp)))


def ferrers_crosscheck(ctx_d, x1, x2, x3):
    """Independent 1D Chandrasekhar-Ferrers acb.integral cross-check (analytic=a)."""
    gb = ctx_d["gamma_b"]; a1_sq = acb((gb * arb(20)) ** 2); ap_sq = acb(arb(16) ** 2)
    tx1_sq = acb((gb * x1) ** 2); rp2 = acb(x2 * x2 + x3 * x3)
    b_c = (a1_sq + ap_sq) - (tx1_sq + rp2)
    c_c = a1_sq * ap_sq - tx1_sq * ap_sq - rp2 * a1_sq
    lam = (-b_c + (b_c * b_c - 4 * c_c).sqrt()) / 2
    L1 = a1_sq + lam; Lp = ap_sq + lam; dL = L1 - Lp
    c1 = Lp * tx1_sq / L1; c2 = rp2 / Lp
    pi_half = acb.pi() / 2
    b_norm = arb(21) * arb.pi() / arb(1024)
    sc = ctx_d["pref"] / b_norm

    def f1(th, a):
        st = th.sin(); ct = th.cos(); v = st * st; den = Lp + dL * v; q = c1 / den + c2
        return 2 * (ct ** 10) * (q ** 4) * q.sqrt(analytic=a) * v / (den * den.sqrt(analytic=a))

    def fp(th, a):
        st = th.sin(); ct = th.cos(); v = st * st; den = Lp + dL * v; q = c1 / den + c2
        return 2 * (ct ** 10) * (q ** 4) * q.sqrt(analytic=a) * v / (Lp * den.sqrt(analytic=a))

    i1 = acb.integral(f1, 0, pi_half, rel_tol=1e-22).real
    ip = acb.integral(fp, 0, pi_half, rel_tol=1e-22).real
    return sc * x1 * i1, sc * x2 * ip, sc * x3 * ip


def certify_pilot4_box_ub0(ctx_d):
    r"""Certify exact box magnetic energy U_B(D,0) = U_B(R^3) - U_B(R^3 \ D) for unit N_s=1e12."""
    bx, gb, cf2, K = ctx_d["beta_x"], ctx_d["gamma_b"], ctx_d["c_foc2"], ctx_d["K"]
    EPS, C, QE, LENGTH, pref = ctx_d["EPS"], ctx_d["C"], ctx_d["QE"], ctx_d["LENGTH"], ctx_d["pref"]
    a1_m = arb(20) * LENGTH; ap_m = arb(16) * LENGTH
    i_rad = (arb((math.factorial(6) * 64) ** 2 * (2 ** 12) * math.factorial(11))
             / (arb(_double_fact(11) ** 2 * _double_fact(23)) * arb.pi()))
    alpha = ap_m / (gb * a1_m)
    e2 = acb(arb(1) - alpha ** 2)
    i_ang = (2 * acb.integral(lambda m, a: (1 - m * m) / (1 - e2 * m * m) ** 2, 0, 1, rel_tol=1e-26)).real
    ub_whole = (bx ** 2 * (arb("1e12") * QE) ** 2 / (arb(2) * arb.pi() ** 2 * EPS * a1_m)) * i_rad * i_ang

    # Exterior 6-pyramid integral: exact closed-form integration in s in (0,1], 2D certified GL on [0,1]^2!
    qp_a, qp_b = ctx_d["qp_arb"], ctx_d["qp_abs"]

    def ext_r(d1, d2, d3):
        rd2 = (gb * d1) ** 2 + d2 * d2 + d3 * d3
        u = (gb * d1) ** 2 / rd2
        q0 = cf2 / (arb(6400) * rd2)
        a_c, qpow = [], arb(1)
        for k in range(K):
            vp = qp_a[k][-1]
            for m in range(k - 1, -1, -1):
                vp = vp * u + qp_a[k][m]
            a_c.append(vp * qpow); qpow *= q0
        s_int = sum(a_c[j] * a_c[l] / arb(2 * (j + l) + 1) for j in range(K) for l in range(K))
        return (d2 * d2 + d3 * d3) * s_int / (rd2 ** 3)

    def ext_b(d1, d2, d3):
        tx1 = acb(gb) * d1
        rd2 = acb_sq_tight(tx1) + acb_sq_tight(d2) + acb_sq_tight(d3)
        assert rd2.real > 0, f"Exterior pyramid Rd2 crossed branch cut: {rd2}"
        rd2_lo = rd2.real.lower()
        assert rd2_lo > 0
        u_hi = (abs(tx1).upper() ** 2 / rd2_lo).upper()
        q0_hi = (cf2.upper() / (arb(6400) * rd2_lo)).upper()
        a_hi, qpow = [], arb(1)
        for k in range(K):
            vp = qp_b[k][-1]
            for m in range(k - 1, -1, -1):
                vp = vp * u_hi + qp_b[k][m]
            a_hi.append((vp * qpow).upper()); qpow = (qpow * q0_hi).upper()
        s_hi = sum((a_hi[j] * a_hi[l] / arb(2 * (j + l) + 1) for j in range(K) for l in range(K)), arb(0))
        d23_hi = abs(acb_sq_tight(d2) + acb_sq_tight(d3)).upper()
        return (d23_hi * s_hi / (rd2_lo ** 3)).upper()

    ix, _, _ = certify_2d_panel(lambda d2, d3: ext_r(arb(1), d2, d3),
                                lambda d2, d3: ext_b(acb(1), d2, d3),
                                [(arb(0), arb(1)), (arb(0), arb(1))], (24, 24), ("1.8", "1.8"), (4, 4))
    iy, _, _ = certify_2d_panel(lambda d1, d3: ext_r(d1, arb(1), d3),
                                lambda d1, d3: ext_b(d1, acb(1), d3),
                                [(arb(0), arb(1)), (arb(0), arb(1))], (24, 24), ("1.8", "1.8"), (4, 4))
    # Rigorous multipole tail on exterior R^3 \ D (r >= 80 mm everywhere!)
    dK = arb(ctx_d["d_k_f"][K].numerator) / arb(ctx_d["d_k_f"][K].denominator)
    q_max = (cf2 / arb(6400)).upper()
    tail_s = (dK * (q_max ** K) * (arb(K + 1) / (1 - q_max) + q_max / (1 - q_max) ** 2)).abs_upper()
    s_max = (arb(1) / (arb(1) - q_max) ** 2).upper() * arb(2)
    tail_ext_rad = (arb(2) * EPS * C ** 2 * LENGTH ** 3 * bx ** 2 * pref ** 2 / arb(80)
                    * arb(24) * arb(2) * (arb(2) * s_max * tail_s + tail_s ** 2) / arb(2 * K + 1)).abs_upper()
    fac_ext = arb(2) * EPS * C ** 2 * LENGTH ** 3 * bx ** 2 * pref ** 2 / arb(80)
    ub_ext = fac_ext * (arb(8) * ix + arb(16) * iy) + arb(0, tail_ext_rad)
    return ub_whole, ub_ext, ub_whole - ub_ext


def certify_pilot4_all(out_path=None):
    t0 = time.perf_counter()
    ctx_d = build_pilot4_context(K=14)
    bx, gb, cf2, K = ctx_d["beta_x"], ctx_d["gamma_b"], ctx_d["c_foc2"], ctx_d["K"]
    fac_flux = ctx_d["fac_flux"]; bx_c = acb(bx)

    # 1. Cross-check multipole vs independent 1D Chandrasekhar-Ferrers at 3 points
    xchecks = []
    for pt in [(55, 50, 20), (70, 50, 20), (32, 20, 10)]:
        em = eval_certified_probe_e(ctx_d, arb(pt[0]), arb(pt[1]), arb(pt[2]))
        ef = ferrers_crosscheck(ctx_d, arb(pt[0]), arb(pt[1]), arb(pt[2]))
        overlaps = [bool(a.overlaps(b)) for a, b in zip(em, ef)]
        assert all(overlaps), f"Multipole vs Ferrers disjoint at {pt}"
        max_rad = max(float(a.rad().upper()) for a in em)
        xchecks.append(dict(point_mm=list(pt), overlaps=overlaps, max_multipole_rad_T=max_rad))

    # 2. Initial box magnetic energy U_B(D, 0)
    ub_whole, ub_ext, ub_box = certify_pilot4_box_ub0(ctx_d)

    # 3. All 12 cumulative 6-face Poynting flux bins (ct = 0, 4, ..., 48 mm)
    def fx_r(y, z, ct):
        rp2 = y * y + z * z
        _, ipm = eval_real_e1_ip(ctx_d, arb(80) - bx * ct, rp2)
        _, ipp = eval_real_e1_ip(ctx_d, arb(80) + bx * ct, rp2)
        return rp2 * (ipm * ipm - ipp * ipp)

    def fx_b(y, z, ct):
        rp2 = acb_sq_tight(y) + acb_sq_tight(z)
        _, ipm = bound_complex_e1_ip(ctx_d, acb(80) - bx_c * ct, rp2)
        _, ipp = bound_complex_e1_ip(ctx_d, acb(80) + bx_c * ct, rp2)
        return (abs(rp2).upper() * (ipm * ipm + ipp * ipp)).upper()

    def fy_r(x1, x3, ct):
        rp2 = arb(6400) + x3 * x3
        e1m, ipm = eval_real_e1_ip(ctx_d, x1 - bx * ct, rp2)
        e1p, ipp = eval_real_e1_ip(ctx_d, x1 + bx * ct, rp2)
        return -arb(80) * (e1m - e1p) * (ipm + ipp)

    def fy_b(x1, x3, ct):
        rp2 = acb(6400) + acb_sq_tight(x3)
        e1m, ipm = bound_complex_e1_ip(ctx_d, x1 - bx_c * ct, rp2)
        e1p, ipp = bound_complex_e1_ip(ctx_d, x1 + bx_c * ct, rp2)
        return (arb(80) * (e1m + e1p) * (ipm + ipp)).upper()

    dK = arb(ctx_d["d_k_f"][K].numerator) / arb(ctx_d["d_k_f"][K].denominator)
    r_min_x = (gb * (arb(80) - bx * arb(48))).lower()
    q_max_x = (cf2 / (r_min_x ** 2)).upper()
    tail_ip_x = (dK * (q_max_x ** K) * (arb(K + 1) / (1 - q_max_x) + q_max_x / (1 - q_max_x) ** 2) / (r_min_x ** 3)).abs_upper()
    _, ip_rx = bound_complex_e1_ip(ctx_d, acb(arb(80) - bx * arb(24, 24)), acb(arb(6400, 6400)))
    tail_x_pm = (arb(8) * fac_flux * arb(6400) * arb(12800) * (arb(4) * ip_rx * tail_ip_x + arb(2) * tail_ip_x ** 2)).abs_upper()
    r_min_y = arb(80); q_max_y = (cf2 / arb(6400)).upper()
    tail_e1_y = (dK * (q_max_y ** K) / ((1 - q_max_y) * gb * arb(6400))).abs_upper()
    tail_ip_y = (dK * (q_max_y ** K) * (arb(K + 1) / (1 - q_max_y) + q_max_y / (1 - q_max_y) ** 2) / (arb(80) ** 3)).abs_upper()
    e1_ry, ip_ry = bound_complex_e1_ip(ctx_d, acb(arb(0, 115)), acb(arb(9600, 3200)))
    tail_y_pm = (arb(16) * fac_flux * arb(6400) * arb(80) * (arb(4) * tail_e1_y * ip_ry + arb(4) * e1_ry * tail_ip_y + arb(4) * tail_e1_y * tail_ip_y)).abs_upper()

    panels = [(arb(0), arb(40)), (arb(40), arb(80))]
    flux_cum = {"0.0": arb_to_dict(arb(0))}
    cum = arb(0)
    for j in range(12):
        tl, th = arb(4 * j), arb(4 * (j + 1))
        # Use tight rho_t=3.0, Nt=12 on final bins so radius stays <= 1e-10 mJ throughout!
        rt = "3.0" if j >= 10 else "3.5"
        ns = (20, 20, 12) if j >= 10 else (18, 18, 10)
        ix = (certify_3d_panel(fx_r, fx_b, [(arb(0), arb(40)), (arb(0), arb(40)), (tl, th)], ns, ("2.0", "2.0", rt), (3, 3, 2))[0]
              + certify_3d_panel(fx_r, fx_b, [(arb(40), arb(80)), (arb(40), arb(80)), (tl, th)], ns, ("2.0", "2.0", rt), (3, 3, 2))[0]
              + arb(2) * certify_3d_panel(fx_r, fx_b, [(arb(0), arb(40)), (arb(40), arb(80)), (tl, th)], ns, ("2.0", "2.0", rt), (3, 3, 2))[0])
        iy = sum((certify_3d_panel(fy_r, fy_b, [p1, p3, (tl, th)], ns, ("2.0", "2.0", rt), (3, 3, 2))[0]
                  for p1 in panels for p3 in panels), arb(0))
        cum += -arb(8) * fac_flux * ix - arb(16) * fac_flux * iy + arb(0, arb(4) * (tail_x_pm + tail_y_pm))
        flux_cum[f"{float(4*(j+1)):.1f}"] = arb_to_dict(cum)

    # 4. All exterior probe intervals (unit N_s=1e12)
    pts = {"p_pos": (55, 50, 20), "p_neg": (-55, -50, -20),
           "q_pos": (70, 50, 20), "q_neg": (-70, -50, -20), "r_in": (32, 20, 10)}
    probes = {}
    for ct_i in range(0, 49, 4):
        ct = arb(ct_i); row = {}
        for tag, (px, py, pz) in pts.items():
            # Multipole + tail holds strictly whenever (c_foc/r)^2 < 0.5; fall back to exact 1D Ferrers for post-causal r_in
            def _eval_pt(x1):
                r2 = (gb * x1) ** 2 + arb(py * py + pz * pz)
                if (cf2 / r2).upper() < arb(1) / 2:
                    return eval_certified_probe_e(ctx_d, x1, arb(py), arb(pz))
                return ferrers_crosscheck(ctx_d, x1, arb(py), arb(pz))
            ep = _eval_pt(arb(px) - bx * ct)
            em = _eval_pt(arb(px) + bx * ct)
            row[f"Ex_{tag}_V_m"] = arb_to_dict((ep[0] - em[0]) * ctx_d["C"])
            row[f"Bz_{tag}_T"] = arb_to_dict(bx * (ep[1] + em[1]))
        probes[f"{float(ct_i):.1f}"] = row

    res = dict(
        method="python-flint (Arb 0.8.0) Chandrasekhar-Ferrers + K=14 solid-harmonic multipole + 3D Bernstein-ellipse GL",
        wall_seconds=float(time.perf_counter() - t0),
        moments=dict(beta_x=arb_to_dict(bx), gamma_mean=arb_to_dict(ctx_d["g_mean"]),
                     k_mean=arb_to_dict(ctx_d["k_mean"])),
        ferrers_crosscheck=xchecks,
        unit_Ns1e12_UB0_J=dict(whole_space=arb_to_dict(ub_whole), exterior=arb_to_dict(ub_ext),
                               box_D=arb_to_dict(ub_box)),
        unit_Ns1e12_six_face_dH_J=flux_cum,
        unit_Ns1e12_probes=probes,
    )
    if out_path is not None:
        Path(out_path).write_text(json.dumps(res, indent=2) + "\n")
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "flint_pilot4_enclosures.json")
    a = ap.parse_args()
    r = certify_pilot4_all(a.out)
    print(f"Pilot 4 Arb enclosures certified in {r['wall_seconds']:.2f}s:")
    print(f"  UB(D,0)  = {r['unit_Ns1e12_UB0_J']['box_D']['mid_f64']*1e3:.12f} +/- {r['unit_Ns1e12_UB0_J']['box_D']['rad_f64']*1e3:.2e} mJ")
    d48 = r["unit_Ns1e12_six_face_dH_J"]["48.0"]
    print(f"  dH(48mm) = {d48['mid_f64']*1e3:.12f} +/- {d48['rad_f64']*1e3:.2e} mJ")

"""Part 2: Rigorous python-flint (Arb) outward enclosures for the TE_01 strongly absorbing laser-plasma."""
import argparse
import json
from pathlib import Path
import sys
import time
from flint import arb, acb, ctx

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from flint_cert_core import acb_sq_tight, arb_to_dict, certify_3d_panel


def _f_derivs(r, u, s, is_acb=False):
    q = r + s
    q2 = acb_sq_tight(q) if is_acb else q * q
    E = (-q2 / 2).exp()
    one = acb(1) if is_acb else arb(1)
    inv_r = one / r
    inv_u = one / u
    inv_r3 = inv_r * inv_u
    inv_r5 = inv_r3 * inv_u
    w = r * q
    fu = -(w + 1) * E * inv_r3 / 4
    fuu = (w * w + 3 * w + 3 - u) * E * inv_r5 / 8
    fus = ((w + 1) * q - r) * E * inv_r3 / 4
    return fu, fuu, fus


def te01_fields_closed(x, y, z, tau, a0_v, is_acb=False):
    """Exact closed-form Gaussian exterior solution of TE_01 free Maxwell evolution."""
    if is_acb:
        xy2 = acb_sq_tight(x) + acb_sq_tight(y)
        u = xy2 + acb_sq_tight(z)
        assert u.real > 0, f"u crossed branch cut: {u}"
    else:
        xy2 = x * x + y * y
        u = xy2 + z * z
    r = u.sqrt()
    fu_m, fuu_m, fus_m = _f_derivs(r, u, -tau, is_acb)
    fu_p, fuu_p, fus_p = _f_derivs(r, u, tau, is_acb)
    gu = fu_m - fu_p
    guu = fuu_m - fuu_p
    gut = -fus_m - fus_p
    ex = a0_v * 4 * x * z * guu
    ey = a0_v * 4 * y * z * guu
    ez = a0_v * (-4 * gu - 4 * xy2 * guu)
    bx = a0_v * 2 * y * gut
    by = -a0_v * 2 * x * gut
    bz = acb(0) if is_acb else arb(0)
    return ex, ey, ez, bx, by, bz


def te01_fields_series_crosscheck(x, y, z, tau, a0_v, N=50):
    """Independent Taylor-series P(u*tau^2) + geometric-tail cross-check at a real point."""
    u = x * x + y * y + z * z
    w = u * tau * tau
    p0 = arb(0); p1 = arb(0); p2 = arb(0)
    wk = arb(1); fact = arb(1); w_p1 = arb(0); w_p2 = arb(0)
    for k in range(N):
        inv_f = arb(1) / fact
        p0 += wk * inv_f
        if k >= 1:
            p1 += k * w_p1 * inv_f
        if k >= 2:
            p2 += k * (k - 1) * w_p2 * inv_f
        w_p2, w_p1 = w_p1, wk
        wk = wk * w
        fact *= arb((2 * k + 2) * (2 * k + 3))
    wh = abs(w).upper()
    ratio = wh / arb((2 * N + 2) * (2 * N + 3))
    assert ratio < arb(1) / 2
    geom = arb(1) / (arb(1) - ratio)
    p0 += arb(0, (wh ** N / fact * geom).abs_upper())
    p1 += arb(0, (arb(N) * wh ** (N - 1) / fact * geom * arb(2)).abs_upper())
    p2 += arb(0, (arb(N * (N - 1)) * wh ** (N - 2) / fact * geom * arb(4)).abs_upper())
    E = (-(u + tau * tau) / 2).exp()
    t2 = tau * tau; t4 = t2 * t2
    gu = tau * E * (-p0 / 2 + t2 * p1)
    guu = tau * E * (p0 / 4 - t2 * p1 + t4 * p2)
    gut = E * (-(1 - t2) * p0 / 2 + t2 * (3 - t2 - u) * p1 + 2 * u * t4 * p2)
    return (a0_v * 4 * x * z * guu, a0_v * 4 * y * z * guu,
            a0_v * (-4 * gu - 4 * (x * x + y * y) * guu),
            a0_v * 2 * y * gut, -a0_v * 2 * x * gut, arb(0))


def certify_te01_all(out_path=None):
    ctx.dps = 34
    t0 = time.perf_counter()
    a0 = arb("1.5")
    sigma = arb(6)
    R = arb(6)
    p_th = acb(2) / 10
    zr_exact = arb(21) * arb.pi() / arb(2048)
    pi_half = acb.pi() / 2

    # 1. Exact normalized kinetic energy mean <gamma - 1> for 6D cloud_profile (zero drift, p_th=0.20)
    # Also compute proton thermal mean for m_p = 1836.15267 (p_th_i = 0.20 / sqrt(m_p) -> K_i = m_p * (sqrt(1+(p/m_p)^2)-1))
    def int_ke(t, a):
        st = t.sin(); ct = t.cos()
        return (ct ** 10) * (st ** 2) * ((1 + (p_th * st) ** 2).sqrt(analytic=a) - 1)

    k_e_mean = (acb.integral(int_ke, 0, pi_half, rel_tol=1e-28) / acb(zr_exact)).real
    m_p = arb("1836.15267")
    p_th_i = p_th / acb(m_p).sqrt()

    def int_ki(t, a):
        st = t.sin(); ct = t.cos()
        return (ct ** 10) * (st ** 2) * acb(m_p) * ((1 + (p_th_i * st) ** 2).sqrt(analytic=a) - 1)

    k_i_mean = (acb.integral(int_ki, 0, pi_half, rel_tol=1e-28) / acb(zr_exact)).real
    # Effective volume in Smilei normalized units (L_r = 1 um): vol_eff = R^3 * 2*pi * B(3/2, 11/2) = R^3 * 21*pi^2/512
    vol_eff = (R ** 3) * arb(21) * (arb.pi() ** 2) / arb(512)
    k0_ep_n2p5 = arb("2.5") * vol_eff * (k_e_mean + k_i_mean)
    k0_pair_n1p0 = arb(2) * arb("1.0") * vol_eff * k_e_mean

    # 2. Exact initial box field energy U_v(0) in D = [-24, 24]^3 um (a/sigma = 4)
    i0 = (2 * acb.integral(lambda t, a: (-t * t).exp(), 0, 4, rel_tol=1e-28)).real
    i2 = (2 * acb.integral(lambda t, a: t * t * (-t * t).exp(), 0, 4, rel_tol=1e-28)).real
    uv0 = a0 ** 2 * (sigma ** 3) * i2 * (i0 ** 2)

    # 3. Cross-check closed-form Gaussian vs independent series at p1=(18,12,12) and p2=(22,10,10) at ct=16
    xchecks = []
    for tag, pt in [("p1", (18, 12, 12)), ("p2", (22, 10, 10))]:
        fc = te01_fields_closed(arb(pt[0]) / 6, arb(pt[1]) / 6, arb(pt[2]) / 6, arb(16) / 6, a0, False)
        fs = te01_fields_series_crosscheck(arb(pt[0]) / 6, arb(pt[1]) / 6, arb(pt[2]) / 6, arb(16) / 6, a0, N=50)
        ov = [bool(a.overlaps(b)) for a, b in zip(fc, fs)]
        assert all(ov), f"TE01 closed vs series disjoint at {tag}"
        xchecks.append(dict(probe=tag, overlaps=ov, max_rad=max(float(a.rad().upper()) for a in fc)))

    # 4. All exterior probe intervals at ct = 0, 4, 8, 12, 16 um
    probe_pts = {"p1": (18, 12, 12), "p2": (22, 10, 10), "r_in": (9, 6, 6)}
    probes = {}
    for ct_i in (0, 4, 8, 12, 16):
        tau = arb(ct_i) / 6
        row = {}
        for tag, (px, py, pz) in probe_pts.items():
            vals = te01_fields_closed(arb(px) / 6, arb(py) / 6, arb(pz) / 6, tau, a0, False)
            row[tag] = {nm: arb_to_dict(v) for nm, v in zip(("Ex", "Ey", "Ez", "Bx", "By", "Bz"), vals)}
        probes[f"{float(ct_i):.1f}"] = row

    # 5. Certified 6-face Poynting outflow dU_v(ct) for ct = 4, 8, 12, 16 um (100%-sound 3D Bernstein GL)
    def sz_r(x, y, tau):
        ex, ey, _, bx, by, _ = te01_fields_closed(x, y, arb(4), tau, a0, False)
        return ex * by - ey * bx

    def sz_b(x, y, tau):
        ex, ey, _, bx, by, _ = te01_fields_closed(x, y, acb(4), tau, acb(a0), True)
        return abs(ex * by - ey * bx)

    def sx_r(y, z, tau):
        _, _, ez, _, by, _ = te01_fields_closed(arb(4), y, z, tau, a0, False)
        return -ez * by

    def sx_b(y, z, tau):
        _, _, ez, _, by, _ = te01_fields_closed(acb(4), y, z, tau, acb(a0), True)
        return abs(-ez * by)

    panels = [(arb(0), arb(2)), (arb(2), arb(4))]
    duv_cum = {"0.0": arb_to_dict(arb(0))}
    uv_cum = {"0.0": arb_to_dict(uv0)}
    cum = arb(0)
    for j in range(4):
        tl, th = arb(4 * j) / 6, arb(4 * (j + 1)) / 6
        ns, rhos, nb = (34, 34, 22), ("2.0", "2.0", "3.0"), (3, 3, 2)
        iz = (certify_3d_panel(sz_r, sz_b, [(arb(0), arb(2)), (arb(0), arb(2)), (tl, th)], ns, rhos, nb)[0]
              + certify_3d_panel(sz_r, sz_b, [(arb(2), arb(4)), (arb(2), arb(4)), (tl, th)], ns, rhos, nb)[0]
              + arb(2) * certify_3d_panel(sz_r, sz_b, [(arb(0), arb(2)), (arb(2), arb(4)), (tl, th)], ns, rhos, nb)[0])
        ix = sum((certify_3d_panel(sx_r, sx_b, [p1, p2, (tl, th)], ns, rhos, nb)[0]
                  for p1 in panels for p2 in panels), arb(0))
        cum += -(sigma ** 3) * (arb(8) * iz + arb(16) * ix)
        key = f"{float(4 * (j + 1)):.1f}"
        duv_cum[key] = arb_to_dict(cum)
        uv_cum[key] = arb_to_dict(uv0 + cum)

    res = dict(
        method="python-flint (Arb 0.8.0) closed-form Gaussian TE01 + 3D Bernstein-ellipse GL",
        wall_seconds=float(time.perf_counter() - t0),
        params=dict(a0=1.5, sigma_um=6.0, R_um=6.0, a_box_um=24.0, cT_um=16.0, p_th=0.20, m_p=1836.15267),
        kinetic_norm=dict(
            vol_eff=arb_to_dict(vol_eff),
            k_e_mean=arb_to_dict(k_e_mean),
            k_i_mean=arb_to_dict(k_i_mean),
            K0_ep_n2p5=arb_to_dict(k0_ep_n2p5),
            K0_pair_n1p0=arb_to_dict(k0_pair_n1p0),
        ),
        series_crosscheck=xchecks,
        Uv0=arb_to_dict(uv0),
        dUv_six_face=duv_cum,
        Uv_box=uv_cum,
        probes=probes,
    )
    if out_path is not None:
        Path(out_path).write_text(json.dumps(res, indent=2) + "\n")
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "flint_te01_enclosures.json")
    a = ap.parse_args()
    r = certify_te01_all(a.out)
    print(f"TE01 Arb enclosures certified in {r['wall_seconds']:.2f}s:")
    print(f"  U_v(0)   = {r['Uv0']['mid_f64']:.12f} +/- {r['Uv0']['rad_f64']:.2e}")
    d16 = r["dUv_six_face"]["16.0"]
    print(f"  dU_v(16) = {d16['mid_f64']:.12f} +/- {d16['rad_f64']:.2e}")
    print(f"  K0(ep)   = {r['kinetic_norm']['K0_ep_n2p5']['mid_f64']:.12f} +/- {r['kinetic_norm']['K0_ep_n2p5']['rad_f64']:.2e}")

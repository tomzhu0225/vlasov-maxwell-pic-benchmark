"""100%-sound python-flint (Arb) interval quadrature and outward export primitives."""
import math
from flint import arb, acb, ctx


def arb_interval(lo, hi):
    """Return a finite arb ball rigorously enclosing [lo.lower(), hi.upper()]."""
    l = lo.lower()
    h = hi.upper()
    assert l.is_finite() and h.is_finite() and l <= h, f"Invalid interval [{l}, {h}]"
    mid = (l + h) / 2
    rad = ((h - l) / 2).upper()
    out = arb(mid.mid(), (rad + mid.rad()).upper())
    assert out.is_finite() and out.lower() <= l and out.upper() >= h
    return out


def acb_sq_tight(z):
    """Tight complex square enclosing z^2 without artificial negative Re(z)^2 wrapping."""
    re_lo = z.real.abs_lower()
    re_hi = z.real.abs_upper()
    im_hi = z.imag.abs_upper()
    return acb(arb_interval(re_lo * re_lo - im_hi * im_hi, re_hi * re_hi),
               arb(0, (arb(2) * re_hi * im_hi).upper()))


def arb_to_outward_f64(x):
    """Export strictly outward IEEE-754 float64 bounds (lo_f64 <= x.lower(), hi_f64 >= x.upper())."""
    assert x.is_finite(), f"Non-finite arb cannot be exported: {x}"
    lo_exact = x.lower()
    hi_exact = x.upper()
    lo_f = float(lo_exact)
    while not (arb(lo_f) <= lo_exact):
        lo_f = math.nextafter(lo_f, -math.inf)
    hi_f = float(hi_exact)
    while not (arb(hi_f) >= hi_exact):
        hi_f = math.nextafter(hi_f, math.inf)
    assert arb(lo_f) <= lo_exact and arb(hi_f) >= hi_exact
    return lo_f, hi_f


def arb_to_dict(x, digits=20):
    """Serialize an arb ball with both exact high-precision strings and strictly outward f64."""
    lo_f, hi_f = arb_to_outward_f64(x)
    return {
        "mid": x.mid().str(digits),
        "rad": x.rad().str(6),
        "lo_str": x.lower().str(digits),
        "hi_str": x.upper().str(digits),
        "lo_f64": lo_f,
        "hi_f64": hi_f,
        "mid_f64": float(x.mid()),
        "rad_f64": float(x.rad().upper()),
    }


_GL_CACHE = {}


def gauss_legendre_arb(N, eps_exp=-22):
    """Compute N-point Gauss-Legendre nodes & weights on [-1,1] with rigorous sign-change brackets."""
    key = (N, ctx.dps, eps_exp)
    if key in _GL_CACHE:
        return _GL_CACHE[key]
    nodes, weights = [], []
    pi = arb.pi()
    eps = arb(10) ** eps_exp

    def eval_p(xv):
        p0, p1 = arb(1), xv
        for n in range(2, N + 1):
            p0, p1 = p1, ((2 * n - 1) * xv * p1 - (n - 1) * p0) / n
        return p1, N * (xv * p1 - p0) / (xv * xv - 1)

    for k in range(1, N + 1):
        x = (pi * (arb(k) - arb(1) / 4) / (arb(N) + arb(1) / 2)).cos()
        for _ in range(14):
            p1, dp = eval_p(x)
            x = arb(x.mid()) - arb((p1 / dp).mid())
        pl, _ = eval_p(x - eps)
        pr, _ = eval_p(x + eps)
        assert (pl < 0 and pr > 0) or (pl > 0 and pr < 0), f"GL root bracket failed N={N}, k={k}"
        xb = x + arb(0, eps)
        _, dpb = eval_p(xb)
        wb = arb(2) / ((arb(1) - xb * xb) * dpb * dpb)
        assert xb.is_finite() and wb.is_finite() and wb > 0
        nodes.append(xb)
        weights.append(wb)
    _GL_CACHE[key] = (nodes, weights)
    return nodes, weights


def _ellipse_cover(mid, half, rho_str, nb):
    """Cover the solid Bernstein ellipse E_rho in C by nb complex rectangles."""
    rho = arb(rho_str)
    assert rho > 1
    ar = (rho + arb(1) / rho) / 2
    br = (rho - arb(1) / rho) / 2
    step = arb(2) * ar / nb
    im = arb(0, (br * half).upper())
    return [
        acb(arb_interval(mid + half * (-ar + i * step), mid + half * (-ar + (i + 1) * step)), im)
        for i in range(nb)
    ]


def certify_2d_panel(func_r, bound_c, box, Ns, rhos, nb=(4, 4)):
    """100%-sound 2D Bernstein-ellipse Gauss-Legendre enclosure on [a0,b0] x [a1,b1]."""
    gl = [gauss_legendre_arb(N) for N in Ns]
    mids = [arb(a + b) / 2 for a, b in box]
    halfs = [arb(b - a) / 2 for a, b in box]
    vol = halfs[0] * halfs[1]
    xs = [[mids[d] + halfs[d] * u for u in gl[d][0]] for d in range(2)]
    ws = [gl[d][1] for d in range(2)]
    q = arb(0)
    for x0, w0 in zip(xs[0], ws[0]):
        s1 = arb(0)
        for x1, w1 in zip(xs[1], ws[1]):
            s1 += w1 * func_r(x0, x1)
        q += w0 * s1
    val = vol * q
    boxes_c = [_ellipse_cover(mids[d], halfs[d], rhos[d], nb[d]) for d in range(2)]
    M = arb(0)
    for z0 in boxes_c[0]:
        for z1 in boxes_c[1]:
            m = bound_c(z0, z1)
            assert m.is_finite(), f"Non-finite 2D complex bound: {m}"
            M = M.max(m.upper()).upper()
    assert M.is_finite() and M > arb(0), f"Invalid 2D M={M}"
    es = sum((arb(8) / (arb(rhos[d]) ** (2 * Ns[d] - 1) * (arb(rhos[d]) - 1)) for d in range(2)), arb(0))
    # 2D telescoping: |I_{xy} - Q_{xy}| <= 2*M * (err_x + err_y) on [-1,1]^2, times vol
    rem = (vol * arb(2) * M * es).abs_upper()
    assert rem.is_finite()
    out = val + arb(0, rem)
    assert out.is_finite()
    return out, M, rem


def certify_3d_panel(func_r, bound_c, box, Ns, rhos, nb=(3, 3, 2)):
    """100%-sound 3D Bernstein-ellipse Gauss-Legendre enclosure on [a0,b0]x[a1,b1]x[a2,b2]."""
    gl = [gauss_legendre_arb(N) for N in Ns]
    mids = [arb(a + b) / 2 for a, b in box]
    halfs = [arb(b - a) / 2 for a, b in box]
    vol = halfs[0] * halfs[1] * halfs[2]
    xs = [[mids[d] + halfs[d] * u for u in gl[d][0]] for d in range(3)]
    ws = [gl[d][1] for d in range(3)]
    q = arb(0)
    for x0, w0 in zip(xs[0], ws[0]):
        s1 = arb(0)
        for x1, w1 in zip(xs[1], ws[1]):
            s2 = arb(0)
            for x2, w2 in zip(xs[2], ws[2]):
                s2 += w2 * func_r(x0, x1, x2)
            s1 += w1 * s2
        q += w0 * s1
    val = vol * q
    boxes_c = [_ellipse_cover(mids[d], halfs[d], rhos[d], nb[d]) for d in range(3)]
    M = arb(0)
    for z0 in boxes_c[0]:
        for z1 in boxes_c[1]:
            for z2 in boxes_c[2]:
                m = bound_c(z0, z1, z2)
                assert m.is_finite(), f"Non-finite 3D complex bound: {m}"
                M = M.max(m.upper()).upper()
    assert M.is_finite() and M > arb(0), f"Invalid 3D M={M}"
    es = sum((arb(8) / (arb(rhos[d]) ** (2 * Ns[d] - 1) * (arb(rhos[d]) - 1)) for d in range(3)), arb(0))
    # 3D telescoping: |I_{xyz} - Q_{xyz}| <= 4*M * (err_x + err_y + err_z) on [-1,1]^3, times vol
    rem = (vol * arb(4) * M * es).abs_upper()
    assert rem.is_finite()
    out = val + arb(0, rem)
    assert out.is_finite()
    return out, M, rem

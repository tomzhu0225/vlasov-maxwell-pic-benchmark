#!/usr/bin/env python3
"""Generate Figure 1 (trust-boundary.pdf): initial-data oracles, closed-loop workflow, tiers.

Layout follows the original Figure 1. Styling: black text, Liberation Sans
(Arial metrics), two accents from the Wong colour-blind-safe palette (blue =
formal/proof-derived, vermilion = numerical error / solver side), orange for
plasma, greys elsewhere, no panel titles (the caption carries them).
"""
from pathlib import Path
import sys
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch, Polygon
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "phase-space-audit"))
from eulerian import trajectory  # noqa: E402

for _f in (ROOT / "figures" / "fonts").glob("LiberationSans-*.ttf"):
    fm.fontManager.addfont(str(_f))

INK = "#1a1a1a"
GREY = "#7f7f7f"
LINE = "#a6a6a6"
FILL = "#f4f4f4"
BLUE = "#0072B2"
SKY = "#56B4E9"
ORANGE = "#E69F00"
VERM = "#D55E00"

FS = 9.4      # body text (~7.3 pt at \linewidth)
FS_S = 8.4    # secondary text (~6.5 pt at \linewidth)
FS_L = 13.0   # panel letters (~10.1 pt at \linewidth)
WHITE_BOX = dict(boxstyle="square,pad=0.08", fc="white", ec="none")


def iso_proj(x, y, z):
    ang, el = np.radians(28.0), np.radians(22.0)
    u = x * np.cos(ang) - y * np.sin(ang)
    v = (x * np.sin(ang) + y * np.cos(ang)) * np.sin(el) + z * np.cos(el)
    return u, v


def draw_causal_3d(ax):
    """Observation cube, plasma, causal sphere, exterior probes and outward flux."""
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_xlim(-1.90, 1.80); ax.set_ylim(-1.78, 1.75)
    a = 0.92
    for face in ([(-a, -a, -a), (a, -a, -a), (a, a, -a), (-a, a, -a)],
                 [(-a, a, -a), (a, a, -a), (a, a, a), (-a, a, a)],
                 [(-a, -a, -a), (-a, a, -a), (-a, a, a), (-a, -a, a)]):
        ax.add_patch(Polygon([iso_proj(*p) for p in face], closed=True,
                             fc=FILL, ec="none", zorder=1))
    for p0, p1 in (((-a, a, -a), (a, a, -a)), ((-a, a, -a), (-a, -a, -a)),
                   ((-a, a, -a), (-a, a, a))):
        (u0, v0), (u1, v1) = iso_proj(*p0), iso_proj(*p1)
        ax.plot([u0, u1], [v0, v1], color=LINE, lw=0.6, ls=(0, (2.5, 2)), zorder=2)
    r_hor = 0.74
    ax.add_patch(Circle((0, 0), r_hor, fc=SKY, alpha=0.16, ec="none", zorder=3))
    ax.add_patch(Circle((0, 0), r_hor, fill=False, ec=BLUE, lw=1.0, ls=(0, (3.5, 2)), zorder=4))
    r_pl = 0.27
    for frac, alp in ((1.0, 0.25), (0.78, 0.45), (0.55, 0.70), (0.32, 0.95)):
        ax.add_patch(Circle((0, 0), r_pl * frac, fc=ORANGE, alpha=alp, ec="none", zorder=7))
    for p0, p1 in (((-a, -a, -a), (a, -a, -a)), ((a, -a, -a), (a, a, -a)),
                   ((-a, -a, a), (a, -a, a)), ((a, -a, a), (a, a, a)),
                   ((a, a, a), (-a, a, a)), ((-a, a, a), (-a, -a, a)),
                   ((-a, -a, -a), (-a, -a, a)), ((a, -a, -a), (a, -a, a)),
                   ((a, a, -a), (a, a, a))):
        (u0, v0), (u1, v1) = iso_proj(*p0), iso_proj(*p1)
        ax.plot([u0, u1], [v0, v1], color=INK, lw=0.8, zorder=9)
    for start, end in (((a, -0.05, 0.15), (a + 0.38, -0.05, 0.15)),
                       ((0.0, 0.0, a), (0.0, 0.0, a + 0.34))):
        (u0, v0), (u1, v1) = iso_proj(*start), iso_proj(*end)
        ax.add_patch(FancyArrowPatch((u0, v0), (u1, v1), arrowstyle="-|>",
                                     mutation_scale=8, color=GREY, lw=1.0, zorder=11))
    probes = {}
    for key, pt in (("+", (0.70, 0.54, 0.54)), ("-", (-0.70, -0.54, -0.54))):
        pu, pv = iso_proj(*pt)
        probes[key] = (pu, pv)
        ax.scatter([pu], [pv], s=22, color=INK, edgecolor="white", lw=0.7, zorder=12)
    kl = dict(arrowstyle="-", color=INK, lw=0.5, shrinkA=0, shrinkB=1.5)
    lab = dict(fontsize=FS, color=INK, zorder=13)
    ax.annotate("Plasma, radius $R$", xy=(-0.10, 0.12), xytext=(-1.78, 1.62),
                ha="left", va="center", arrowprops=kl, **lab)
    ax.annotate("Causal sphere,\n$R+cT<a$", xy=(-0.60, -0.43), xytext=(-1.88, -1.52),
                ha="left", va="center", linespacing=1.1, arrowprops=kl, **lab)
    for key, (dx, dy) in (("+", (0.17, 0.10)), ("-", (-0.17, -0.12))):
        pu, pv = probes[key]
        ax.text(pu + dx, pv + dy, f"$p_{key}$", ha="center", va="center",
                bbox=WHITE_BOX, **lab)
    u1, v1 = iso_proj(a + 0.38, -0.05, 0.15)
    ax.text(u1 + 0.10, v1 - 0.06, "Outward\nflux", ha="left", va="top",
            linespacing=1.1, **lab)
    ax.text(0.68, -1.75, "Observation box $D$", ha="center", va="bottom", **lab)


def draw_phase_space(ax_map, ax_cap):
    """Evolved two-stream Vlasov phase space (real run) and the occupancy cap (schematic)."""
    f_snap = None
    for idx, (f, _en, _em) in enumerate(trajectory(96, 192, 1 / 16, "two_stream", "mc")):
        if idx == 11:
            f_snap = f
            break
    p_centers = (np.arange(192) + 0.5) * (8.0 / 192) - 4.0
    mask = np.abs(p_centers) <= 2.45
    ax_map.imshow(f_snap[:, mask].T, origin="lower", aspect="auto", cmap="Blues",
                  extent=[0, 8, -2.45, 2.45], interpolation="bilinear")
    ax_map.set_xlabel("Position $x$", fontsize=FS, labelpad=2)
    ax_map.set_ylabel("Momentum $p$", fontsize=FS, labelpad=2)
    ax_map.set_xticks([]); ax_map.set_yticks([])
    for sp in ax_map.spines.values():
        sp.set_color(GREY); sp.set_linewidth(0.6)

    s = np.linspace(0, 1, 200)
    cap = (35 * s - 35 * s**3 + 21 * s**5 - 5 * s**7) / 16.0
    clump = np.clip(cap + 0.16 * np.sin(np.pi * s) * (1 - 0.35 * s), 0, 1.0)
    ax_cap.fill_between(s, cap, 1.30, color="#ececec", lw=0, zorder=1)
    ax_cap.plot(s, cap, color=BLUE, lw=1.4, zorder=3)
    ax_cap.plot(s, clump, color=VERM, lw=1.2, ls=(0, (3.5, 2)), zorder=4)
    ax_cap.text(0.72, 0.78, "$C(V)$", fontsize=FS, color=INK, ha="left", va="top")
    ax_cap.text(0.5, 1.27, "Forbidden", fontsize=FS_S, color=INK, ha="center", va="top")
    ax_cap.annotate("Clumping", xy=(0.36, 0.90), xytext=(0.62, 0.22), fontsize=FS_S,
                    color=INK, ha="center", va="center",
                    arrowprops=dict(arrowstyle="-", color=INK, lw=0.5))
    ax_cap.set_xlim(0, 1); ax_cap.set_ylim(0, 1.30)
    ax_cap.set_xticks([]); ax_cap.set_yticks([])
    ax_cap.set_xlabel("Phase volume $V$", fontsize=FS, labelpad=2)
    ax_cap.set_ylabel("Top-$k$ mass", fontsize=FS, labelpad=2)
    ax_cap.spines[["top", "right"]].set_visible(False)
    for sp in ("left", "bottom"):
        ax_cap.spines[sp].set_color(INK); ax_cap.spines[sp].set_linewidth(0.6)


def draw_box(ax, x, y, w, h, title, sub, ec, fc="white", z=4):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.005,rounding_size=0.015",
                                fc=fc, ec=ec, lw=0.9, zorder=z))
    ax.text(x + w / 2, y + h * 0.66, title, fontsize=FS, fontweight="bold", color=INK,
            ha="center", va="center", zorder=z + 1)
    ax.text(x + w / 2, y + h * 0.28, sub, fontsize=FS_S, color=GREY,
            ha="center", va="center", zorder=z + 1)


def draw_closed_loop(ax):
    """Two-ended loop: AI drafts and kernel checks (left), solver audits (right)."""
    ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.axis("off")
    for x0, label in ((0.01, "Mathematics"), (0.52, "Physics")):
        ax.add_patch(FancyBboxPatch((x0, 0.24), 0.47, 0.57,
                                    boxstyle="round,pad=0.005,rounding_size=0.02",
                                    fc=FILL, ec="none", zorder=1))
        ax.text(x0 + 0.014, 0.785, label, fontsize=FS_S, color=GREY, ha="left",
                va="center", zorder=2)
    draw_box(ax, 0.02, 0.86, 0.45, 0.125, "Formal PDE library", "Vlasov–Maxwell + Mathlib", INK)
    draw_box(ax, 0.53, 0.86, 0.45, 0.125, "Domain scientist", "Audits statements & runs", INK)
    draw_box(ax, 0.035, 0.565, 0.42, 0.145, "AI coding agents", "Draft new bounds", BLUE)
    draw_box(ax, 0.035, 0.29, 0.42, 0.145, "Lean 4 kernel", "Machine-checked proofs", BLUE)
    draw_box(ax, 0.545, 0.29, 0.42, 0.145, "Production codes", "WarpX · Smilei · Eulerian", VERM)
    draw_box(ax, 0.545, 0.565, 0.42, 0.145, "Solver audits", "Sign flips, merging, bugs", VERM)
    draw_box(ax, 0.18, 0.025, 0.64, 0.145, "Initial-data oracles",
             "Rigorous bounds, no PDE solve", BLUE, fc="#eaf3f9")

    def arrow(p0, p1, col=INK, rad=0.0, ls="-"):
        ax.add_patch(FancyArrowPatch(p0, p1, connectionstyle=f"arc3,rad={rad}",
                                     arrowstyle="-|>", mutation_scale=8.5, color=col,
                                     lw=0.95, linestyle=ls, zorder=6))

    arrow((0.245, 0.855), (0.245, 0.715))
    arrow((0.175, 0.56), (0.175, 0.44))
    arrow((0.31, 0.44), (0.31, 0.56), VERM, rad=0.36)
    ax.text(0.405, 0.50, "Reject", fontsize=FS_S, color=INK, ha="center", va="center",
            zorder=7, bbox=dict(boxstyle="square,pad=0.05", fc=FILL, ec="none"))
    arrow((0.245, 0.285), (0.33, 0.175), rad=0.18)
    arrow((0.67, 0.175), (0.755, 0.285), rad=0.18)
    arrow((0.755, 0.44), (0.755, 0.56))
    arrow((0.755, 0.715), (0.755, 0.855))
    arrow((0.525, 0.922), (0.475, 0.922), GREY, ls=(0, (2, 2)))
    for x, y, s in ((0.455, 0.435, "A"), (0.82, 0.17, "B"), (0.965, 0.435, "C"), (0.70, 0.23, "D")):
        tier_tag(ax, x, y, s)


def tier_tag(ax, x, y, s):
    """Small circled tier letter (A proved, B enclosed, C measured, D assumed)."""
    ax.text(x, y, s, fontsize=8.0, fontweight="bold", color=INK, ha="center", va="center",
            zorder=9, bbox=dict(boxstyle="circle,pad=0.18", fc="white", ec=INK, lw=0.65))


def draw_trust_ribbon(ax):
    """Four evidence tiers, separated by thin coloured rules."""
    ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.axis("off")
    tiers = [
        ("A  Lean 4 kernel (proved)", "Light-cone identity, Yee invariance,\nLiouville caps, marker floors", BLUE),
        ("B  Intervals (enclosed)", "Arbitrary-precision fluxes and\nexact 6D phase-space scoring", SKY),
        ("C  Real solvers (measured)", "WarpX, Smilei, Eulerian with\nequal-marker controls", VERM),
        ("D  Premises (assumed)", "Smooth finite-horizon flow and\ncontinuum-to-grid bridge", GREY),
    ]
    w, gap = 0.235, 0.02
    for i, (hdr, desc, col) in enumerate(tiers):
        x = i * (w + gap)
        ax.plot([x, x + w], [0.90, 0.90], color=col, lw=2.0, solid_capstyle="butt", zorder=2)
        ax.text(x, 0.70, hdr, fontsize=FS, fontweight="bold", color=INK, va="center")
        ax.text(x, 0.30, desc, fontsize=FS_S, color=INK, va="center", linespacing=1.25)


def main():
    mpl.rcParams.update({
        "font.family": "Liberation Sans", "font.size": FS,
        "mathtext.fontset": "custom", "mathtext.rm": "Liberation Sans",
        "mathtext.it": "Liberation Sans:italic", "mathtext.bf": "Liberation Sans:bold",
        "axes.labelcolor": INK, "text.color": INK,
        "pdf.fonttype": 42, "ps.fonttype": 42, "savefig.dpi": 300,
    })
    fig = plt.figure(figsize=(7.09, 3.75), facecolor="white")
    for x, y, s in ((0.008, 0.985, "a"), (0.495, 0.985, "b")):
        fig.text(x, y, s, fontsize=FS_L, fontweight="bold", color=INK, va="top")
    ax_3d = fig.add_axes([0.008, 0.020, 0.292, 0.940])
    ax_ps = fig.add_axes([0.345, 0.485, 0.132, 0.465])
    ax_cap = fig.add_axes([0.345, 0.095, 0.132, 0.255])
    draw_causal_3d(ax_3d)
    draw_phase_space(ax_ps, ax_cap)
    ax_b = fig.add_axes([0.516, 0.015, 0.478, 0.960])
    draw_closed_loop(ax_b)
    out_pdf = ROOT / "figures/out/trust-boundary.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(out_pdf.with_suffix(".png"), dpi=150)
    plt.close(fig)
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()

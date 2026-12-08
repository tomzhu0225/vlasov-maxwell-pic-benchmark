#!/usr/bin/env python3
"""Generate Figure 2 (exterior-diagnostics.pdf): exterior references and Yee divergence audits."""
import csv
import json
import sys
from fractions import Fraction
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Rectangle
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as S  # noqa: E402

ROOT = S.ROOT
BENCH = ROOT / "benchmark/results"
REF_JSON = ROOT / "benchmark/reference/data/physical/joint-inverse-01/reference.json"
DIV = ROOT / "campaigns/divcleaner"


def read_csv(p):
    with p.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def panel_a(ax):
    """y = z cross-section: plasma, plasma reach, both domain walls, backward cone of p-."""
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_xlim(-182, 182); ax.set_ylim(-128, 128)
    u = 80.0 * np.sqrt(2)
    for x in (-160, 160):
        ax.plot([x, x], [-u, u], color=S.INK, lw=1.0, zorder=2)
    ax.add_patch(Rectangle((-80, -u), 160, 2 * u, fill=False, ec=S.INK, lw=0.6,
                           ls=(0, (3, 2)), zorder=2))
    ax.plot([-80, -80], [-u, u], color=S.VERM, lw=1.2, zorder=3)
    ax.add_patch(Circle((0, 0), 76, fc=S.SKY, alpha=0.18, ec="none", zorder=3))
    ax.add_patch(Circle((0, 0), 76, fill=False, ec=S.BLUE, lw=0.9, ls=(0, (3.5, 2)), zorder=4))
    for r, a in zip(np.linspace(28, 3, 10), np.linspace(0.25, 1.0, 10)):
        ax.add_patch(Circle((0, 0), r, fc=S.ORANGE, alpha=0.35 * a, ec="none", zorder=5))
    px, pu = 55.0, 40.0 * np.sqrt(2)
    th = np.linspace(0, 2 * np.pi, 360)
    cx, cu = -px + 48.0 * np.cos(th), -pu + 48.0 * np.sin(th)
    ax.plot(cx, cu, color=S.VERM, lw=0.8, ls=(0, (1.5, 1.5)), zorder=4)
    m = cx <= -80.0
    ax.fill(np.concatenate([[-80.0], cx[m], [-80.0]]),
            np.concatenate([[cu[m][0]], cu[m], [cu[m][-1]]]), color=S.VERM, alpha=0.35,
            lw=0, zorder=4)
    for sx, su, lbl, dx, dy in ((px, pu, "$p_+$", 9, 6), (-px, -pu, "$p_-$", 9, 7)):
        ax.scatter([sx], [su], s=16, color=S.INK, zorder=8)
        ax.text(sx + dx, su + dy, lbl, ha="left", va="center", zorder=8,
                bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none"))
    lab = dict(fontsize=S.FS, color=S.INK, zorder=9)
    ax.annotate("Plasma,\nradius $R$", xy=(14, 10), xytext=(96, 62), ha="left",
                va="center", linespacing=1.1, arrowprops=S.KEYLINE, **lab)
    ax.annotate("Plasma\nreach,\n$R+cT$", xy=(60, -47), xytext=(96, -22), ha="left",
                va="center", linespacing=1.1, arrowprops=S.KEYLINE, **lab)
    ax.annotate("Backward\nlight cone\nof $p_-$", xy=(-100, -66), xytext=(-153, 30),
                ha="left", va="center", linespacing=1.1, arrowprops=S.KEYLINE, **lab)
    ax.text(-80, u + 4, "80 mm wall", ha="center", va="bottom", **lab)
    ax.text(148, u + 4, "160 mm wall", ha="center", va="bottom", **lab)
    ax.text(0, -u - 4, "Observation box $D$", ha="center", va="top", **lab)
    ax.plot([98, 138], [-100, -100], color=S.INK, lw=1.2, zorder=8)
    ax.text(118, -95, "40 mm", ha="center", va="bottom", **lab)


def panel_b(ax):
    native = read_csv(BENCH / "reference-warpx.csv")
    j = json.loads(REF_JSON.read_text())
    band = -1e6 * np.array([[float(Fraction(x)) for x in pair] for pair in j["probes"]["-1"]])
    t = np.arange(49)
    ax.axhspan(0, 58, color=S.PALE_VERM, lw=0, zorder=0)
    ax.axhline(0, lw=0.5, color=S.GREY, zorder=1)
    ax.axvline(25, lw=0.6, ls=(0, (3, 2)), color=S.GREY, zorder=1)
    ax.text(24.2, 6, "80 mm wall\nreached", fontsize=S.FS_S, ha="right", va="bottom",
            linespacing=1.1)
    ax.text(47.5, 55, "Wrong sign", fontsize=S.FS_S, ha="right", va="top")
    ax.fill_between(t, band[:, 1], band[:, 0], color=S.SKY, alpha=0.45, lw=0, zorder=2)
    ax.plot(t, band.mean(axis=1), color=S.BLUE, lw=1.2, label="Exact reference", zorder=3)
    for key, col, ls, lbl in (("160 mm", S.INK, (0, (4, 2)), "WarpX, 160 mm box"),
                              ("80 mm", S.VERM, "-", "WarpX, 80 mm box")):
        rows = [r for r in native if r["domain"] == key and r["sign"] == "-1"]
        ax.plot([float(r["light_mm"]) for r in rows], [1e6 * float(r["Bz_T"]) for r in rows],
                ls=ls, color=col, lw=1.3, label=lbl, zorder=4)
    ax.set(ylim=(-72, 58), yticks=[-60, -30, 0, 30], xlim=(0, 48), xticks=[0, 12, 24, 36, 48])
    ax.set_ylabel(r"$B_z$ at $p_-$ ($\mu$T)")
    ax.set_xlabel(r"Light travel $ct$ (mm)")
    leg = ax.legend(loc="upper left", bbox_to_anchor=(0.0, 1.0), fontsize=S.FS_S - 0.6,
                    labelspacing=0.25, handlelength=1.2, handletextpad=0.38,
                    borderpad=0.22, borderaxespad=0.25, frameon=True, facecolor="white",
                    edgecolor="none", framealpha=0.96)
    leg.set_zorder(10)
    S.axes(ax)


def panel_c(ax):
    widths = [5.0, 4.0, 2.5]
    for grp, col, mk, ls, lbl in (
        ("nominal-C07-L80", S.GREY, "^", (0, (1.5, 1.5)), "Pointwise, 80 mm"),
        ("nominal-C07-L160", S.VERM, "o", "-", "Pointwise, 160 mm"),
        ("mechanism-full-project", S.BLUE, "s", (0, (4, 2)), "Projected, 160 mm"),
    ):
        ys = [100.0 * json.loads((BENCH / "cases" / f"{grp}-h{h:g}" / "score.json").read_text())
              ["magnetic"]["reflected"]["max_relative"] for h in widths]
        ax.plot(widths, ys, color=col, marker=mk, ms=4.0, ls=ls, lw=1.2, zorder=4)
        ax.text(2.38, ys[-1], lbl, fontsize=S.FS_S, ha="left", va="center")
    ax.set_yscale("log"); ax.set_xlim(5.3, 0.45)
    ax.set_xticks(widths, labels=["5", "4", "2.5"])
    ax.set_ylim(0.05, 100); ax.set_yticks([0.1, 1, 10, 100], labels=["0.1", "1", "10", "100"])
    ax.set_xlabel("Mesh spacing $h$ (mm)")
    ax.spines["bottom"].set_bounds(5.3, 2.2)
    ax.set_ylabel("Max. error at $p_-$ (%)")
    S.axes(ax)


def panel_d(ax):
    ctrl = json.loads((DIV / "option_a_controls.json").read_text())["warpx_pr7586_3d"]
    wx = json.loads((DIV / "divcleaner_results.json").read_text())["defect_c_cli_2607_2611"]["26.11"]
    st, fx = ctrl["stock_26_11"], ctrl["patched_pr7586"]
    pc = json.loads((DIV / "pec_compat_patched_results.json").read_text())
    pec_data = {
        "Uncleaned": [st["pec_clean0"]["diag1000000"]["global_max_norm"],
                      wx["3d_pec_c0"]["t0"]["global_max"]],
        "WarpX cleaner": [st["pec_clean1"]["diag1000000"]["global_max_norm"],
                          wx["3d_pec_c1"]["t0"]["global_max"]],
        "With fix (PR #7586)": [fx["pec_clean1"]["diag1000000"]["global_max_norm"],
                                pc["patched_pr7586_3d_c1_default"]["diag1000000"]["global_max"]],
    }
    pmc_bt = {
        "Uncleaned": st["pmc_clean0"]["diag1000000"]["bt_wall_norm"],
        "WarpX cleaner": st["pmc_clean1"]["diag1000000"]["bt_wall_norm"],
        "With fix (PR #7586)": fx["pmc_clean1"]["diag1000000"]["bt_wall_norm"],
    }
    cols = {"Uncleaned": S.LIGHT, "WarpX cleaner": S.VERM, "With fix (PR #7586)": S.BLUE}
    x_pec = np.array([0.0, 1.0])
    x_pmc = 2.10
    w = 0.24
    for i, k in enumerate(("Uncleaned", "WarpX cleaner", "With fix (PR #7586)")):
        ax.bar(x_pec + (i - 1) * w, pec_data[k], w * 0.90, color=cols[k], label=k, zorder=3)
    ax.axvline(1.54, color=S.GREY, lw=0.6, ls=(0, (2.5, 2)), zorder=1)
    ax.set_yscale("log"); ax.set_ylim(1e-14, 25)
    ax.set_yticks([1e-14, 1e-10, 1e-6, 1e-2, 1.0])
    ax.set_xlim(-0.48, 2.86)
    ax.set_xticks([0.0, 1.0, x_pmc],
                  labels=["PEC, $B_n\\neq0$:\n$\\mathsf{\\nabla\\cdot}B$",
                          "PEC, $B_n=0$:\n$\\mathsf{\\nabla\\cdot}B$",
                          "PMC:\nnear-wall $|B_t|$"])
    ax.tick_params(axis="x", length=0)
    ax.set_ylabel(r"Normalized $|\mathsf{\nabla\cdot}B|$")
    ax.legend(loc="upper center", ncol=3, bbox_to_anchor=(0.56, 1.17), columnspacing=0.55,
              handlelength=0.85, handletextpad=0.28)
    S.axes(ax)

    ax_r = ax.twinx()
    for i, k in enumerate(("Uncleaned", "WarpX cleaner", "With fix (PR #7586)")):
        ax_r.bar(x_pmc + (i - 1) * w, pmc_bt[k], w * 0.90, color=cols[k], zorder=3)
    exact_bt = 0.5 * (np.cos(np.pi / 16.0) ** 2) * np.sin(np.pi / 16.0)
    ax_r.plot([1.68, 2.78], [exact_bt, exact_bt], color=S.INK, lw=0.8, ls=(0, (2.5, 1.5)), zorder=5)
    ax_r.text(2.61, exact_bt + 0.025, "Exact\n($h/2$)", fontsize=S.FS_S - 0.7,
              color=S.INK, ha="center", va="bottom", linespacing=1.05, zorder=6)
    ax_r.text(2.22, 0.765, "Fixed:\n" + r"$\mathsf{\nabla\!\cdot\!}B=1.5\times10^{-13}$",
              fontsize=S.FS_S - 1.0, color=S.BLUE, ha="center", va="top",
              linespacing=1.05, zorder=6)
    ax_r.plot([x_pmc + w, x_pmc + w], [pmc_bt["With fix (PR #7586)"] + 0.015, 0.605],
              color=S.BLUE, lw=0.65, zorder=5)
    ax_r.set_ylim(0.0, 0.78)
    ax_r.set_yticks([0.0, 0.2, 0.4, 0.6])
    ax_r.set_ylabel(r"Near-wall $|B_t|/B_{\rm ref}$")
    ax_r.spines["top"].set_visible(False)
    ax_r.spines["left"].set_visible(False)
    ax_r.spines["right"].set_linewidth(0.6)
    ax_r.spines["right"].set_color(S.INK)
    ax_r.tick_params(axis="y", direction="out", length=2.8, width=0.6, color=S.INK)


def main():
    S.apply()
    fig = plt.figure(figsize=(7.09, 5.4), facecolor="white")
    ax_a = fig.add_axes([0.005, 0.535, 0.47, 0.445])
    ax_b = fig.add_axes([0.605, 0.59, 0.38, 0.365])
    ax_c = fig.add_axes([0.095, 0.095, 0.38, 0.36])
    ax_d = fig.add_axes([0.595, 0.12, 0.325, 0.315])
    panel_a(ax_a); panel_b(ax_b); panel_c(ax_c); panel_d(ax_d)
    for x, y, s in ((0.005, 0.99, "a"), (0.515, 0.99, "b"), (0.005, 0.485, "c"),
                    (0.515, 0.485, "d")):
        S.letter(fig, x, y, s)
    out_pdf = ROOT / "figures/out/exterior-diagnostics.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(out_pdf.with_suffix(".png"), dpi=150)
    plt.close(fig)
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()

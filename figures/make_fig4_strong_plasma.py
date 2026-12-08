#!/usr/bin/env python3
"""Generate Figure 4 (strong-plasma-regimes.pdf): nonlinear 3D campaigns and the defect matrix."""
import json
import sys
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as S  # noqa: E402

ROOT = S.ROOT
NL3D = ROOT / "campaigns/nonlinear-3d"


def panel_a(ax, runs):
    """Laser-plasma energy budget: particles gain energy, part of the total leaves the box."""
    r = runs["L1_ep_ref_h075"]; s, e = r["series"], r["energy"]
    ct, h0 = np.array(s["ct_um"]), e["H0"]
    pct = lambda v: 100 * np.asarray(v) / h0
    ax.axhline(100, color=S.LIGHT, lw=0.6, ls=(0, (2, 2)), zorder=1)
    ax.plot(ct, pct(np.add(s["UE"], s["UB"])), color=S.GREY, lw=1.2, marker="s", ms=3,
            label="Field energy", zorder=3)
    ax.plot(ct, pct(s["K"]), color=S.ORANGE, lw=1.2, marker="^", ms=3.4,
            label="Particle energy", zorder=3)
    ax.plot(ct, pct(s["H"]), color=S.INK, lw=1.4, marker="o", ms=3,
            label="Total in box (simulation)", zorder=4)
    ref = 100 * (h0 + e["dH_arb_mid"]) / h0
    ax.plot([ct[-1]], [ref], marker="D", ms=5, mfc="none", mec=S.BLUE, mew=1.2, ls="none",
            label="Exact reference", zorder=5)
    ax.annotate("", xy=(16.9, ref), xytext=(16.9, 100),
                arrowprops=dict(arrowstyle="<->", color=S.INK, lw=0.6, shrinkA=0, shrinkB=0))
    ax.text(16.6, 103, "Energy\noutflow", fontsize=S.FS_S, ha="right", va="bottom",
            linespacing=1.1)
    ax.set_xlim(0, 17.6); ax.set_xticks([0, 4, 8, 12, 16])
    ax.set_ylim(0, 125); ax.set_yticks([0, 25, 50, 75, 100])
    ax.spines["left"].set_bounds(0, 100)
    ax.set_xlabel(r"Light travel $ct$ ($\mu$m)")
    ax.set_ylabel("Share of initial energy (%)")
    ax.legend(loc="center left", bbox_to_anchor=(0.0, 0.47), labelspacing=0.3, handlelength=1.8)
    S.axes(ax)


ROWS = [("Clean runs (3)", ("L1_ep_ref_h075", "L2_ep_h1p0_131k", "L8_pair_34pct")),
        ("Particle merging", ("L7_ep_merge_vranic",)),
        ("Vector-potential init.", ("L5_ep_curlA_init",)),
        ("Pointwise field init.", ("L4_ep_point_init",)),
        ("Tight box, absorbing", ("L3_ep_tight_L24",)),
        ("Tight box, PEC", ("L3b_ep_pec_L24",))]
COLS = ["Energy\nbalance", "$\\mathsf{\\nabla\\cdot}B$", "Initial\nenergy", "Box\nenergy",
        "Axial\nfield", "Phase\ncap"]


def flags(r):
    """Same thresholds as the published matrix: None = not measured."""
    en, ck, bz = r["energy"], r["checks"], r["probes"]["p2"]["max_abs_Bz"]
    occ = r.get("occupancy_6d")
    ex6 = 100 * occ["scores"]["raw"]["ct16_h4"]["excess_lo"] if occ else None
    return [100 * en["builtin_max_Ubal_norm"] > 0.5,
            ck["magnetic_h_div_L2_over_B_L2"] > 1e-8,
            100 * en["outward_H0_rel_err"] > 0.05,
            100 * en["outward_H_cont_rel_err"] > 0.5,
            bz > 1e-6,
            None if ex6 is None else ex6 > 0.5]


def panel_b(ax, runs):
    """Which check catches which defect: filled = caught, open = passed."""
    ax.set_xlim(-0.6, len(COLS) - 0.4); ax.set_ylim(len(ROWS) - 0.5, -2.35)
    ax.axis("off")
    for i, (label, keys) in enumerate(ROWS):
        fl = [flags(runs[k]) for k in keys]
        ax.text(-0.75, i, label, ha="right", va="center", fontsize=S.FS_S)
        if i % 2 == 0:
            ax.add_patch(plt.Rectangle((-0.5, i - 0.5), len(COLS), 1, fc=S.FILL, ec="none",
                                       zorder=0))
        for j in range(len(COLS)):
            vals = [f[j] for f in fl]
            if all(v is None for v in vals):
                ax.text(j, i, "–", ha="center", va="center", color="#595959", fontsize=S.FS)
                continue
            caught = any(bool(v) for v in vals)
            col = (S.GREY if j < 2 else S.VERM) if caught else "white"
            ax.scatter(j, i, s=46 if caught else 26, c=col,
                       edgecolors="none" if caught else S.LIGHT, linewidths=0.8, zorder=3)
    for j, lbl in enumerate(COLS):
        ax.text(j, -0.62, lbl, ha="center", va="bottom", fontsize=S.FS_S - 0.6, linespacing=1.05)
    ax.plot([1.5, 1.5], [-0.5, len(ROWS) - 0.5], color=S.INK, lw=0.6)
    for xc, x0, x1, lbl in ((0.5, -0.4, 1.4, "Standard"), (3.5, 1.6, 5.4, "Proof-derived")):
        ax.text(xc, -2.05, lbl, ha="center", va="bottom", fontsize=S.FS_S, fontweight="bold")
        ax.plot([x0, x1], [-1.95, -1.95], color=S.INK, lw=0.5)
    handles = [Line2D([], [], marker="o", ls="none", ms=5.5, mfc=S.GREY, mec="none",
                      label="Standard catch"),
               Line2D([], [], marker="o", ls="none", ms=4.2, mfc="white", mec=S.LIGHT,
                      label="Passed"),
               Line2D([], [], marker="o", ls="none", ms=5.5, mfc=S.VERM, mec="none",
                      label="Proof-derived catch"),
               Line2D([], [], marker="_", ls="none", ms=6.5, mew=1.3, color="#595959",
                      label="Not measured")]
    ax.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.74, 0.592), ncol=2,
              columnspacing=1.2, labelspacing=0.32, handletextpad=0.35,
              bbox_transform=ax.figure.transFigure)


def panel_c(ax, p4):
    ids = ["A1_weak_wp2p8", "A2_mid_wp8p9", "A3_strong_wp14p0", "A4_extreme_wp19p8"]
    ubal = [100 * p4[k]["builtin_max_Ubal_rel"] for k in ids]
    arb = [100 * p4[k]["outward_max_H_cont_rel_err"] for k in ids]
    kin = [100 * p4[k]["K_pp_over_H0"] for k in ids]
    x = np.arange(len(ids)); w = 0.34
    ax.bar(x - w / 2, ubal, w * 0.94, color=S.LIGHT, label="Smilei energy balance", zorder=3)
    ax.bar(x + w / 2, arb, w * 0.94, color=S.BLUE, label="Exact reference", zorder=3)
    ax.set_xticks(x, labels=[f"{k:.0f}%" for k in kin]); ax.tick_params(axis="x", length=0)
    ax.set_xlabel("Energy exchanged with particles")
    ax.set_ylim(0, 0.4); ax.set_yticks([0, 0.1, 0.2, 0.3, 0.4])
    ax.set_ylabel("Max. energy error (%)")
    ax.legend(loc="upper left", handlelength=1.0, handletextpad=0.5)
    S.axes(ax)


def panel_d(ax1, ax2, p4_raw, p4):
    rr = p4_raw["runs"]
    probe = [100 * rr[k]["probes"]["q_wall"]["max_Bz_rel_err"]
             for k in ("B3_strong_h4_dt05", "C1_strong_L80_h4")]
    ubal = [100 * p4[k]["builtin_max_Ubal_rel"] for k in ("B3_strong_h4_dt05", "C1_strong_L80_h4")]
    x = np.arange(2); w = 0.34
    ax1.bar(x - w / 2, ubal, w * 0.94, color=S.LIGHT, label="Energy balance", zorder=3)
    ax1.bar(x + w / 2, probe, w * 0.94, color=S.VERM, zorder=3)
    ax1.set_xticks(x, labels=["160 mm", "80 mm"]); ax1.tick_params(axis="x", length=0)
    ax1.set_xlabel("Computational box")
    ax1.set_ylim(0, 10); ax1.set_yticks([0, 2, 4, 6, 8]); ax1.set_ylabel("Max. error (%)")
    handles = [plt.Rectangle((0, 0), 1, 1, color=S.LIGHT, label="Energy balance"),
               plt.Rectangle((0, 0), 1, 1, color=S.VERM, label="Near-wall probe")]
    ax1.legend(handles=handles, loc="upper left", handlelength=1.0, handletextpad=0.5)
    S.axes(ax1)
    rich = p4_raw["richardson"]["strong_wp14p0"]
    v = [100 * rich["err_coarse_rel_dH"], 100 * rich["err_fine_rel_dH"],
         100 * rich["err_richardson_rel_dH"]]
    ax2.bar(np.arange(3), v, 0.56, color=[S.LIGHT, S.GREY, S.BLUE], zorder=3)
    ax2.set_xticks(np.arange(3), labels=["5 mm", "2.5 mm", "Extrap."])
    ax2.tick_params(axis="x", length=0, labelsize=S.FS_S - 0.5)
    ax2.set_xlabel("Mesh")
    ax2.set_ylim(0, 50); ax2.set_ylabel("Error in energy outflow (%)")
    S.axes(ax2)


def main():
    S.apply()
    w2 = json.loads((NL3D / "wave2_results.json").read_text())
    runs = w2["part2_runs"]
    p4 = w2["part1_pilot4_flint_audit"]["rescored_runs"]
    p4_raw = json.loads((NL3D / "pilot4_results.json").read_text())
    fig = plt.figure(figsize=(7.09, 5.5), facecolor="white")
    ax_a = fig.add_axes([0.095, 0.605, 0.375, 0.355])
    ax_b = fig.add_axes([0.665, 0.625, 0.325, 0.335])
    ax_c = fig.add_axes([0.095, 0.105, 0.375, 0.35])
    ax_d1 = fig.add_axes([0.575, 0.105, 0.155, 0.35])
    ax_d2 = fig.add_axes([0.825, 0.105, 0.165, 0.35])
    panel_a(ax_a, runs); panel_b(ax_b, runs); panel_c(ax_c, p4); panel_d(ax_d1, ax_d2, p4_raw, p4)
    for x, y, s in ((0.005, 0.99, "a"), (0.50, 0.99, "b"), (0.005, 0.495, "c"),
                    (0.50, 0.495, "d")):
        S.letter(fig, x, y, s)
    out_pdf = ROOT / "figures/out/strong-plasma-regimes.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(out_pdf.with_suffix(".png"), dpi=150)
    plt.close(fig)
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()

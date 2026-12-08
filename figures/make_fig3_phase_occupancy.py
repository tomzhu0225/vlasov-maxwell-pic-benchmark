#!/usr/bin/env python3
"""Generate Figure 3 (phase-occupancy.pdf): phase-volume cap audits of remapping and merging."""
import json
import sys
from fractions import Fraction
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as S  # noqa: E402

ROOT = S.ROOT
sys.path.insert(0, str(ROOT / "phase-space-audit"))
from cloud_bounds import marker_floor  # noqa: E402

MERG = ROOT / "campaigns/merging"
NL3D = ROOT / "campaigns/nonlinear-3d"
EUL = ROOT / "campaigns/eulerian"
DIV = ROOT / "campaigns/divcleaner"
CTRL, MERGE, UNM = S.GREY, S.VERM, S.LIGHT


def seeds(ax, x, vals):
    offs = np.linspace(-0.10, 0.10, len(vals)) if len(vals) > 1 else [0.0]
    ax.scatter([x + d for d in offs], vals, s=7, color=S.INK, zorder=5, linewidths=0)


def floor_tick(ax, x, y, w=0.62):
    ax.plot([x - w / 2, x + w / 2], [y, y], color=S.INK, lw=1.0, zorder=6)


def panel_a(ax):
    e4 = json.loads((EUL / "eulerian_refinement_4mesh.json").read_text())
    meshes = ["64x160", "128x320", "256x640"]
    x = np.arange(len(meshes), dtype=float); w = 0.34
    get = lambda k: 100 * e4[k].get("eq3_excess_exact", e4[k]["eq3_excess"])
    ax.bar(x - w / 2, [get(f"superbee_{m}") for m in meshes], w * 0.94, color=MERGE,
           label="Superbee limiter", zorder=3)
    ax.bar(x + w / 2, [get(f"mc_{m}") for m in meshes], w * 0.94, color=CTRL,
           label="MC limiter", zorder=3)
    ax.axhline(0.5, color=S.INK, ls=(0, (3, 2)), lw=0.65, zorder=2)
    ax.text(3.38, 0.56, "0.5% tolerance", fontsize=S.FS_S, ha="right", va="bottom")
    ax.set_xticks(x, labels=["64 × 160", "128 × 320", "256 × 640"])
    ax.tick_params(axis="x", length=0)
    ax.set_xlim(-0.55, 3.42); ax.set_ylim(0, 2.0); ax.set_yticks([0, 0.5, 1.0, 1.5, 2.0])
    ax.set_xlabel("Eulerian mesh ($x \\times p$)")
    ax.set_ylabel("Excess over cap (%)")
    ax.legend(loc="upper left", handlelength=1.0, handletextpad=0.5)
    S.axes(ax)


def panel_b(ax, mj, ctrl):
    arms = {a["tag"]: a for a in mj["arms"]}
    ex = lambda a: 100 * a["eq3"]["excess_lo"]
    gen = [ex(arms[t]) for t in ("vranic_gen", "vranic_gen_s1", "vranic_gen_s2")]
    p12 = [ex(arms[f"matched_ppc12_s{s}"]) for s in (0, 1, 2)]
    p3 = [ex(a) for a in ctrl["mj_matched_ppc3"]["arms"]]
    cats = ["Unmerged\n32k", "Equal-$N$\n12k", "Gentle\nmerge", "Equal-$N$\n3k",
            "Aggressive\nmerge"]
    vals = [ex(arms["ppc32"]), np.mean(p12), np.mean(gen), np.mean(p3), ex(arms["vranic_agg"])]
    cols = [UNM, CTRL, MERGE, CTRL, MERGE]
    x = np.arange(len(cats))
    ax.bar(x, vals, 0.62, color=cols, zorder=3)
    for xi, pts in ((1, p12), (2, gen), (3, p3)):
        seeds(ax, xi, pts)
    floor_tick(ax, 3, 100 * ctrl["mj_matched_ppc3"]["arms"][0]["floor"]["support_floor_hi"])
    floor_tick(ax, 4, 100 * arms["vranic_agg"]["floor"]["support_floor_hi"])
    ax.set_xticks(x, labels=cats); ax.tick_params(axis="x", length=0, labelsize=S.FS_S - 0.8)
    ax.set_ylim(0, 30); ax.set_ylabel("Excess over cap (%)")
    handles = [Line2D([], [], color=S.INK, lw=1.0, label="Marker floor"),
               Line2D([], [], color=S.INK, marker="o", ls="none", ms=2.5, label="Seeds ($n=3$)")]
    ax.legend(handles=handles, loc="upper left", handlelength=1.2)
    S.axes(ax)


def panel_c(ax, wx, comm):
    wa = {a["tag"]: a for a in wx["arms"]}
    ex = lambda a: 100 * a["eq3"]["excess_lo"]
    vct = [ex(wa[t]) for t in ("vct_above", "vct_above_s4172", "vct_above_s4173")]
    p69 = [ex(wa[f"matched_ppc69_s{s}"]) for s in (4171, 4172, 4173)]
    sp, eqn = comm["species"], comm["equal_N_unmerged_baselines"]
    last = lambda k: sp[k]["snapshots"][sorted(sp[k]["snapshots"])[-1]]["bins"]["32x0.25"]["excess_lower"]
    cats = ["Equal-$N$", "VCT", "Leveling", "Unmerged", "Equal-$N$", "Spherical-log",
            "Cartesian"]
    vals = [np.mean(p69), np.mean(vct), ex(wa["levthin"]),
            100 * last("electron_unmerged"),
            100 * eqn["electron_cartesian"]["32x0.25"]["excess_lower"],
            100 * last("electron_spherical_log"), 100 * last("electron_cartesian")]
    cols = [CTRL, MERGE, MERGE, UNM, CTRL, MERGE, MERGE]
    x = np.array([0, 1, 2, 3.6, 4.6, 5.6, 6.6])
    ax.bar(x, vals, 0.62, color=cols, zorder=3)
    seeds(ax, 0, p69); seeds(ax, 1, vct)
    fl_cart = 100 * sp["electron_cartesian"]["snapshots"][sorted(sp["electron_cartesian"]["snapshots"])[-1]]["bins"]["32x0.25"]["support_only_floor"]
    fl_sph = 100 * sp["electron_spherical_log"]["snapshots"][sorted(sp["electron_spherical_log"]["snapshots"])[-1]]["bins"]["32x0.25"]["support_only_floor"]
    floor_tick(ax, 2, 100 * wa["levthin"]["floor"]["support_floor_hi"])
    floor_tick(ax, 4.6, fl_cart)
    floor_tick(ax, 5.6, fl_sph)
    floor_tick(ax, 6.6, fl_cart)
    ax.set_xticks(x, labels=cats, rotation=35, ha="right", rotation_mode="anchor")
    ax.tick_params(axis="x", length=0)
    for xc, lbl in ((1.0, "WarpX thinning"), (5.1, "Smilei benchmark")):
        ax.text(xc, 40.5, lbl, fontsize=S.FS_S, ha="center", va="bottom")
    ax.plot([-0.3, 2.3], [39.5, 39.5], color=S.INK, lw=0.6)
    ax.plot([3.3, 6.9], [39.5, 39.5], color=S.INK, lw=0.6)
    ax.set_xlim(-0.6, 7.2); ax.set_ylim(0, 45); ax.set_yticks([0, 10, 20, 30, 40])
    ax.set_ylabel("Excess over cap (%)")
    S.axes(ax)


def panel_d(ax, w2, ctrl):
    ts = [0, 4, 8, 12, 16]
    tr = lambda rec: [100 * rec["occupancy_6d"]["scores"]["raw"][f"ct{t}_h4"]["excess_lo"] for t in ts]
    ax.axhline(0.5, color=S.INK, ls=(0, (3, 2)), lw=0.6, zorder=2)
    ax.text(16.4, 0.62, "0.5% tolerance", fontsize=S.FS_S - 0.5, ha="right", va="bottom", zorder=4)
    ax.plot(ts, tr(w2["L2_ep_h1p0_131k"]), color=UNM, lw=1.2, marker="^", ms=3.5,
            label="Unmerged, 131k", zorder=3)
    ax.plot(ts, tr(ctrl["L_eq16k_unmerged"]), color=CTRL, lw=1.2, ls=(0, (4, 2)), marker="s",
            ms=3.5, label="Equal-$N$ control, 16k", zorder=4)
    ax.plot(ts, tr(w2["L7_ep_merge_vranic"]), color=MERGE, lw=1.4, marker="o", ms=3.8,
            label="Merged, 131k → 16k", zorder=5)
    ax.set_xlim(-0.6, 16.6); ax.set_xticks(ts); ax.set_ylim(-0.3, 11); ax.set_yticks([0, 2, 4, 6, 8])
    ax.set_xlabel(r"Light travel $ct$ ($\mu$m)")
    ax.set_ylabel("6D excess over cap (%)")
    ax.spines["left"].set_bounds(0, 8)
    ax.legend(loc="upper right", handlelength=2.0, labelspacing=0.3)
    S.axes(ax)
    ins = ax.inset_axes([0.56, 0.215, 0.40, 0.265])
    hs = [2, 4, 6]
    ins.semilogy(hs, [marker_floor(h, Fraction(1, 200)) for h in hs], color=S.INK,
                 marker="o", ms=3.2, lw=1.0)
    ins.set_xticks(hs); ins.set_xlim(1.5, 6.5)
    ins.set_yticks([1e2, 1e4, 1e6]); ins.set_ylim(60, 2.5e6)
    ins.tick_params(labelsize=S.FS_S - 0.5, length=2.4, pad=1.2)
    ins.set_title("Bins per semi-axis", fontsize=S.FS_S - 0.5, pad=2.5)
    ins.set_ylabel("$N_{\\min}$", fontsize=S.FS_S - 0.5, labelpad=1.5)
    ins.spines[["top", "right"]].set_visible(False)


def main():
    S.apply()
    mj = json.loads((MERG / "smilei_2d_mj_results.json").read_text())
    wx = json.loads((MERG / "warpx_weibel_results.json").read_text())
    comm = json.loads((MERG / "community_audit.json").read_text())["audit_1_smilei_tst1d_17"]
    w2 = json.loads((NL3D / "wave2_results.json").read_text())["part2_runs"]
    ctrl = json.loads((DIV / "option_a_controls.json").read_text())
    fig = plt.figure(figsize=(7.09, 5.45), facecolor="white")
    ax_a = fig.add_axes([0.095, 0.615, 0.38, 0.345])
    ax_b = fig.add_axes([0.605, 0.615, 0.38, 0.345])
    ax_c = fig.add_axes([0.095, 0.145, 0.38, 0.345])
    ax_d = fig.add_axes([0.605, 0.145, 0.38, 0.345])
    panel_a(ax_a); panel_b(ax_b, mj, ctrl); panel_c(ax_c, wx, comm); panel_d(ax_d, w2, ctrl)
    for x, y, s in ((0.005, 0.99, "a"), (0.515, 0.99, "b"), (0.005, 0.52, "c"),
                    (0.515, 0.52, "d")):
        S.letter(fig, x, y, s)
    out_pdf = ROOT / "figures/out/phase-occupancy.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(out_pdf.with_suffix(".png"), dpi=150)
    plt.close(fig)
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()

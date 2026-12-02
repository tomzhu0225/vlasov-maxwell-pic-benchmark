#!/usr/bin/env python3
"""Generate Figure 5 (theorem-oracle-ledger.pdf): what the proofs guarantee and where they apply.

One row per oracle: plain statement | abridged Lean 4 statement | assumptions | scope.
Panel b compares the lines a reader must audit with the lines checked by the kernel.
Line counts are those reported in Supplementary Note 1.
"""
import sys
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as S  # noqa: E402

ROOT = S.ROOT
MONO = "DejaVu Sans Mono"
FS_CODE = 7.6
AUDIT_LINES, OUR_PROOF, UPSTREAM = 57, 2654, 17473   # Supplementary Note 1 (imported module cone)

ROWS = [
    dict(title="Exterior fields",
         claim="Beyond the light sphere,\nprobe fields equal the\nfree-space evolution of\nthe initial fields",
         used="Figs 2 and 4",
         code=["theorem protected_probe",
               "  (h₁ : RegularOn s₁ T) (h₂ : RegularOn s₂ T)",
               "  (hE hB : s₁, s₂ agree at t=0 on ball(probe,T+δ))",
               "  (currents : s₁.J = s₂.J outside reachable S t)",
               "  (gap : T + δ < dist S probe) :",
               "  s₁.E (T,probe) = s₂.E (T,probe) ∧ s₁.B … = s₂.B …",
               "-- currents stay in R + ct: support_on (C² fields)"],
         assume="Smooth fields\non [0, T];\ncompact plasma,\nR + cT < a",
         scope=[1, 0, 1, 0.5]),
    dict(title="Yee invariance",
         claim="On a source-free Yee grid\nwith zero initial divergence,\nthe axial field stays zero",
         used="Figs 2 and 4",
         code=["theorem zero_axial_all_steps (r : ℝ) (s : State)",
               "  (hs : Compatible s) (n : ℕ) :",
               "  (advance r s n).magnetic.z = 0",
               "def Compatible (s : State) : Prop :=",
               "  divM s.magnetic = 0 ∧ s.magnetic.z = 0",
               "  ∧ (curlM s.electric).z = 0"],
         assume="Vacuum (J = 0)\nunbounded lattice;\nfinite grids and\nexterior: Tier D",
         scope=[0.5, 0.5, 0.5, 0.5]),
    dict(title="Phase-volume cap",
         claim="Mass in any phase-space\nregion stays below the cap;\nN markers always show\nthe marker floor",
         used="Figs 3 and 4",
         code=["theorem rvm_mass_cap (F : PhaseFlowOn E B T)",
               "  (hf : C¹ f) (heq : VlasovOn f E B T)",
               "  (ht : t ∈ [0,T]) :",
               "  ∫ z in S, f (t,z) ≤ level·|S| + excess f₀ level",
               "theorem marker_floor_from_antitone_density",
               "  (hanti : AntitoneOn ψ (Ici 0)) … :",
               "  reported N = 1 → ∃ k, 1−C N ≤ reported k − C k"],
         assume="Collisionless,\nsmooth phase\nflow; periodic\nbox: Tier D",
         scope=[1, 0.5, 1, 0]),
]
SCOPE_COLS = ["Open box", "Periodic box", "Collisionless", "Collisions, QED"]


def scope_dot(ax, x, y, v):
    kw = dict(ms=6.5, mec=S.INK, mew=0.6, ls="none", zorder=4)
    if v == 1:
        ax.plot(x, y, "o", mfc=S.INK, **kw)
    elif v == 0:
        ax.plot(x, y, "o", mfc="white", **kw)
    else:
        ax.plot(x, y, "o", mfc=S.INK, fillstyle="left", markerfacecoloralt="white", **kw)


def panel_a(ax, width, height):
    """Table drawn in inch coordinates (y measured downward from the top)."""
    ax.set_xlim(0, width); ax.set_ylim(height, 0); ax.axis("off")
    x_claim, x_code, x_ass, x_sc = 0.04, 1.50, 4.92, 5.82
    dx_sc = 0.25
    hdr_y = 0.90
    for x, lbl in ((x_claim, "What is proved"), (x_code, "Lean 4 statement (abridged)"),
                   (x_ass, "Assumes")):
        ax.text(x, hdr_y, lbl, fontsize=S.FS, fontweight="bold", ha="left", va="bottom")
    for k, lbl in enumerate(SCOPE_COLS):
        ax.text(x_sc + k * dx_sc, hdr_y, lbl, fontsize=S.FS_S - 0.3, rotation=55, ha="left",
                va="bottom", rotation_mode="anchor")
    ax.plot([0.02, width - 0.02], [hdr_y + 0.07, hdr_y + 0.07], color=S.INK, lw=0.7)
    row_h, y = 1.08, hdr_y + 0.11
    for i, r in enumerate(ROWS):
        if i % 2 == 0:
            ax.add_patch(plt.Rectangle((0.02, y), width - 0.04, row_h, fc=S.FILL, ec="none",
                                       zorder=0))
        ax.text(x_claim, y + 0.08, r["title"], fontsize=S.FS, fontweight="bold", va="top")
        ax.text(x_claim, y + 0.27, r["claim"], fontsize=S.FS_S - 0.5, va="top", linespacing=1.15)
        ax.text(x_claim, y + row_h - 0.06, r["used"], fontsize=S.FS_S - 0.5, color=S.GREY,
                va="bottom")
        for k, line in enumerate(r["code"]):
            col = S.GREY if line.startswith("--") else S.INK
            ax.text(x_code, y + 0.09 + k * 0.136, line, fontsize=FS_CODE, family=MONO,
                    color=col, va="top")
        ax.text(x_ass, y + 0.10, r["assume"], fontsize=S.FS_S - 0.5, va="top", linespacing=1.15)
        for k, v in enumerate(r["scope"]):
            scope_dot(ax, x_sc + k * dx_sc + 0.05, y + row_h / 2, v)
        y += row_h
    ax.plot([0.02, width - 0.02], [y + 0.02, y + 0.02], color=S.INK, lw=0.7)
    yl = y + 0.22
    for k, (v, lbl) in enumerate(((1, "Applies"), (0.5, "Needs a modeling assumption"),
                                  (0, "Does not apply"))):
        xx = [2.85, 3.65, 5.90][k]
        scope_dot(ax, xx, yl, v)
        ax.text(xx + 0.09, yl, lbl, fontsize=S.FS_S, va="center")


def panel_b(ax):
    labels = ["Statements and definitions\na reader must check",
              "Imported Lean proof\nmodules checked by kernel"]
    vals = [AUDIT_LINES, OUR_PROOF + UPSTREAM]
    ax.barh([1, 0], vals, height=0.55, color=[S.BLUE, S.LIGHT], zorder=3)
    ax.set_xscale("log"); ax.set_xlim(10, 1.5e5)
    ax.set_yticks([1, 0], labels=labels); ax.tick_params(axis="y", length=0)
    for yy, v in zip([1, 0], vals):
        ax.text(v * 1.18, yy, f"{v:,} lines", fontsize=S.FS_S, va="center", ha="left")
    ax.set_xlabel("Lines of Lean code")
    ax.set_ylim(-0.6, 1.6)
    S.axes(ax)


def main():
    S.apply()
    W, H_TAB, H = 7.09, 4.65, 5.95
    fig = plt.figure(figsize=(W, H), facecolor="white")
    ax_a = fig.add_axes([0.0, 1 - H_TAB / H, 1.0, H_TAB / H])
    panel_a(ax_a, W, H_TAB)
    ax_b = fig.add_axes([0.33, 0.072, 0.48, 0.125])
    panel_b(ax_b)
    S.letter(fig, 0.005, 0.995, "a")
    S.letter(fig, 0.005, 0.218, "b")
    out_pdf = ROOT / "figures/out/theorem-oracle-ledger.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(out_pdf.with_suffix(".png"), dpi=150)
    plt.close(fig)
    print(f"Wrote {out_pdf}")


if __name__ == "__main__":
    main()

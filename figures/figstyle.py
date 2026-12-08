"""Shared figure style for the manuscript (Figs 2-5).

Liberation Sans (Arial metrics), black text, Wong colour-blind-safe accents:
blue = proof-derived reference / fixed, vermilion = numerical error / stock defect,
orange = plasma, greys for controls and structure. Figures are drawn 7.09 in wide
and placed at text width (5.49 in, 0.774x), so FS=9.5 prints at ~7.4 pt and
FS_S=8.7 prints at ~6.7 pt.
"""
from pathlib import Path
import matplotlib as mpl
from matplotlib import font_manager as fm

ROOT = Path(__file__).resolve().parents[1]
for _f in (ROOT / "figures" / "fonts").glob("LiberationSans-*.ttf"):
    fm.fontManager.addfont(str(_f))

INK = "#1a1a1a"
GREY = "#7f7f7f"
LIGHT = "#bdbdbd"
FILL = "#f4f4f4"
BLUE = "#0072B2"
SKY = "#56B4E9"
ORANGE = "#E69F00"
VERM = "#D55E00"
PALE_VERM = "#fbe9e1"
PALE_BLUE = "#e3eff8"

FS = 9.5
FS_S = 8.7
FS_L = 13.0


def apply():
    mpl.rcParams.update({
        "font.family": "Liberation Sans", "font.size": FS,
        "mathtext.fontset": "custom", "mathtext.rm": "Liberation Sans",
        "mathtext.it": "Liberation Sans:italic", "mathtext.bf": "Liberation Sans:bold",
        "mathtext.sf": "DejaVu Sans", "mathtext.cal": "Liberation Sans:italic",
        "mathtext.fallback": "stixsans",
        "axes.labelsize": FS, "xtick.labelsize": FS_S, "ytick.labelsize": FS_S,
        "legend.fontsize": FS_S, "axes.labelcolor": INK, "text.color": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": INK,
        "axes.linewidth": 0.7, "xtick.major.width": 0.7, "ytick.major.width": 0.7,
        "xtick.minor.width": 0.45, "ytick.minor.width": 0.45,
        "xtick.major.size": 3.4, "ytick.major.size": 3.4,
        "pdf.fonttype": 42, "ps.fonttype": 42, "savefig.dpi": 300,
        "axes.unicode_minus": True, "legend.frameon": False,
    })


def axes(ax):
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(pad=2)


def letter(fig, x, y, s):
    fig.text(x, y, s, fontsize=FS_L, fontweight="bold", color=INK, va="top", ha="left")


KEYLINE = dict(arrowstyle="-", color=INK, lw=0.5, shrinkA=0, shrinkB=1.5)

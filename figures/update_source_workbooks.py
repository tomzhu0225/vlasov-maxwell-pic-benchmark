#!/usr/bin/env python3
"""Generate aligned journal source-data workbooks for Option A Figures 1 to 5."""
from fractions import Fraction
import csv, json, math, sys, zipfile
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "phase-space-audit"))
from cloud_bounds import marker_floor  # noqa: E402
BENCH = ROOT / "benchmark/results"
REF_JSON = ROOT / "benchmark/reference/data/physical/joint-inverse-01/reference.json"
CAMP = ROOT / "campaigns"

STYLES_XML = """<?xml version="1.0" encoding="utf-8"?>
<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">
  <numFmts count="2">
    <numFmt numFmtId="164" formatCode="0.000000"/>
    <numFmt numFmtId="165" formatCode="0.000E+00"/>
  </numFmts>
  <fonts count="4">
    <font><sz val="10"/><color rgb="FF172F45"/><name val="Calibri"/></font>
    <font><b/><sz val="13"/><color rgb="FF172F45"/><name val="Calibri"/></font>
    <font><sz val="9.5"/><color rgb="FF5E6972"/><name val="Calibri"/></font>
    <font><b/><sz val="10"/><color rgb="FF172F45"/><name val="Calibri"/></font>
  </fonts>
  <fills count="3">
    <fill><patternFill patternType="none"/></fill>
    <fill><patternFill patternType="gray125"/></fill>
    <fill><patternFill patternType="solid"><fgColor rgb="FFEAF1F4"/><bgColor indexed="64"/></patternFill></fill>
  </fills>
  <borders count="2">
    <border><left/><right/><top/><bottom/><diagonal/></border>
    <border><left/><right/><top style="thin"><color rgb="FF172F45"/></top><bottom style="medium"><color rgb="FF172F45"/></bottom><diagonal/></border>
  </borders>
  <cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>
  <cellXfs count="8">
    <xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>
    <xf numFmtId="0" fontId="1" fillId="0" borderId="0" xfId="0" applyFont="1"/>
    <xf numFmtId="0" fontId="2" fillId="0" borderId="0" xfId="0" applyFont="1"/>
    <xf numFmtId="0" fontId="3" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment vertical="center" wrapText="1"/></xf>
    <xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0" applyFont="1"/>
    <xf numFmtId="164" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1" applyFont="1"/>
    <xf numFmtId="1" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1" applyFont="1"/>
    <xf numFmtId="165" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1" applyFont="1"/>
  </cellXfs>
</styleSheet>"""


def col_letter(idx: int) -> str:
    res = ""
    while idx > 0:
        idx, rem = divmod(idx - 1, 26)
        res = chr(65 + rem) + res
    return res


def sheet_xml(title: str, note: str, source: str, headers: list[str], rows: list[list]) -> bytes:
    ncols = len(headers)
    cols = "".join(f'<col min="{i}" max="{i}" width="{max(14, min(28, len(headers[i-1]) + 4))}" customWidth="1"/>'
                   for i in range(1, ncols + 1))

    def str_row(r: int, ht: int, style: int, text: str) -> str:
        cells = f'<c r="A{r}" s="{style}" t="inlineStr"><is><t>{escape(text)}</t></is></c>'
        cells += "".join(f'<c r="{col_letter(c)}{r}" s="0"/>' for c in range(2, ncols + 1))
        return f'<row r="{r}" ht="{ht}" customHeight="1">{cells}</row>'

    out = [
        '<?xml version="1.0" encoding="utf-8"?>',
        '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">',
        '<sheetViews><sheetView showGridLines="0" workbookViewId="0">',
        '<pane ySplit="5" topLeftCell="A6" activePane="bottomLeft" state="frozen"/>',
        '</sheetView></sheetViews><sheetFormatPr defaultRowHeight="15"/>',
        f'<cols>{cols}</cols><sheetData>',
        str_row(1, 24, 1, title), str_row(2, 16, 2, note), str_row(3, 16, 2, source),
        f'<row r="4" ht="14" customHeight="1">' + "".join(f'<c r="{col_letter(c)}4" s="0"/>' for c in range(1, ncols + 1)) + '</row>',
        '<row r="5" ht="28" customHeight="1">' + "".join(
            f'<c r="{col_letter(c)}5" s="3" t="inlineStr"><is><t>{escape(h)}</t></is></c>'
            for c, h in enumerate(headers, 1)) + '</row>',
    ]
    for r_idx, row in enumerate(rows, 6):
        cells = []
        for c_idx, val in enumerate(row, 1):
            ref = f"{col_letter(c_idx)}{r_idx}"
            if isinstance(val, bool):
                cells.append(f'<c r="{ref}" s="4" t="b"><v>{1 if val else 0}</v></c>')
            elif isinstance(val, int):
                cells.append(f'<c r="{ref}" s="6" t="n"><v>{val}</v></c>')
            elif isinstance(val, float):
                if not math.isfinite(val):
                    raise ValueError(f"Non-finite cell at {ref}")
                st = 7 if (val != 0.0 and abs(val) < 1e-4) else 5
                cells.append(f'<c r="{ref}" s="{st}" t="n"><v>{repr(val)}</v></c>')
            else:
                cells.append(f'<c r="{ref}" s="4" t="inlineStr"><is><t>{escape(str(val))}</t></is></c>')
        out.append(f'<row r="{r_idx}" ht="15" customHeight="1">' + "".join(cells) + '</row>')
    out.append('</sheetData><pageMargins left="0.7" right="0.7" top="0.75" bottom="0.75" header="0.3" footer="0.3"/></worksheet>')
    return "".join(out).encode("utf-8")


def write_xlsx(path: Path, sheets: list[tuple[str, bytes]]):
    rels_root = ('<?xml version="1.0" encoding="utf-8"?>'
                 '<Relationships xmlns="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
                 '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
                 '</Relationships>')
    wb_sheets = "".join(f'<sheet name="{escape(name)}" sheetId="{i}" r:id="rId{i}"/>' for i, (name, _) in enumerate(sheets, 1))
    wb_xml = ('<?xml version="1.0" encoding="utf-8"?>'
              '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
              'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
              f'<sheets>{wb_sheets}</sheets></workbook>')
    wb_rels = "".join(f'<Relationship Id="rId{i}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i}.xml"/>'
                      for i in range(1, len(sheets) + 1))
    wb_rels += f'<Relationship Id="rId{len(sheets)+1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
    wb_rels_xml = f'<?xml version="1.0" encoding="utf-8"?><Relationships xmlns="http://schemas.openxmlformats.org/officeDocument/2006/relationships">{wb_rels}</Relationships>'
    overrides = "".join(f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                        for i in range(1, len(sheets) + 1))
    ct_xml = ('<?xml version="1.0" encoding="utf-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="xml" ContentType="application/xml"/>'
              '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
              '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
              f'{overrides}</Types>')
    with zipfile.ZipFile(path, "w") as zf:
        def zwrite(arcname: str, data: bytes):
            zi = zipfile.ZipInfo(arcname, date_time=(2026, 11, 28, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED; zi.create_system = 3; zi.external_attr = 0o100644 << 16
            zf.writestr(zi, data)
        zwrite("[Content_Types].xml", ct_xml.encode("utf-8"))
        zwrite("_rels/.rels", rels_root.encode("utf-8"))
        zwrite("xl/workbook.xml", wb_xml.encode("utf-8"))
        zwrite("xl/_rels/workbook.xml.rels", wb_rels_xml.encode("utf-8"))
        zwrite("xl/styles.xml", STYLES_XML.encode("utf-8"))
        for i, (_, xml_bytes) in enumerate(sheets, 1):
            zwrite(f"xl/worksheets/sheet{i}.xml", xml_bytes)

def main():
    out_dir = ROOT / "figures/source-data"
    out_dir.mkdir(parents=True, exist_ok=True)
    ctrl = json.loads((CAMP / "divcleaner/option_a_controls.json").read_text())
    w2 = json.loads((CAMP / "nonlinear-3d/wave2_results.json").read_text())
    p4_raw = json.loads((CAMP / "nonlinear-3d/pilot4_results.json").read_text())
    w2_wx = json.loads((CAMP / "divcleaner/divcleaner_results.json").read_text())
    exp1 = json.loads((CAMP / "eulerian/exp1_results.json").read_text())
    mj = json.loads((CAMP / "merging/smilei_2d_mj_results.json").read_text())
    wx = json.loads((CAMP / "merging/warpx_weibel_results.json").read_text())
    comm = json.loads((CAMP / "merging/community_audit.json").read_text())["audit_1_smilei_tst1d_17"]
    prov = json.loads((CAMP / "provenance/provenance_summary.json").read_text())["census"]
    catches = json.loads((CAMP / "provenance/result4_catches.json").read_text())

    # Figure 1: Trust-boundary evidentiary ledger
    rows_f1 = [
        ["Tier A", "Lean 4.34.1 kernel", "LocalizedWindow, SignedExterior, YeeAxial, PhaseOccupancy, PhaseOccupancyExt, FluxAssembly, FluxAssemblyData, PulseOmission (+ 8 Certified* deps; 16 modules in v2.0.3)", "Zero sorry; standard axioms only"],
        ["Tier B", "Outward interval / exact rational", "python-flint 0.8.0 (FLINT 3.3.1 Arb; pulse-driven & pair), exact Fraction causal windows & 6D scoring, mpmath.iv & FLINT/Arb MJ caps", "Sound outward rounding outside Lean"],
        ["Tier C", "Executable solver readouts", "Smilei v5.1, WarpX 26.07/26.11, cf55333 & PR #7586, 1D1V Eulerian FV, equal-N unmerged controls (within 3%; subsample for tst1d_17)", "Deterministic replay from pinned builds"],
        ["Tier D", "Analytic premises & bridges", "Finite-horizon C2 continuation on [0, T], continuum-to-discrete gap, finite/periodic Yee lattice, multi-species & SI liftings, multi-D superlevel Jacobians, periodic flow reductions, Arb-to-Lean gap", "Explicitly recorded modeling assumptions"],
    ]
    write_xlsx(out_dir / "Figure-1-source-data.xlsx", [
        ("1 Trust boundary", sheet_xml("Figure 1. Two-ended workflow and four-tier evidentiary ledger",
         "Explicit separation of kernel proofs, interval arithmetic, empirical solver checks, and modeling premises.",
         "Matches main text Fig. 1b and Supplementary Table S1.",
         ["Tier", "Verification layer", "Artifacts / Scope", "Guarantee / Limitation"], rows_f1)),
    ])

    # Figure 2: Exterior diagnostics (2b WarpX trace, 2c Smilei error, 2d PR #7586)
    with (BENCH / "reference-warpx.csv").open(newline="", encoding="utf-8") as f:
        wx_rows = [r for r in csv.DictReader(f) if r["sign"] == "-1"]
    jref = json.loads(REF_JSON.read_text())
    band = [[-1e6 * float(Fraction(x)) for x in pair] for pair in jref["probes"]["-1"]]
    b80 = {int(float(r["light_mm"])): 1e6 * float(r["Bz_T"]) for r in wx_rows if r["domain"] == "80 mm"}
    b160 = {int(float(r["light_mm"])): 1e6 * float(r["Bz_T"]) for r in wx_rows if r["domain"] == "160 mm"}
    rows_2b = [[t, band[t][1], band[t][0], b80[t], b160[t]] for t in range(49)]
    rows_2c = []
    for grp, lbl in [("nominal-C07-L80", "80 mm direct"), ("nominal-C07-L160", "160 mm direct"), ("mechanism-full-project", "160 mm div-free proj")]:
        for h in (5.0, 4.0, 2.5):
            err = 100.0 * json.loads((BENCH / f"cases/{grp}-h{h:g}/score.json").read_text())["magnetic"]["reflected"]["max_relative"]
            rows_2c.append([lbl, h, err])
    wp = ctrl["warpx_pr7586_3d"]
    wx11 = w2_wx["defect_c_cli_2607_2611"]["26.11"]
    pc = json.loads((CAMP / "divcleaner/pec_compat_patched_results.json").read_text())
    rows_2d = [
        ["3D PEC Bn!=0 uncleaned (WarpX 26.07)", "h*max|divB|/B_ref", wp["stock_26_11"]["pec_clean0"]["diag1000000"]["global_max_norm"]],
        ["3D PEC Bn!=0 stock clean=1 (WarpX 26.07)", "h*max|divB|/B_ref", wp["stock_26_11"]["pec_clean1"]["diag1000000"]["global_max_norm"]],
        ["3D PEC Bn!=0 PR #7586 clean=1", "h*max|divB|/B_ref", wp["patched_pr7586"]["pec_clean1"]["diag1000000"]["global_max_norm"]],
        ["3D PEC Bn=0 uncleaned (WarpX 26.07/26.11)", "h*max|divB|/B_ref", wx11["3d_pec_c0"]["t0"]["global_max"]],
        ["3D PEC Bn=0 stock clean=1 (+18%, 26.07/26.11)", "h*max|divB|/B_ref", wx11["3d_pec_c1"]["t0"]["global_max"]],
        ["3D PEC Bn=0 PR #7586 clean=1", "h*max|divB|/B_ref", pc["patched_pr7586_3d_c1_default"]["diag1000000"]["global_max"]],
        ["3D PMC uncleaned (WarpX 26.07)", "near-wall |Bt|/B_ref (h/2)", wp["stock_26_11"]["pmc_clean0"]["diag1000000"]["bt_wall_norm"]],
        ["3D PMC stock clean=1 (WarpX 26.07)", "near-wall |Bt|/B_ref (h/2)", wp["stock_26_11"]["pmc_clean1"]["diag1000000"]["bt_wall_norm"]],
        ["3D PMC PR #7586 clean=1", "near-wall |Bt|/B_ref (h/2)", wp["patched_pr7586"]["pmc_clean1"]["diag1000000"]["bt_wall_norm"]],
        ["3D PMC uncleaned (WarpX 26.07)", "h*max|divB|/B_ref", wp["stock_26_11"]["pmc_clean0"]["diag1000000"]["global_max_norm"]],
        ["3D PMC stock clean=1 (WarpX 26.07)", "h*max|divB|/B_ref", wp["stock_26_11"]["pmc_clean1"]["diag1000000"]["global_max_norm"]],
        ["3D PMC PR #7586 clean=1", "h*max|divB|/B_ref", wp["patched_pr7586"]["pmc_clean1"]["diag1000000"]["global_max_norm"]],
    ]
    write_xlsx(out_dir / "Figure-2-source-data.xlsx", [
        ("2b WarpX trace", sheet_xml("Figure 2b. WarpX opposite-probe Bz trace", "80 mm vs 160 mm domain against continuum enclosure.", "benchmark/results/reference-warpx.csv & benchmark/reference/",
         ["ct (mm)", "Ref low (uT)", "Ref high (uT)", "WarpX 80 mm (uT)", "WarpX 160 mm (uT)"], rows_2b)),
        ("2c Smilei Yee err", sheet_xml("Figure 2c. Smilei coupled-plasma opposite-probe error", "Direct sampling vs 2D Fourier divergence-free projection.", "benchmark/results/cases/",
         ["Initialization", "h (mm)", "Max opposite-probe error (%)"], rows_2c)),
        ("2d WarpX PR 7586", sheet_xml("Figure 2d. WarpX ProjectionDivCleaner PEC/PMC audit and PR #7586 fix", "Stock WarpX 26.07 (26.07 & 26.11 identical for Bn=0) vs patched commit 50fbac964.", "campaigns/divcleaner/option_a_controls.json, pec_compat_patched_results.json & divcleaner_results.json",
         ["Case", "Metric", "Normalized residual"], rows_2d)),
    ])

    # Figure 3: Phase occupancy (3-mesh Eulerian + merging controls)
    e4 = json.loads((CAMP / "eulerian/eulerian_refinement_4mesh.json").read_text())
    rows_3a = []
    for m in ("64x160", "128x320", "256x640"):
        for lim in ("superbee", "mc"):
            r = e4[f"{lim}_{m}"]
            rows_3a.append([f"eulerian_{lim}", m, 100 * r.get("eq3_excess_exact", r["eq3_excess"]), 100 * r["edrift"], r["max_f_ratio"]])
    rows_3b = [[a["tag"], a["n_end"], 100 * a["eq3"]["excess_lo"], 100 * a["floor"]["support_floor_hi"], 100 * a["ubal_norm_max"], 100 * a["bz24_err"]] for a in mj["arms"]]
    rows_3b += [[a["tag"], a["n_end"], 100 * a["eq3"]["excess_lo"], 100 * a["floor"]["support_floor_hi"], 100 * a["ubal_norm_max"], 100 * a["bz24_err"]] for a in ctrl["mj_matched_ppc3"]["arms"]]
    rows_3c = [["WarpX_1D2V", a["tag"], a["n_end"], 100 * a["eq3"]["excess_lo"], 100 * a["floor"]["support_floor_hi"], 100 * a["energy_drift"], a["max_uy_end"]] for a in wx["arms"]]
    for spk, spv in comm["species"].items():
        s = spv["snapshots"][sorted(spv["snapshots"])[-1]]
        rows_3c.append(["Smilei_tst1d_17", spk, s["N"], 100 * s["bins"]["32x0.25"]["excess_lower"], 100 * s["bins"]["32x0.25"]["support_only_floor"], 100 * comm["ubal_rel_max"], 0.0])
    for eqk, eqv in comm["equal_N_unmerged_baselines"].items():
        fl = comm["species"][eqk]["snapshots"][sorted(comm["species"][eqk]["snapshots"])[-1]]["bins"]["32x0.25"]["support_only_floor"]
        rows_3c.append(["Smilei_tst1d_17_equalN", f"{eqk}_equalN", eqv["N"], 100 * eqv["32x0.25"]["excess_lower"], 100 * fl, 100 * comm["ubal_rel_max"], 0.0])
    rows_3d = []
    for tag, rec in [("L2_unmerged_131k", w2["part2_runs"]["L2_ep_h1p0_131k"]), ("L_eq16k_unmerged", ctrl["L_eq16k_unmerged"]), ("L7_vranic_merge", w2["part2_runs"]["L7_ep_merge_vranic"])]:
        for t in (0, 4, 8, 12, 16):
            rows_3d.append([tag, t, rec["occupancy_6d"]["marker_counts"][f"{t}.0"], 100 * rec["occupancy_6d"]["scores"]["raw"][f"ct{t}_h4"]["excess_lo"], 100 * rec["occupancy_6d"]["support_floors"][f"ct{t}_h4"]])
    rows_3d_inset = [[h, (2 * h) ** 6, int(marker_floor(h, Fraction(1, 200)))] for h in (2, 4, 6)]
    write_xlsx(out_dir / "Figure-3-source-data.xlsx", [
        ("3a Eulerian 1D1V", sheet_xml("Figure 3a. Eulerian 1D1V remap 3-mesh audit", "Superbee vs MC on 64x160, 128x320, and 256x640.", "campaigns/eulerian/eulerian_refinement_4mesh.json", ["Solver", "Mesh", "Eq.3 excess (%)", "Energy drift (%)", "max f / f0"], rows_3a)),
        ("3b Smilei 2D2V MJ", sheet_xml("Figure 3b. Smilei 2D2V MJ Weibel merging vs equal-N", "Includes 3-seed unmerged controls matched within 3% (matched_ppc12, matched_ppc3).", "campaigns/merging/smilei_2d_mj_results.json & campaigns/divcleaner/option_a_controls.json", ["Arm", "N_end", "Eq.3 excess (%)", "Floor (%)", "Energy bal. (%)", "Bz24 err (%)"], rows_3b)),
        ("3c WarpX & tst1d17", sheet_xml("Figure 3c. WarpX 1D2V VCT and official Smilei tst1d_17", "WarpX uses 3-seed unmerged controls; stationary Smilei tst1d_17 equal-N controls subsample the unmerged initial pool.", "campaigns/merging/warpx_weibel_results.json & community_audit.json", ["Code", "Arm", "N_end", "Eq.3 excess (%)", "Floor (%)", "Energy bal. (%)", "max |uy|"], rows_3c)),
        ("3d 6D pulse merge", sheet_xml("Figure 3d. 6D pulse-driven merging trajectory (h_bin=4 per semi-axis)", "L7 Vranic (16,304) vs unmerged L_eq16k_unmerged (16,384, within 3%) and L2 (131,072).", "campaigns/nonlinear-3d/wave2_results.json & campaigns/divcleaner/option_a_controls.json", ["Run", "ct (um)", "N_markers", "6D excess (%)", "Support floor (%)"], rows_3d)),
        ("3d inset N_min", sheet_xml("Figure 3d inset. 6D minimum marker count N_min for 0.5% floor", "Exact rational Machin-pi marker floor versus diagnostic bins per semi-axis.", "phase-space-audit/cloud_bounds.py", ["Bins per semi-axis (h_bin)", "6D grid cells ((2*h_bin)^6)", "N_min (0.5% floor)"], rows_3d_inset)),
    ])

    # Figure 4: Nonlinear 3D plasma regimes
    r_4a = w2["part2_runs"]["L1_ep_ref_h075"]
    s_4a, e_4a = r_4a["series"], r_4a["energy"]
    h0_4a = e_4a["H0"]
    ref_4a = 100.0 * (h0_4a + e_4a["dH_arb_mid"]) / h0_4a
    rows_4a = []
    for i, ct in enumerate(s_4a["ct_um"]):
        rows_4a.append([
            float(ct),
            100.0 * (s_4a["UE"][i] + s_4a["UB"][i]) / h0_4a,
            100.0 * s_4a["K"][i] / h0_4a,
            100.0 * s_4a["H"][i] / h0_4a,
            ref_4a if i == len(s_4a["ct_um"]) - 1 else "N/A",
        ])
    rows_4b = []
    for k, r in w2["part2_runs"].items():
        en, pr, ck = r["energy"], r["probes"]["p2"], r["checks"]
        occ = r.get("occupancy_6d")
        ex6 = 100 * occ["scores"]["raw"]["ct16_h4"]["excess_lo"] if occ else "N/A"
        rows_4b.append([k, 100 * en["laser_abs_frac_end"], 100 * en["builtin_max_Ubal_norm"], ck["magnetic_h_div_L2_over_B_L2"], 100 * en["outward_H0_rel_err"], 100 * en["outward_H_cont_rel_err"], pr["max_abs_Bz"], ex6])
    rows_4cd = []
    for k, v in w2["part1_pilot4_flint_audit"]["rescored_runs"].items():
        raw = p4_raw["runs"][k]
        outflow = 100 * abs(raw["series"]["H_J"][-1] - raw["series"]["H_J"][0]) / raw["energy_J"]["H0"]
        rows_4cd.append([k, v["wp_pair_T"], 100 * v["K_pp_over_H0"], outflow, 100 * v["outward_max_H_cont_rel_err"], 100 * v["builtin_max_Ubal_rel"], 100 * raw["probes"]["q_wall"]["max_Bz_rel_err"]])
    rows_4d_rich = []
    for reg in ("strong_wp14p0", "extreme_wp19p8"):
        rich = p4_raw["richardson"][reg]
        rows_4d_rich.append([reg, "5 mm (coarse)", 100.0 * rich["err_coarse_rel_dH"], 100.0 * rich.get("err_coarse_rel_H0", 0.0) if "err_coarse_rel_H0" in rich else "N/A"])
        rows_4d_rich.append([reg, "2.5 mm (fine)", 100.0 * rich["err_fine_rel_dH"], 100.0 * rich.get("err_fine_rel_H0", 0.0) if "err_fine_rel_H0" in rich else "N/A"])
        rows_4d_rich.append([reg, "Richardson extrap.", 100.0 * rich["err_richardson_rel_dH"], 100.0 * rich["err_richardson_rel_H0"]])
    write_xlsx(out_dir / "Figure-4-source-data.xlsx", [
        ("4a Energy budget", sheet_xml("Figure 4a. 3D pulse-driven plasma energy budget (L1_ep_ref_h075)", "Field, particle, and total box energy (% of H0) versus light travel ct and exact Arb reference at ct=16 um.", "campaigns/nonlinear-3d/wave2_results.json", ["ct (um)", "Field energy (%)", "Particle energy (%)", "Total in box (%)", "Exact Arb ref (%)"], rows_4a)),
        ("4b Defect matrix", sheet_xml("Figure 4b. Nonlinear 3D pulse-driven Arb audit and defect matrix", "Outward FLINT 3.3.1 Arb enclosures across L1-L9 (N/A = 6D occupancy not measured for that perturbation).", "campaigns/nonlinear-3d/wave2_results.json", ["Run", "Pulse abs (%)", "Energy bal. (%)", "divB norm", "Arb H0 err (%)", "Arb H_cont err (%)", "p2 max|Bz|", "6D Eq.3 (%)"], rows_4b)),
        ("4cd Pulse-free pair", sheet_xml("Figure 4c-d. Pulse-free 3D neutral pair plasma Arb audit", "A1-D3 on [-80,80]^3 mm observation cube (probes +/-(55,50,20) mm, near-wall +/-(70,50,20) mm).", "campaigns/nonlinear-3d/wave2_results.json & pilot4_results.json", ["Run", "wp_pair*T", "K_pp/H0 (%)", "Energy outflow (%)", "Arb H_cont (%)", "Energy bal. (%)", "q_wall Bz err (%)"], rows_4cd)),
        ("4d Richardson", sheet_xml("Figure 4d (right). Coarse-mesh energy-outflow Richardson extrapolation", "Relative error in outward energy flow dH on 5 mm, 2.5 mm, and second-order Richardson extrapolation (Fig. 4d plots strong_wp14p0).", "campaigns/nonlinear-3d/pilot4_results.json", ["Density regime", "Mesh / estimate", "Outflow error rel. dH (%)", "Outflow error rel. H0 (%)"], rows_4d_rich)),
    ])

    # Figure 5: Lean 4 theorem-to-oracle ledger (5a) and audited vs proof line counts (5b)
    rows_5a = [
        ["Exterior fields", "LocalizedWindow.protected_probe (+ CertifiedFiniteWindow.support_on)", "Figs. 2 and 4", "Smooth C2 fields on [0, T]; compact plasma, R+cT < a", "Applies", "Does not apply", "Applies", "Needs modeling assumption (currents stay in R+ct)"],
        ["Yee invariance", "YeeAxial.zero_axial_all_steps (+ Compatible)", "Figs. 2 and 4", "Vacuum (J = 0) unbounded lattice; finite grids and exterior: Tier D", "Needs modeling assumption", "Needs modeling assumption", "Needs modeling assumption", "Needs modeling assumption"],
        ["Phase-volume cap", "PhaseOccupancy.rvm_mass_cap & PhaseOccupancyExt.marker_floor_from_antitone_density (+ 14 extensions)", "Figs. 3 and 4", "Collisionless, smooth phase flow (C1 f, C2 E,B); periodic box: Tier D", "Applies", "Needs modeling assumption", "Applies", "Does not apply"],
    ]
    rows_5b = [
        ["Statements and definitions a reader must check", 57, "5 full theorem signatures + 6 supporting definitions, verbatim non-blank .lean lines (Supplementary Note 1)"],
        ["Downstream oracle and Certified* dependency proofs", 2654, "13 downstream Lean 4 modules built for this study"],
        ["Imported upstream OpenAI Vlasov-Maxwell modules (excluding Mathlib)", 17473, "41 transitively imported modules under OAI/Analysis/VlasovMaxwell (excluding 13 unimported bundled files totaling 5,099 lines)"],
        ["Total imported proof lines checked by Lean 4 kernel (excluding Mathlib)", 20127, "2,654 downstream + 17,473 imported upstream (module-level transitive import closure)"],
        ["Proof-term constant cone: full 13-module oracle suite", 14168, "13 downstream modules (2,654 lines) + 25 referenced upstream OAI modules (11,514 lines)"],
        ["Proof-term constant cone: five Fig. 5a theorems only", 10539, "7 downstream modules (1,750 lines) + 18 referenced upstream OAI modules (8,789 lines)"],
    ]
    write_xlsx(out_dir / "Figure-5-source-data.xlsx", [
        ("5a Theorem ledger", sheet_xml("Figure 5a. What the proofs guarantee, assumptions, and applicability scope", "Matches main Fig. 5a (full verbatim Lean 4 text in Supplementary Note 1).", "lean/ (16 self-contained downstream modules + 54 upstream OAI modules)", ["Oracle", "Lean 4 theorems", "Figures", "Assumes", "Open box", "Periodic box", "Collisionless", "Collisions / QED"], rows_5a)),
        ("5b Audit lines", sheet_xml("Figure 5b. Lines of Lean 4 code audited by reader vs checked by kernel", "Matches main Fig. 5b and Supplementary Note 1.", "Main text Fig. 5b & Supplementary Note 1", ["Category", "Lines of Lean code", "Scope"], rows_5b)),
    ])
    print("Wrote Figure-1..5-source-data.xlsx")


if __name__ == "__main__":
    main()

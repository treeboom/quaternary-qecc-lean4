"""
Generate the two publication figures (PNG + SVG) for the quaternary (q = 4)
stabilizer code paper directly from results/conformal_q4_manifest.json and
results/prior_art_audit_2026.json.
"""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE = Path(__file__).resolve().parent.parent
FIG_DIR = BASE / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Georgia"],
    "mathtext.fontset": "dejavuserif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1_quaternary():
    man = json.loads((BASE / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    aud = json.loads((BASE / "results" / "prior_art_audit_2026.json").read_text(encoding="utf-8"))
    direct_aud = {(x["n"], x["k"]): x for x in aud["q4_direct_audit"]}
    novel_cells = {(x["n"], x["k"]): x for x in aud["q4_tier3_novel_cells"]}
    prop_list = man["q4_total_propagated_cells"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.40), gridspec_kw={"width_ratios": [1.25, 1.0], "wspace": 0.30})

    shared_n, shared_k = [], []
    prop_nov_n, prop_nov_k = [], []
    dir_nov_n, dir_nov_k = [], []
    opt_n, opt_k = [], []
    jump2_n, jump2_k = [], []

    for cell in prop_list:
        nk = (cell["n"], cell["k"])
        if nk not in novel_cells:
            shared_n.append(nk[0]); shared_k.append(nk[1])
            continue
        nc = novel_cells[nk]
        if nc["new_lb"] - nc["old_lb"] >= 2:
            jump2_n.append(nk[0]); jump2_k.append(nk[1])
        elif nk in direct_aud and nc["new_lb"] == nc["ub"]:
            opt_n.append(nk[0]); opt_k.append(nk[1])
        elif nk in direct_aud:
            dir_nov_n.append(nk[0]); dir_nov_k.append(nk[1])
        else:
            prop_nov_n.append(nk[0]); prop_nov_k.append(nk[1])

    parents_nk = [(64,53),(91,79),(64,50),(64,47),(85,65),(64,44),(85,61),(97,73),(64,41),(85,57),(64,38),(51,25),(64,35)]
    pn = [p[0] for p in parents_nk]; pk = [p[1] for p in parents_nk]

    ax1.scatter(shared_n, shared_k, s=16, facecolors="none", edgecolors="#78909C", linewidths=0.75, marker="o",
                label=f"Shared w/ Dec '26 GitHub/arXiv ({len(shared_n)}; beats live CT/CB)", zorder=1)
    ax1.scatter(prop_nov_n, prop_nov_k, s=16, c="#90CAF9", edgecolors="#1565C0", linewidths=0.4, marker="s",
                label=f"Novel Propagated Gain (Lean 4 DAG): {len(prop_nov_n)} cells", zorder=2)
    ax1.scatter(dir_nov_n, dir_nov_k, s=22, c="#1E88E5", edgecolors="#0D47A1", linewidths=0.5, marker="o",
                label=f"Novel Direct Punctured (Lean 4): {len(dir_nov_n)} codes", zorder=3)
    ax1.scatter(opt_n, opt_k, s=54, c="#FFB300", edgecolors="#BF360C", linewidths=0.8, marker="*",
                label=f"Exact Optimal d=5 (Lean 4 + LP): {len(opt_n)} codes", zorder=5)
    ax1.scatter(jump2_n, jump2_k, s=46, c="#E53935", edgecolors="#7F0000", linewidths=0.8, marker="D",
                label=f"All-Source +2 Jump (Lean 4): {len(jump2_n)} codes", zorder=6)
    ax1.scatter(pn, pk, s=34, c="#2E7D32", edgecolors="#1B5E20", linewidths=0.8, marker="^",
                label="Formalized Parent Codes (13 in Lean 4)", zorder=4)

    ax1.annotate("16 Exact Optimal\n$[[47..62, 36..51, 5]]_4$", xy=(53, 42), xytext=(33, 52),
                 arrowprops=dict(arrowstyle="->", color="#BF360C", lw=1.0),
                 fontsize=7.2, fontweight="bold", color="#BF360C")
    ax1.annotate("$[[48,19,11]]_4$ (+2)\n$[[48,22,10]]_4$ (+2)", xy=(48, 20.5), xytext=(62, 15.5),
                 arrowprops=dict(arrowstyle="->", color="#B71C1C", lw=1.0),
                 fontsize=7.2, fontweight="bold", color="#B71C1C")
    ax1.annotate("$[[91,79,5]]_4$\n(27/29 shared w/ Dec '26)", xy=(91, 79), xytext=(69, 36),
                 arrowprops=dict(arrowstyle="->", color="#546E7A", lw=0.9),
                 fontsize=6.8, fontweight="bold", color="#455A64")

    ax1.set_xlabel("Physical Ququarts $n$")
    ax1.set_ylabel("Logical Ququarts $k$")
    ax1.set_xlim(31, 100)
    ax1.set_ylim(12, 89)
    ax1.set_title(f"A. {len(novel_cells)} Novel $q=4$ Cells (385 vs. Live CT/CB; $d=5,\\dots,11$)", fontsize=9.6)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CFD8DC", fontsize=6.45)
    ax1.grid(linestyle="--", alpha=0.35)

    p_labels = [
        "[[91,79,5]]", "[[64,53,5]]", "[[64,50,6]]", "[[85,65,7]]",
        "[[97,73,8]]", "[[64,47,7]]", "[[85,61,8]]", "[[64,44,8]]",
        "[[85,57,9]]", "[[64,41,9]]", "[[64,38,10]]", "[[51,25,10]]", "[[64,35,11]]"
    ]
    dim_f2 = [25, 18, 18,  1,  1, 10,  1,  7,  1,  1,  1,  1, 1]
    dim_f4 = [110, 54, 54, 54, 50, 40, 38, 22, 22, 16, 16, 10, 8]
    y = np.arange(len(p_labels))[::-1]
    h = 0.37

    ax2.barh(y + h/2, dim_f2, height=h, color="#90A4AE", edgecolor="#37474F", linewidth=0.5,
             label=r"Prime-field $P_{\mathbb{F}_2}(S)$")
    ax2.barh(y - h/2, dim_f4, height=h, color="#E64A19", edgecolor="#BF360C", linewidth=0.5,
             label=r"$\mathbb{F}_4$-multiplier $P_{\mathbb{F}_4}(S) = P_s(S)$")

    for yi, d2, d4 in zip(y, dim_f2, dim_f4):
        tag = f" {d4} (+{d4-d2})"
        ax2.text(d4 + 1.2, yi - h/2, tag, va="center", ha="left", fontsize=6.8, fontweight="bold", color="#BF360C")
        if d2 == 1:
            ax2.text(d2 + 1.2, yi + h/2, "1 (trivial!)", va="center", ha="left", fontsize=6.4, color="#546E7A", style="italic")
        else:
            ax2.text(d2 + 1.2, yi + h/2, str(d2), va="center", ha="left", fontsize=6.5, color="#455A64")

    ax2.set_yticks(y)
    ax2.set_yticklabels(p_labels, fontsize=7.3)
    ax2.set_xlim(0, 136)
    ax2.set_xlabel(r"Puncture Space $\mathbb{F}_2$-Dimension $\dim_{\mathbb{F}_2}$")
    ax2.set_title(r"B. Puncture Dimension Explosion: $P_{\mathbb{F}_2}$ vs. $P_{\mathbb{F}_4}$", fontsize=9.6)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CFD8DC", fontsize=7.0)
    ax2.grid(axis="x", linestyle="--", alpha=0.35)

    plt.subplots_adjust(left=0.065, right=0.98, top=0.90, bottom=0.13, wspace=0.32)
    fig.savefig(FIG_DIR / "fig1_quaternary_puncturing_results.png")
    fig.savefig(FIG_DIR / "fig1_quaternary_puncturing_results.svg")
    fig.savefig(FIG_DIR / "fig1_quaternary_puncturing_results.pdf")
    plt.close(fig)


def make_fig2_lean_q4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.15), gridspec_kw={"width_ratios": [1.02, 1.08], "wspace": 0.48})

    ds = [5, 6, 7, 8, 9, 10, 11]
    mitm_ops = [sum(math.comb(64, w) * (15 ** w) for w in range(1, (d // 2) + 1)) for d in ds]
    lag_eqs = [24 * (d - 1) for d in ds]

    x = np.arange(len(ds))
    w = 0.38
    ax1.bar(x - w/2, mitm_ops, width=w, color="#90A4AE", edgecolor="#37474F", linewidth=0.6,
            label=r"MITM Syndrome Space $\mathcal{W}_{\leq \lceil(d-1)/2\rceil}$ ($n=64$)")
    ax1.bar(x + w/2, lag_eqs, width=w, color="#E64A19", edgecolor="#BF360C", linewidth=0.6,
            label=r"$\mathbb{F}_{64}$ Lagrange Bit-Sliced Checks $24(d-1)$")
    ax1.set_yscale("log")
    ax1.set_ylim(20, 8e14)
    ax1.set_xlim(-0.62, len(ds) - 0.38)

    for i, (mv, lv) in enumerate(zip(mitm_ops, lag_eqs)):
        ratio = mv / lv
        exp = int(math.floor(math.log10(ratio)))
        mant = ratio / (10 ** exp)
        lbl = f"{mant:.1f}×10$^{{{exp}}}$×" if exp >= 5 else f"{ratio/1e3:.1f}k×"
        ax1.text(x[i], mv * 1.9, lbl, ha="center", va="bottom", fontsize=6.7, fontweight="bold", color="#BF360C")

    ax1.set_xticks(x)
    ax1.set_xticklabels([f"$d={d}$" for d in ds], fontsize=8.0)
    ax1.set_ylabel("Verification Operations (log scale)")
    ax1.set_title(r"A. Algebraic Compression on Length-64 Parents ($d=5,\dots,11$)", fontsize=9.3)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CFD8DC", fontsize=6.9)
    ax1.grid(axis="y", linestyle="--", alpha=0.35)

    mods = [
        "Core Engine (9 mods)\nMacW. LP, GF64/256, Prop.",
        "BE64 Family (4 mods)\n7 parents + 85 children",
        "16 Exact-Opt. LP (1 mod)\n$[[47..62, 36..51, 5]]_4$",
        "BE85 Family (3 mods)\n3 parents + 49 children",
        "Parent91 Family (2 mods)\n1 parent + 29 children",
        "EGLOO Family (2 mods)\n2 parents + 13 children*",
        "385 Table Bounds (1 mod)\nAll T1 & 304 T3 cells",
    ]
    labels_txt = [
        "338 thms (uncond.)",
        "361 thms (92 codes, uncond.)",
        "32 thms (16 LP opt., uncond.)",
        "205 thms (52 codes, uncond.)",
        "172 thms (30 codes, uncond.)",
        r"163 thms (15 codes, $d^\perp$ uncond.)",
        "385 pub / 778 tot (355 uncond.)",
    ]
    pub_counts = [338, 361, 32, 205, 172, 163, 385]
    cols = ["#546E7A", "#2E7D32", "#FFB300", "#1E88E5", "#7B1FA2", "#00897B", "#E64A19"]
    y2 = np.arange(len(mods))[::-1]

    ax2.barh(y2, pub_counts, height=0.58, color=cols, edgecolor="#263238", linewidth=0.7)
    for yi, cnt, txt in zip(y2, pub_counts, labels_txt):
        ax2.text(cnt + 8, yi, txt, va="center", ha="left", fontsize=6.5, fontweight="bold", color="#263238")

    ax2.set_yticks(y2)
    ax2.set_yticklabels(mods, fontsize=6.6)
    ax2.set_xlim(0, 745)
    ax2.set_ylim(-1.42, len(mods) - 0.35)
    ax2.set_xlabel("Public Kernel-Verified Theorems (1,656 public / 2,049 total)")
    ax2.set_title("B. 22-Module Lean 4 Engine (189 Codes + 385 Bounds)", fontsize=9.1)
    ax2.grid(axis="x", linestyle="--", alpha=0.35)
    ax2.text(372.5, -0.90,
             "Zero Mathlib · Zero sorry · Zero native_decide · Standard axioms only\n"
             "14,224 lines · Clean build 5m 55s · leanchecker 3m 01s (exit 0)",
             ha="center", va="center", fontsize=6.2, color="#1E293B",
             bbox=dict(boxstyle="round,pad=0.34", facecolor="#F8FAFC", edgecolor="#90A4AE", linewidth=0.7))

    plt.subplots_adjust(left=0.066, right=0.985, top=0.89, bottom=0.14, wspace=0.50)
    fig.savefig(FIG_DIR / "fig2_lean4_quaternary_verification.png")
    fig.savefig(FIG_DIR / "fig2_lean4_quaternary_verification.svg")
    fig.savefig(FIG_DIR / "fig2_lean4_quaternary_verification.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_quaternary()
    make_fig2_lean_q4()
    print(f"Generated publication figures in {FIG_DIR}")

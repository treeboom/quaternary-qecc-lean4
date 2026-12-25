# Explicit Quaternary Stabilizer Codes via $\mathbb{F}_4$-Multiplier Puncturing and Mathlib-Free Lean 4 Kernel Verification

**Author:** W. P. Huibregtse *(developed with extensive assistance from **Antigravity**, Google DeepMind — see Acknowledgments in the paper)*  
**License:** MIT (`LICENSE`)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)

This repository contains the complete, self-contained **Lean 4.37.1** formal verification engine (`QECCProof` — zero Mathlib, zero SAT/SMT oracles, zero `sorry`, zero `native_decide`, externally replayed via `leanchecker`), explicit **Grassl `[Hx | Hz]` check-matrix bundles**, an executable **Magma** verification script, and reproducible **three-tier prior-art audit** scripts with Git-tracked table snapshots for **176 direct pure quaternary ($q = 4$) stabilizer codes**.

---

## Headline Results (Three-Tier Audited, December 25, 2026)

| Comparison Baseline (Closed under Propagation) | Improved $q=4$ Cells | Direct Pure Codes | Exact Optimal ($d=5$) | $+2$ Distance Jumps |
|---|---:|---:|---:|---:|
| **Tier 1:** Live `codetables.de` + Expanded `CertBounds` (84,842 cells) | **385** | **176** | **16** | **7** |
| **Tier 2:** Tier 1 + `arXiv:2612.33468v1` (Dec. 20, 2026) | **379** | **176** | **16** | **4** |
| **Tier 3:** Tier 2 + Five Public Dec. 2026 GitHub/Zenodo Collections\* | **304** | **140** (**134** irred.) | **16** | **2** (`[[48,19,11]]_4`, `[[48,22,10]]_4`) |

*\*Audited Dec. 2026 collections (`scripts/audit_2026_prior_art.py`, reproducible offline against the Git-tracked 5,150-cell snapshots in `data/`): `verifyhash/coding-theory-records`, `verifyhash/boolean-circuits` (v1.4.0, Dec. 13, 2026; Zenodo `10.5281/zenodo.25159331`), `ramuza0113-sketch/qecc-codetables-2026`, `nondoli11/quaternary-code-records`, and `omar7550/stabilizer-codetables-records`. All 140 novel direct pure codes strictly beat every audited source; 134 are propagation-irreducible (the remaining 6 supply direct pure constructions at cells also reachable via impure propagation from our BE64 codes). Note: journal articles, preprints, and Zenodo records outside those eight named sources were not exhaustively audited.*

### Key Highlights
- **16 Exact-Optimal Pure $d=5$ Codes (Lean 4 Kernel-Verified):** `[[n, n-11, 5]]_4` for every $n \in \{47, 48, \dots, 62\}$ — raising `codetables.de`, `CertBounds`, and all eight audited sources from `4–5` to **exact optimal `5`** ($d_{\text{pure}} \ge 5$ proved in Lean 4; $d_{\max} \le 5$ from external LP bounds).
- **2 All-Source $+2$ Distance Jumps (Lean 4 Kernel-Verified):** `[[48, 19, 11]]_4` (`9–15 -> 11–15`) and `[[48, 22, 10]]_4` (`8–13 -> 10–13`), unconditionally proved pure in Lean 4 with zero open hypotheses.
- **92 Quaternary Codes Certified in Pure Lean 4 Kernel (`490` theorems across `4,129` lines):** All **7** length-64 Bierbrauer–Edel parents ($d = 5, \dots, 11$) via an elementary $\mathbb{F}_{64}$ *Extended Lagrange–Vandermonde Pure-Distance Theorem*, chained with a formalized *Conformal-Symplectic Pure Puncturing Theorem* to certify all **85** punctured children (**84/85** strictly new and propagation-irreducible across all audited sources).

---

## Independent Verification & Reproduction

### 1. Lean 4 Pure-Kernel Verification & External `leanchecker` Replay
Requires Lean `4.37.1` (pinned in `lean/lean-toolchain`; **zero external Lean dependencies / zero Mathlib**):

```bash
cd lean
lake build
lake exe qeccproof
lake env leanchecker QECCProof
```

All 8 quaternary modules compile cleanly from scratch in **2 min 42 s** wall clock, depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), contain **zero `sorry`** and **zero `native_decide`**, and pass standalone kernel replay via `leanchecker` in **1 min 23 s**.

### 2. Magma Verification of All 176 Direct Pure $q=4$ Codes
```bash
magma results/certificates/verify_all_176_q4_records.m
```
Verifies trace-symplectic commutativity $\operatorname{Tr}_{\mathbb{F}_4/\mathbb{F}_2}(H_X H_Z^T + H_Z H_X^T) = 0$ and exact $\mathbb{F}_2$-rank $2(n-k)$ for every direct code.

### 3. Three-Tier Prior-Art Audit & Non-BE64 Parent Purity Verification
```bash
python scripts/audit_2026_prior_art.py
python scripts/verify_non_be64_parents_purity.py
python scripts/export_submission_certificates.py
```

---

## Repository Structure

```text
├── lean/
│   ├── lean-toolchain                       # leanprover/lean4:v4.37.1
│   ├── lakefile.toml                        # QECCProof library + qeccproof executable
│   ├── QECCProof.lean & Main.lean           # Root module & summary CLI
│   └── QECCProof/
│       ├── StabilizerQ4.lean                # F_4 trace-symplectic formalism & Pure Puncturing Theorem (683 lines, 43 thms)
│       ├── GF64Lagrange.lean                # GF(64) field, trace bridge & Lagrange-Vandermonde Theorem (807 lines, 60 thms)
│       ├── FastCheckQ4.lean                 # O(log n) tree-XOR parity & 64-bit GMP bit-sliced checkers (357 lines, 19 thms)
│       ├── FastVandermonde.lean             # Precomputed 10x6 Vandermonde target table (134 lines, 7 thms)
│       ├── CodeQ4_BE64_Parents.lean         # 7 length-64 Bierbrauer-Edel parents, d = 5..11 (206 lines, 21 thms)
│       ├── CodeQ4_Records_D5.lean           # 24 pure d = 5 codes incl. 16 exact-optimal (552 lines, 96 thms)
│       ├── CodeQ4_Records_D6_D7.lean        # 40 pure d = 6..7 codes, all novel (904 lines, 160 thms)
│       └── CodeQ4_Records_D8_D11.lean       # 21 pure d = 8..11 codes incl. [[48,19,11]]_4, [[48,22,10]]_4 (486 lines, 84 thms)
├── data/
│   ├── codetables_q4_snapshot_20261225.csv  # 5,150-cell live codetables.de q=4 snapshot (Dec. 25, 2026)
│   └── certbounds_q4_snapshot_20261225.csv  # 5,150-cell expanded CertBounds q=4 snapshot (Dec. 25, 2026)
├── results/
│   ├── conformal_q4_manifest.json           # Machine-readable manifest of all 176 codes & 385 live cells
│   ├── prior_art_audit_2026.json            # Full 3-tier audit output (385 / 379 / 304 cells; 140 / 134 codes)
│   ├── q4_records/                          # 176 individual JSON certificates with Hx, Hz, support & multipliers
│   └── certificates/
│       ├── all_176_q4_grassl_matrices.txt   # Complete Grassl [Hx | Hz] bundle for all 176 codes
│       ├── all_176_q4_direct_codes_audited.csv  # Master CSV index with Tier 1-3 & irreducibility columns
│       ├── q4_16_exact_optimal_d5_records.txt   # Dedicated bundle: 16 exact-optimal d=5 codes
│       ├── q4_flagship_plus2_jump_records.txt   # Dedicated bundle: flagship +2 distance-jump codes
│       └── verify_all_176_q4_records.m      # Executable Magma verification script for all 176 codes
├── scripts/
│   ├── audit_2026_prior_art.py              # Reproducible 3-tier audit across all 8 named quaternary sources
│   ├── export_submission_certificates.py    # Generates Grassl bundles, Magma script & master CSV
│   ├── gen_lean_conformal_records.py        # Generates the concrete Lean 4 code modules from verified JSONs
│   ├── make_figures.py                      # Generates Figures 1 & 2 (PNG + SVG)
│   ├── verify_be64_lagrange_theorem.py      # Standalone GF(64) Vandermonde verifier for length-64 parents
│   ├── verify_non_be64_parents_purity.py    # GF(256) Lagrange, W_{<=2} BF & cyclic/constacyclic BCH checks
│   └── verify_q4_puncture_records.py        # Direct Python commutativity/rank/distance verifier
└── paper/
    ├── main.tex                             # arXiv-ready LaTeX source
    ├── main.pdf                             # Rendered PDF manuscript
    ├── main.html                            # Standalone HTML manuscript
    ├── build_pdf.py                         # Reproducible HTML/PDF build script
    └── figures/                             # Publication figures (PNG + SVG)
```

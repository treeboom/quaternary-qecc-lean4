# Explicit Quaternary Stabilizer Codes via $\mathbb{F}_4$-Multiplier Puncturing and Mathlib-Free Lean 4 Kernel Verification

**Author:** W. P. Huibregtse *(developed with extensive assistance from **Antigravity**, Google DeepMind, powered by Gemini — see Acknowledgments in the paper)*  
**License:** MIT (`LICENSE`)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)

This repository contains the complete, self-contained **Lean 4.37.1** formal verification engine (`QECCProof` — **22 modules**, **14,224 lines**, **1,656 public / 2,049 total theorems**; zero Mathlib, zero SAT/SMT/LP oracles, zero `sorry`, zero `native_decide`, externally replayed via `leanchecker`), explicit **Grassl `[Hx | Hz]` check-matrix bundles**, an executable **Magma** verification script, exact **Numba/Python distance verifiers** directly checking the two remaining EGLOO parent matrices (`6.7 s` and `130 s`), and reproducible **three-tier prior-art audit** scripts with Git-tracked table snapshots for **176 direct pure quaternary ($q = 4$) stabilizer codes** and **385 propagated table bounds**.

---

## Headline Results (Three-Tier Audited, December 25, 2026)

| Comparison Baseline (Closed under Propagation) | Improved $q=4$ Cells | Direct Pure Codes | Exact Optimal ($d=5$) | $+2$ Distance Jumps |
|---|---:|---:|---:|---:|
| **Tier 1:** Live `codetables.de` + Expanded `CertBounds` (84,842 cells) | **385** *(355 uncond. in Lean 4)* | **176** *(163 uncond. in Lean 4)* | **16** *(100% Lean 4 + LP)* | **7** |
| **Tier 2:** Tier 1 + `arXiv:2612.33468v1` (Dec. 20, 2026) | **379** | **176** | **16** | **4** |
| **Tier 3:** Tier 2 + Five Public Dec. 2026 GitHub/Zenodo Collections\* | **304** *(276 uncond. in Lean 4)* | **140** (**134** irred.) | **16** | **2** (`[[48,19,11]]_4`, `[[48,22,10]]_4`) |

*\*Audited Dec. 2026 collections (`scripts/audit_2026_prior_art.py`, reproducible offline against the Git-tracked 5,150-cell snapshots in `data/`): `verifyhash/coding-theory-records`, `verifyhash/boolean-circuits` (v1.4.0, Dec. 13, 2026; Zenodo `10.5281/zenodo.25159331`), `ramuza0113-sketch/qecc-codetables-2026`, `nondoli11/quaternary-code-records`, and `omar7550/stabilizer-codetables-records`. All 140 novel direct pure codes strictly beat every audited source; 134 are propagation-irreducible (the remaining 6 supply direct pure constructions at cells also reachable via impure propagation from our BE64 codes). Note: journal articles, preprints, and Zenodo records outside those eight named sources were not exhaustively audited.*

### Key Highlights
- **16 Exact-Optimal Pure $d=5$ Codes — 100% Internal Lean 4 Optimality (Zero External LP Trust):** `[[n, n-11, 5]]_4` for every $n \in \{47, 48, \dots, 62\}$ — raising `codetables.de`, `CertBounds`, and all eight audited sources from `4–5` to **exact optimal `5`**. Both the pure lower bound $d_{\text{pure}} \ge 5$ (`CodeQ4_Records_D5`) and the impossibility of any pure or degenerate `[[n, n-11, >= 6]]_4` stabilizer code (`MacWilliamsLP` + `ExactOptimalD5Bounds`, via the formalized quaternary MacWilliams identity and exact integer Delsarte LP dual certificates) are proved purely inside the Lean 4 kernel.
- **2 All-Source $+2$ Distance Jumps (Unconditionally Certified in Lean 4):** `[[48, 19, 11]]_4` (`9–15 -> 11–15`) and `[[48, 22, 10]]_4` (`8–13 -> 10–13`), unconditionally proved pure in Lean 4 with zero open hypotheses.
- **All 189 Quaternary Stabilizer Codes & All 385 Table Bounds Formalized in Pure Lean 4 (`22` modules, `14,224` lines, `1,656` public / `2,049` total theorems):**
  - **11 of 13 parents & 163 of 176 direct children (100% UNCONDITIONAL):** All 7 length-64 Bierbrauer–Edel parents + 85 children ($\mathbb{F}_{64}$ Extended Lagrange–Vandermonde), all 3 length-85 Bierbrauer–Edel parents + 49 children ($\mathbb{F}_{256}$ Shifted Lagrange–Vandermonde), and `[[91, 79, 5]]_4` + 29 children ($\mathbb{F}_{16}$ constacyclic shift invariance + 30 sorted projective-ray certificates in $\mathbb{P}^3(\mathbb{F}_{16})$).
  - **2 EGLOO 2025 parents & 13 direct children (unconditional dual distance in Lean 4 + exact direct matrix verification):** Unconditional kernel proofs of commutativity, full rank, and parent dual distances $d_{\min}(S) \ge 15 > 10$ on `[[51, 25, 10]]_4` ($\mathbb{F}_{256}$ Vandermonde with coprime stride $b=5$) and $d_{\min}(S) \ge 40 \gg 8$ on `[[97, 73, 8]]_4` (symbolic commutative ring $R_{12} = \mathbb{F}_{16}[t]/(Q(t))$ + 96 explicit unit inverses + 39-root check), formally reducing parent purity and all 13 children's pure distance solely to `egloo_97_73_8.isDistanceGe 8` and `egloo_51_25_10.isDistanceGe 10`. Both remaining hypotheses are independently and exhaustively verified directly on the Lean 4 bit-sliced matrices via `scripts/verify_egloo_parents_distance.py` (Balanced Circular Split MITM: **6.7 s** for `[[97, 73, 8]]_4`, **130 s** and `< 1 GB` RAM for `[[51, 25, 10]]_4`).
  - **All 385 Tier-1 live cells & all 304 Tier-3 novel table cells (`PropagationQ4` + `PropagatedTableBounds`):** Derived directly from the 176 formalized codes via kernel-proved subcode ($k \ge 2$ general / $k \ge 1$ pure), lengthening ($k \ge 1$), and pure-shortening theorems (**355/385 Tier-1** and **276/304 Tier-3** 100% unconditional; **30/385 Tier-1** and **28/304 Tier-3** reduced solely to the two externally verified EGLOO parent distance bounds).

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

All 22 quaternary modules compile cleanly from scratch (`lake clean && lake build`) in **5 min 55 s** wall clock with zero errors and zero warnings, depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), contain **zero `sorry`** and **zero `native_decide`**, and pass standalone kernel replay via `leanchecker QECCProof` in **3 min 01 s** (`exit 0`).

### 2. Magma Verification of All 176 Direct Pure $q=4$ Codes
```bash
magma results/certificates/verify_all_176_q4_records.m
```
Verifies trace-symplectic commutativity $\operatorname{Tr}_{\mathbb{F}_4/\mathbb{F}_2}(H_X H_Z^T + H_Z H_X^T) = 0$ and exact $\mathbb{F}_2$-rank $2(n-k)$ for every direct code.

### 3. Three-Tier Prior-Art Audit & Independent Python Verifiers
```bash
python scripts/audit_2026_prior_art.py
python scripts/verify_egloo_parents_distance.py
python scripts/verify_non_be64_parents_purity.py
python scripts/export_submission_certificates.py
```

---

## Repository Structure

```text
├── lean/
│   ├── lean-toolchain                       # leanprover/lean4:v4.37.1
│   ├── lakefile.toml                        # QECCProof library + qeccproof executable
│   ├── QECCProof.lean & Main.lean           # Root module (22 imports) & summary CLI
│   └── QECCProof/
│       ├── StabilizerQ4.lean                # F_4 trace-symplectic formalism & Pure Puncturing Theorem (683 lines, 43 thms)
│       ├── GF64Lagrange.lean                # GF(64) field, trace bridge & Lagrange-Vandermonde Theorem (807 lines, 60 thms)
│       ├── FastCheckQ4.lean                 # O(log n) tree-XOR parity & 64-bit GMP bit-sliced checkers (357 lines, 19 thms)
│       ├── FastVandermonde.lean             # Precomputed 10x6 bit-sliced Vandermonde targets, n = 64 (134 lines, 7 thms)
│       ├── MacWilliamsLP.lean               # Quaternary MacWilliams identity & Delsarte LP infeasibility (1,412 lines, 66 thms)
│       ├── GF256Lagrange.lean               # GF(256) field, trace bridge & shifted Vandermonde Theorem (837 lines, 62 thms)
│       ├── FastCheckQ4Wide.lean             # 128-bit GMP bit-sliced checkers & GF(256) bridge (128 lines, 3 thms)
│       ├── FastVandermonde256.lean          # Precomputed 8x8 bit-sliced GF(256) Vandermonde targets, n = 85 (131 lines, 7 thms)
│       ├── PropagationQ4.lean               # Subcode (k>=2), lengthening (k>=1) & pure shortening (1,500 lines, 71 thms)
│       ├── CodeQ4_BE64_Parents.lean         # 7 length-64 Bierbrauer-Edel pure parents, d = 5..11 (206 lines, 21 thms)
│       ├── CodeQ4_Records_D5.lean           # 24 pure d = 5 codes incl. 16 exact-optimal (552 lines, 96 thms)
│       ├── CodeQ4_Records_D6_D7.lean        # 40 pure d = 6..7 codes, all 40/40 novel (904 lines, 160 thms)
│       ├── CodeQ4_Records_D8_D11.lean       # 21 pure d = 8..11 codes incl. [[48,19,11]]_4, [[48,22,10]]_4 (486 lines, 84 thms)
│       ├── ExactOptimalD5Bounds.lean        # ALL 16 [[47..62, 36..51, 5]]_4 exact-optimal via MacWilliams LP (123 lines, 32 thms)
│       ├── CodeQ4_BE85_Parents.lean         # 3 length-85 Bierbrauer-Edel pure parents, d = 7..9 (100 lines, 9 thms)
│       ├── CodeQ4_BE85_D7.lean              # 20 pure d = 7 codes from [[85,65,7]]_4 (472 lines, 80 thms)
│       ├── CodeQ4_BE85_D8_D9.lean           # 29 pure d = 8..9 codes from [[85,61,8]]_4 & [[85,57,9]]_4 (670 lines, 116 thms)
│       ├── CodeQ4_Parent91.lean             # [[91,79,5]]_4 unconditional d_pure >= 5 via P^3(F_16) rays (1,104 lines, 56 thms)
│       ├── CodeQ4_Records_P91.lean          # 29 pure d = 5 codes from [[91,79,5]]_4 (668 lines, 116 thms)
│       ├── CodeQ4_EGLOO_Parents.lean        # [[51,25,10]]_4 (d_min(S)>=15) & [[97,73,8]]_4 (R12, d_min(S)>=40) (1,436 lines, 111 thms)
│       ├── CodeQ4_Records_EGLOO.lean        # 13 EGLOO children (uncond. comm/rank; pure d from parent d) (319 lines, 52 thms)
│       └── PropagatedTableBounds.lean       # ALL 385 Tier-1 & 304 Tier-3 table bounds (1,195 lines, 385 pub / 778 tot thms)
├── data/
│   ├── codetables_q4_snapshot_20261225.csv  # 5,150-cell live codetables.de q=4 snapshot (Dec. 25, 2026)
│   └── certbounds_q4_snapshot_20261225.csv  # 5,150-cell expanded CertBounds q=4 snapshot (Dec. 25, 2026)
├── results/
│   ├── conformal_q4_manifest.json           # Machine-readable manifest of all 176 codes & 385 live cells
│   ├── prior_art_audit_2026.json            # Full 3-tier audit output (385 / 379 / 304 cells; 140 / 134 codes)
│   ├── q4_records/                          # 176 individual JSON certificates with Hx, Hz, support & multipliers
│   └── certificates/
│       ├── all_176_q4_grassl_matrices.txt   # Complete Grassl [Hx | Hz] bundle for all 176 codes
│       ├── all_176_q4_direct_codes_audited.csv  # Master CSV index with Tier 1-3 & Lean 4 verification scope
│       ├── q4_16_exact_optimal_d5_records.txt   # Dedicated bundle: 16 exact-optimal d=5 codes
│       ├── q4_flagship_plus2_jump_records.txt   # Dedicated bundle: flagship +2 distance-jump codes
│       └── verify_all_176_q4_records.m      # Executable Magma verification script for all 176 codes
├── scripts/
│   ├── audit_2026_prior_art.py              # Reproducible 3-tier audit across all 8 named quaternary sources
│   ├── export_submission_certificates.py    # Generates Grassl bundles, Magma script & master CSV
│   ├── gen_lean_conformal_records.py        # Generates BE64 Lean 4 code modules
│   ├── gen_lean_be85_records.py             # Generates BE85 Lean 4 code modules
│   ├── gen_lean_parent91.py                 # Generates Parent91 & 29 children Lean 4 modules
│   ├── gen_lean_egloo.py                    # Generates EGLOO parents (R12/GF256) & 13 children Lean 4 modules
│   ├── gen_lean_propagated_bounds.py        # Generates PropagatedTableBounds.lean (385 Tier-1 / 304 Tier-3 DAG)
│   ├── make_figures.py                      # Generates Figures 1 & 2 (PNG + SVG + PDF)
│   ├── verify_be64_lagrange_theorem.py      # Standalone GF(64) Vandermonde verifier for length-64 parents
│   ├── verify_egloo_parents_distance.py     # Exact Balanced Circular Split MITM verifier for EGLOO 97 & 51 Lean matrices
│   ├── verify_non_be64_parents_purity.py    # Independent Python purity/BCH cross-verifier
│   └── verify_q4_puncture_records.py        # Direct Python commutativity/rank/distance verifier
└── paper/
    ├── main.tex                             # arXiv-ready LaTeX source
    ├── main.pdf                             # Rendered PDF manuscript
    ├── main.html                            # Standalone HTML manuscript
    ├── build_pdf.py                         # Reproducible HTML/PDF build script
    └── figures/                             # Publication figures (PNG + SVG + PDF)
```

import shutil
import subprocess
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
FIG_DIR = PAPER_DIR / "figures"

def clean_svg(s: str) -> str:
    idx = s.find("<svg")
    return s[idx:] if idx >= 0 else s

fig1_svg = clean_svg((FIG_DIR / "fig1_quaternary_puncturing_results.svg").read_text(encoding="utf-8"))
fig2_svg = clean_svg((FIG_DIR / "fig2_lean4_quaternary_verification.svg").read_text(encoding="utf-8"))

html = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Explicit Quaternary Stabilizer Codes via F_4-Multiplier Puncturing and Mathlib-Free Lean 4 Kernel Verification</title>
<style>
  @page {
    size: A4;
    margin: 14.5mm 16mm 15mm 16mm;
    @bottom-center {
      content: counter(page);
      font-family: "Georgia", "Times New Roman", serif;
      font-size: 9pt;
      color: #444;
    }
  }
  body {
    font-family: "Georgia", "Cambria", "Times New Roman", serif;
    font-size: 9.2pt;
    line-height: 1.36;
    color: #1a1a1a;
    max-width: 178mm;
    margin: 0 auto;
    text-align: justify;
    hyphens: auto;
  }
  header {
    text-align: center;
    margin-bottom: 11pt;
    padding-bottom: 8pt;
    border-bottom: 1.5pt solid #1a237e;
  }
  h1 {
    font-size: 14.6pt;
    line-height: 1.24;
    margin: 0 0 6pt 0;
    color: #0d1b2a;
    font-weight: 700;
  }
  .author {
    font-size: 10.2pt;
    font-weight: 600;
    color: #1a237e;
    margin-bottom: 2.5pt;
  }
  .date {
    font-size: 8.6pt;
    color: #546e7a;
  }
  .abstract {
    background: #f7f9fc;
    border-left: 3pt solid #1a237e;
    padding: 8pt 11pt;
    margin: 8pt 0 10pt 0;
    font-size: 8.85pt;
    line-height: 1.38;
  }
  .abstract-title {
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.5pt;
    font-size: 8.1pt;
    color: #1a237e;
    margin-bottom: 3.5pt;
  }
  .keywords {
    font-size: 8.3pt;
    margin-top: 5pt;
    color: #37474f;
  }
  h2 {
    font-size: 11.4pt;
    color: #0d1b2a;
    margin: 12.5pt 0 5pt 0;
    padding-bottom: 2pt;
    border-bottom: 0.6pt solid #cfd8dc;
    break-after: avoid;
    page-break-after: avoid;
  }
  h3 {
    font-size: 9.9pt;
    color: #1a237e;
    margin: 8.5pt 0 3pt 0;
    break-after: avoid;
    page-break-after: avoid;
  }
  p { margin: 0 0 5.5pt 0; }
  ul, ol { margin: 3pt 0 6pt 0; padding-left: 15.5pt; }
  li { margin-bottom: 2.5pt; }
  .eq-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin: 4.5pt 0 5.5pt 0;
    padding: 2pt 6pt;
  }
  .eq-body { flex: 1; text-align: center; font-style: italic; font-size: 9.4pt; }
  .eq-num { font-size: 8.7pt; color: #455a64; min-width: 24pt; text-align: right; }
  .bb { font-family: "Cambria Math", "Segoe UI Symbol", "DejaVu Serif", serif; font-style: normal; font-weight: 600; }
  code {
    font-family: "Consolas", "Courier New", monospace;
    font-size: 8.0pt;
    background: #f1f5f9;
    padding: 0.4pt 2pt;
    border-radius: 2pt;
    overflow-wrap: anywhere;
  }
  a { color: #1565c0; text-decoration: none; }
  .box {
    border: 0.7pt solid #b0bec5;
    border-left: 3pt solid #1565c0;
    background: #fafcff;
    padding: 6pt 9pt;
    margin: 7pt 0;
    break-inside: avoid;
    page-break-inside: avoid;
  }
  .box-thm { border-left-color: #c62828; background: #fffaf9; }
  .box-rem { border-left-color: #2e7d32; background: #f8fcf8; }
  .box-title { font-weight: 700; color: #0d1b2a; margin-bottom: 2.5pt; }
  .proof { margin: 3pt 0 6pt 0; font-size: 9.0pt; }
  .proof-label { font-style: italic; font-weight: 700; }
  .qed { float: right; font-style: normal; }
  table {
    width: 100%;
    border-collapse: collapse;
    margin: 6.5pt 0 8.5pt 0;
    font-size: 7.75pt;
    break-inside: avoid;
    page-break-inside: avoid;
  }
  caption {
    caption-side: top;
    text-align: left;
    font-size: 8.2pt;
    color: #263238;
    margin-bottom: 3pt;
    line-height: 1.32;
  }
  th {
    background: #eceff1;
    color: #0d1b2a;
    font-weight: 700;
    border-top: 1.2pt solid #263238;
    border-bottom: 0.8pt solid #455a64;
    padding: 3.3pt 3.4pt;
    text-align: center;
  }
  td {
    border-bottom: 0.4pt solid #cfd8dc;
    padding: 2.7pt 3.4pt;
    text-align: center;
  }
  td:first-child, th:first-child { text-align: left; white-space: nowrap; }
  table.left-cols td, table.left-cols th { text-align: left; }
  table.t1 td:nth-child(8), table.t1 th:nth-child(8) { text-align: left; }
  table.t3 { font-size: 7.2pt; }
  table.t3 th { padding: 2.6pt 3.0pt; }
  table.t3 td { padding: 1.95pt 3.0pt; }
  table.t3 td:last-child, table.t3 th:last-child { text-align: left; }
  tr.sep td { border-top: 0.9pt solid #607d8b; }
  tr.highlight td { background: #fff8f0; }
  tr.gold td { background: #fffde7; }
  tr.total td { background: #eceff1; font-weight: 700; border-top: 0.9pt solid #263238; border-bottom: 1.1pt solid #263238; }
  figure {
    margin: 7.5pt 0 9.5pt 0;
    text-align: center;
    break-inside: avoid;
    page-break-inside: avoid;
  }
  figure svg { width: 100%; height: auto; display: block; margin: 0 auto; }
  figcaption {
    font-size: 8.2pt;
    color: #37474f;
    text-align: left;
    margin-top: 3pt;
    line-height: 1.33;
  }
  .refs { font-size: 7.65pt; line-height: 1.26; padding-left: 15pt; column-count: 2; column-gap: 16pt; }
  .refs li { margin-bottom: 2.2pt; text-align: left; break-inside: avoid; }
  .accent { color: #bf360c; font-weight: 700; }
  .green { color: #1b5e20; font-weight: 700; }
</style>
</head>
<body>

<header>
  <h1>Explicit Quaternary Stabilizer Codes via <span class="bb">&#120125;</span><sub>4</sub>-Multiplier Puncturing and Mathlib-Free Lean 4 Kernel Verification</h1>
  <div class="author">W. P. Huibregtse</div>
  <div class="date">December 2026</div>
</header>

<div class="abstract">
  <div class="abstract-title">Abstract</div>
  <p>We construct, tabulate, and machine-certify explicit quaternary (<i>q</i> = 4) quantum stabilizer codes via <span class="bb">&#120125;</span><sub>4</sub>-multiplier puncturing <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) = <i>P<sub>s</sub></i>(<i>S</i>) [3, 4, 6]. Quantifying why prime-field binary puncturing <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) left hundreds of open gaps beneath Bierbrauer&ndash;Edel [5] and <code>codetables.de</code> [7] parents, we show that <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) collapses to &lang;<b>1</b>&rang; on 8 of 13 proven-pure <span class="bb">&#120125;</span><sub>4</sub>-linear parents, whereas <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) expands by up to +85 bits (dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> = 110 vs. 25 on [[91, 79, 5]]<sub>4</sub>; 54 vs. 1 on [[85, 65, 7]]<sub>4</sub>). Extracting multipliers across all 13 parents yields <b>176 unique direct pure <i>q</i> = 4 codes</b> (<i>d</i> = 5, &hellip;, 11, zero rank drops) and <b>385 improved table cells</b> vs. live <code>codetables.de</code> and expanded <code>CertBounds</code> (84,842 cells, Dec. 25, 2026). Audited against <code>arXiv:2612.33468v1</code> [12] and five Dec. 2026 GitHub/Zenodo collections [13], <b>140 direct pure codes</b> (<b>134 propagation-irreducible</b>) and <b>304 propagated cells</b> strictly improve all eight audited sources, including all <b>16 exact-optimal <i>d</i> = 5 codes</b> [[<i>n</i>, <i>n</i>&minus;11, 5]]<sub>4</sub> (47 &le; <i>n</i> &le; 62, 4&ndash;5 &rarr; 5) and <b>2 all-source +2 jumps</b>, [[48, 19, 11]]<sub>4</sub> and [[48, 22, 10]]<sub>4</sub>.</p>
  <p style="margin-bottom:0">To provide standalone formal verification without Mathlib, SAT/SMT/LP solvers, or <code>native_decide</code>, we build the Lean 4.37.1 engine <code>QECCProof</code> (22 modules, 14,224 lines, 1,656 public / 2,049 total theorems; clean build 5 min 55 s; <code>leanchecker</code> replay 3 min 01 s, standard axioms only). Combining <span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>256</sub> Extended Lagrange&ndash;Vandermonde theorems, <span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) projective-ray certification, symbolic <i>R</i><sub>12</sub> = <span class="bb">&#120125;</span><sub>16</sub>[<i>t</i>]/(<i>Q</i>(<i>t</i>)) cyclic-root bounds, conformal-symplectic puncturing, a quaternary MacWilliams/Delsarte LP engine, and general propagation rules, <code>QECCProof</code> formalizes <b>all 189 codes</b> (11/13 parents and 163/176 direct codes 100% unconditional), proves <b>all 16 exact-optimal <i>d</i> = 5 bounds</b> purely inside Lean 4 (ruling out any pure or degenerate <i>d</i> &ge; 6 stabilizer code), and certifies <b>all 385 Tier-1 / 304 Tier-3 table bounds</b> (355/385 and 276/304 unconditional). For the remaining 2 EGLOO parents (13 direct codes, 30 Tier-1 cells), Lean 4 unconditionally proves <i>d</i><sup>&perp;</sup> &ge; 40, 15 and reduces purity/propagation solely to <i>d</i>(<i>S</i>) &ge; 8, 10, while a standalone Balanced Circular Split verifier independently confirms both parent distances directly on the Lean 4 matrices in 6.7 s and 130 s.</p>
  <div class="keywords"><b>Keywords:</b> Quantum error-correcting codes, quaternary stabilizer codes, conformal-symplectic puncturing, Lagrange&ndash;Vandermonde purity, formal verification, Lean 4.</div>
</div>

<h2>1. Introduction</h2>
<p>Quaternary quantum error-correcting codes (ququart stabilizer codes, <i>q</i> = 4) protect <i>k</i> logical 4-dimensional qudits using <i>n</i> physical ququarts&mdash;equivalently pairs of physical qubits under grouped error models&mdash;while correcting any Pauli error affecting at most <i>t</i> = &lfloor;(<i>d</i> &minus; 1)/2&rfloor; ququarts [1, 2, 3, 4]. Determining finite-length lower and upper bounds on the maximum achievable distance <i>d</i><sub>max</sub>(<i>n</i>, <i>k</i>)<sub>4</sub> of an additive stabilizer code [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub>&mdash;and certifying explicit check matrices with independently auditable, machine-checked proofs&mdash;forms a central problem of computational quantum coding theory.</p>

<p>Markus Grassl's online catalog <code>codetables.de</code> [7, 8] and Bryan Sanchez's 84,842-cell multi-alphabet <code>CertBounds</code> atlas [9] serve as the standard reference tables. Although algebraic parent families over <span class="bb">&#120125;</span><sub>4</sub> and <span class="bb">&#120125;</span><sub>16</sub> have been known since Bierbrauer and Edel's quantum twisted codes [5] and were recently expanded by Ezerman, Grassl, Ling, &Ouml;zbudak, and &Ouml;zkaya (EGLOO) [6], hundreds of intermediate lengths <i>n</i> &lt; <i>N</i> remained open in live tables. Concurrent December 2026 advances&mdash;notably bivariate-polynomial trace codes by Li, Ling, Qiu, and Sun [12] (Dec. 20, 2026) and public GitHub code collections [13]&mdash;have begun closing portions of this frontier, making rigorous, transparent prior-art accounting essential.</p>

<h3>1.1 Contributions and Three-Tier Prior-Art Audit</h3>
<p>We report every parameter improvement against a fully reproducible <b>three-tier prior-art audit</b> (<code>scripts/audit_2026_prior_art.py</code>, using Git-tracked 5,150-cell snapshots in <code>data/</code>, audited Dec. 25, 2026) covering <i>specifically</i> eight quaternary sources: live <code>codetables.de</code> [7], expanded <code>CertBounds</code> [9], <code>arXiv:2612.33468v1</code> [12], and five public Dec. 2026 GitHub/Zenodo quaternary QECC collections [13]. We emphasize candidly that this audit does not exhaustively cover all journal articles, preprints, or Zenodo records outside those eight named sources, so unindexed external constructions cannot be excluded. Our contribution is the <i>explicitly tabulated, verified matrix catalog and Lean 4 formalization</i>, rather than a new puncturing method:</p>
<ol>
  <li><b>Quantitative Diagnosis of Prime-Field vs. <span class="bb">&#120125;</span><sub>4</sub>-Multiplier Puncturing (Section 2).</b> Computing Ketkar et al.'s [4, Section XII] <span class="bb">&#120125;</span><sub>4</sub>-multiplier puncture space <i>P<sub>s</sub></i>(<i>S</i>) = <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) on 13 proven-pure quaternary parents shows why live <code>codetables.de</code>&mdash;which already applies binary puncturing <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) to quaternary parents such as [[91, 79, 5]]<sub>4</sub>&mdash;missed hundreds of intermediate lengths: <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) collapses to &lang;<b>1</b>&rang; on 8 of 13 parents, whereas <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) expands up to dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> = 110 (+85 bits, Figure 1B).</li>
  <li><b>304 Strictly New Quaternary Bounds Across All Eight Audited Sources (Section 2, Tables 1&ndash;2).</b> Extracting explicit multipliers from <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) produces <b>176 unique direct pure <i>q</i> = 4 codes</b> across <i>d</i> = 5, &hellip;, 11 with <i>zero rank drops</i>, yielding:
    <ul>
      <li><b>Tier 1 (vs. Live <code>codetables.de</code> + Expanded <code>CertBounds</code> 84k + propagation):</b> <b>385 strictly improved <i>q</i> = 4 cells</b>, 16 exact-optimal <i>d</i> = 5 closures, and 7 live-+2 jumps.</li>
      <li><b>Tier 2 (+ <code>arXiv:2612.33468v1</code> [12], Dec. 20, 2026 + propagation):</b> <b>379 strictly improved <i>q</i> = 4 cells</b> (176/176 direct codes intact), 16 exact-optimal closures, and 4 +2 jumps ([[48, 19, 11]]<sub>4</sub>, [[48, 22, 10]]<sub>4</sub>, [[55, 35, 8]]<sub>4</sub>, [[56, 35, 8]]<sub>4</sub>).</li>
      <li><b>Tier 3 (+ Five Public Dec. 2026 GitHub/Zenodo Quaternary Collections [13] + propagation):</b> <span class="accent">304 strictly improved <i>q</i> = 4 cells</span> (<b>140 novel direct pure codes</b>, of which <b>134 are propagation-irreducible</b>; 36 direct codes match concurrent Dec. 2026 releases, chiefly 27/29 children of [[91, 79, 5]]<sub>4</sub> and [[56, 36, 7]]<sub>4</sub> in <code>verifyhash/boolean-circuits</code> v1.4.0). The 6 remaining novel direct codes ([[56, 32, 8]]<sub>4</sub>, [[57, 33, 8]]<sub>4</sub>, [[58, 34, 8]]<sub>4</sub>, [[59, 39, 7]]<sub>4</sub>, [[58, 46, 5]]<sub>4</sub>, [[61, 49, 5]]<sub>4</sub>) supply direct <i>pure</i> constructions at cells also reachable via impure propagation from our BE64 codes. Crucially, <b>all 140 novel direct codes</b> (with <b>127/140</b> and <b>121/134</b> irreducible codes 100% unconditional in Lean 4), <b>all 16 exact-optimal <i>d</i> = 5 codes</b> ([[47, 36, 5]]<sub>4</sub> through [[62, 51, 5]]<sub>4</sub>, proved exact-optimal internally in Lean 4 via MacWilliams/Delsarte LP), and <b>2 all-source +2 jumps</b> ([[48, 19, 11]]<sub>4</sub> and [[48, 22, 10]]<sub>4</sub>) strictly improve every audited source (Figure 1A).</li>
    </ul>
  </li>
  <li><b>Algebraic Purity Proofs and Exact Trust Boundaries (Section 3).</b> We establish an elementary <i>Extended Lagrange&ndash;Vandermonde Pure-Distance Theorem</i> over <span class="bb">&#120125;</span><sub>64</sub> and <span class="bb">&#120125;</span><sub>256</sub> that proves <i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i> unconditionally from scratch for all 10 Bierbrauer&ndash;Edel parents (<i>n</i> = 64, 85), compressing distance-11 verification by 2.4 &times; 10<sup>10</sup>&times; relative to meet-in-the-middle syndrome enumeration (240 bit-sliced checks vs. 5.82 &times; 10<sup>12</sup> syndromes, Figure 2A), supplemented by an unconditional <span class="bb">&#120125;</span><sub>16</sub>-constacyclic projective-ray proof in <span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) for [[91, 79, 5]]<sub>4</sub> (cross-checked by exhaustive <i>W</i><sub>&le;2</sub> enumeration) and kernel-verified dual-distance bounds <i>d</i><sup>&perp;</sup> &ge; 40 (via a symbolic quotient ring <i>R</i><sub>12</sub> = <span class="bb">&#120125;</span><sub>16</sub>[<i>t</i>]/(<i>Q</i>(<i>t</i>))) and <i>d</i><sup>&perp;</sup> &ge; 15 (via <span class="bb">&#120125;</span><sub>256</sub> Vandermonde) for the two EGLOO parents.</li>
  <li><b>Standalone, Mathlib-Free Lean 4 Kernel Certification of All 189 Codes, 16 LP Upper Bounds, and 385 Table Bounds (Section 4, Table 3).</b> Our zero-dependency Lean 4.37.1 quaternary engine (22 modules, 14,224 lines, 1,656 public / 2,049 total theorems; zero Mathlib, zero SAT/SMT/LP solvers, zero <code>sorry</code>, zero <code>native_decide</code>; externally replayed via <code>leanchecker</code> in 3 min 01 s) certifies <b>all 13 parents and all 176 direct children</b> (189 codes: 11/13 parents and 163/176 direct codes 100% unconditional), proves <b>all 16 exact-optimal <i>d</i> = 5 upper bounds</b> internally via the quaternary MacWilliams identity and Delsarte LP dual certificates, and derives <b>all 385 Tier-1 / 304 Tier-3 table bounds</b> via kernel-proved propagation rules (355/385 Tier-1 and 276/304 Tier-3 100% unconditional) using exclusively standard Lean axioms. For the two EGLOO parents, standalone exact verification directly on the Lean 4 matrices (<code>scripts/verify_egloo_parents_distance.py</code>) independently confirms both remaining hypotheses (<i>d</i><sub>pure</sub> &ge; 8 in 6.7 s and <i>d</i><sub>pure</sub> &ge; 10 in 130 s).</li>
</ol>

<figure>
  __FIG1__
  <figcaption><b>Figure 1. Quaternary <span class="bb">&#120125;</span><sub>4</sub>-multiplier puncturing results across 13 proven-pure parents (304 novel <i>q</i> = 4 cells over all eight audited sources; 385 vs. live <code>codetables.de</code> + <code>CertBounds</code>).</b> <b>(A)</b> Parameter map (<i>n</i>, <i>k</i>) separating the 304 strictly novel <i>q</i> = 4 cells (16 golden stars closed to exact optimal <i>d</i> = 5 at <i>n</i> = 47, &hellip;, 62, 2 red diamonds achieving all-source +2 jumps at [[48, 19, 11]]<sub>4</sub> and [[48, 22, 10]]<sub>4</sub>, 122 novel direct codes, and 164 novel propagated cells) from 81 cells shared with concurrent Dec. 2026 GitHub/Zenodo/arXiv sources (open gray circles, still surpassing live registries). <b>(B)</b> Dimension contrast between prime-field <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) (trivial dim = 1 on 8 of 13 parents) and Ketkar et al.'s [4] <span class="bb">&#120125;</span><sub>4</sub>-multiplier space <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) = <i>P<sub>s</sub></i>(<i>S</i>) (up to dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> = 110, +85 bits).</figcaption>
</figure>

<h2>2. Conformal-Symplectic <span class="bb">&#120125;</span><sub>4</sub>-Multiplier Puncturing</h2>

<h3>2.1 Trace-Symplectic Stabilizer Formalism over <span class="bb">&#120125;</span><sub>4</sub></h3>
<p>Let <span class="bb">&#120125;</span><sub>4</sub> = {0, 1, <i>a</i>, <i>a</i><sup>2</sup>} with <i>a</i><sup>2</sup> + <i>a</i> + 1 = 0 and absolute trace Tr<sub><span class="bb">&#120125;</span><sub>4</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(<i>x</i>) = <i>x</i> + <i>x</i><sup>2</sup> &isin; <span class="bb">&#120125;</span><sub>2</sub> (Tr(0) = Tr(1) = 0, Tr(<i>a</i>) = Tr(<i>a</i><sup>2</sup>) = 1). The <i>n</i>-ququart Pauli group modulo phase is modeled by <i>V</i> = <span class="bb">&#120125;</span><sub>4</sub><sup><i>n</i></sup> &times; <span class="bb">&#120125;</span><sub>4</sub><sup><i>n</i></sup> with Pauli weight wt(<i>x</i> | <i>z</i>) = |{<i>j</i> &isin; {0, &hellip;, <i>n</i>&minus;1} : (<i>x<sub>j</sub></i>, <i>z<sub>j</sub></i>) &ne; (0, 0)}| and trace-symplectic alternating bilinear form [3, 4]:</p>
<div class="eq-row">
  <div class="eq-body">&lang;(x | z), (x&prime; | z&prime;)&rang;<sub>Tr</sub> = &sum;<sub>j=0</sub><sup>n&minus;1</sup> Tr<sub><span class="bb">&#120125;</span><sub>4</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(x<sub>j</sub> z&prime;<sub>j</sub> + z<sub>j</sub> x&prime;<sub>j</sub>) &isin; <span class="bb">&#120125;</span><sub>2</sub>.</div>
  <div class="eq-num">(1)</div>
</div>
<p>An additive [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> stabilizer code is an <span class="bb">&#120125;</span><sub>2</sub>-linear subspace <i>S</i> &sube; <i>S</i><sup>&perp;</sup> of dimension <i>r</i><sub>2</sub> = 2(<i>n</i> &minus; <i>k</i>) over <span class="bb">&#120125;</span><sub>2</sub> (equivalently <i>r</i><sub>4</sub> = <i>n</i> &minus; <i>k</i> ququart redundancies, represented by an <i>r</i><sub>2</sub> &times; 2<i>n</i> check matrix <i>H</i> = [<i>H<sub>X</sub></i> | <i>H<sub>Z</sub></i>] over <span class="bb">&#120125;</span><sub>4</sub> of <span class="bb">&#120125;</span><sub>2</sub>-rank <i>r</i><sub>2</sub> whose rows pairwise commute under Eq. (1)). The minimum distance is <i>d</i> = min{wt(<i>v</i>) : <i>v</i> &isin; <i>S</i><sup>&perp;</sup> \ <i>S</i>}, the dual distance is <i>d</i><sup>&perp;</sup> = min{wt(<i>u</i>) : <i>u</i> &isin; <i>S</i> \ {0}}, and the code is <i>pure</i> iff <i>d</i><sub>pure</sub>(<i>S</i>) := min{wt(<i>v</i>) : <i>v</i> &isin; <i>S</i><sup>&perp;</sup> \ {0}} = min(<i>d</i>, <i>d</i><sup>&perp;</sup>) &ge; <i>d</i>.</p>

<h3>2.2 The <span class="bb">&#120125;</span><sub>4</sub>-Multiplier Puncture Code <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) (Rains 1999; Ketkar et al. 2006; EGLOO 2025)</h3>
<p>Rains [3] introduced the classical puncture code to govern coordinate deletion while preserving self-orthogonality, using prime-field multipliers in <span class="bb">&#120125;</span><sub>2</sub><sup><i>N</i></sup> for general characteristic-2 additive codes and <span class="bb">&#120125;</span><sub>4</sub><sup><i>N</i></sup> multipliers for <span class="bb">&#120125;</span><sub>16</sub>-linear Hermitian codes. Ketkar, Klappenecker, Kumar, and Sarvepalli [4, Section XII, Theorem 63] subsequently generalized the <span class="bb">&#120125;</span><sub><i>q</i></sub>-multiplier puncture code to <i>arbitrary</i> additive stabilizer codes <i>S</i> &sube; <span class="bb">&#120125;</span><sub><i>q</i></sub><sup>2<i>N</i></sup> via the Euclidean-dual space <i>P<sub>s</sub></i>(<i>S</i>) = {(<i>x<sub>j</sub></i><i>z</i>&prime;<sub><i>j</i></sub> &minus; <i>z<sub>j</sub></i><i>x</i>&prime;<sub><i>j</i></sub>)<sub><i>j</i>=0</sub><sup><i>N</i>&minus;1</sup> : (<i>x</i>|<i>z</i>), (<i>x</i>&prime;|<i>z</i>&prime;) &isin; <i>S</i>}<sup>&perp;</sup> &sube; <span class="bb">&#120125;</span><sub><i>q</i></sub><sup><i>N</i></sup> and proved distance and purity preservation under (<i>x<sub>j</sub></i>, <i>z<sub>j</sub></i>) &rarr; (<i>x<sub>j</sub></i>, &lambda;<sub><i>j</i></sub><i>z<sub>j</sub></i>) in all characteristics. More recently, Ezerman et al. [6, Section VI-A] studied the puncture codes of Bierbrauer&ndash;Edel quantum twisted codes and noted that puncturing to many intermediate lengths is possible without providing an explicit catalog, while <code>codetables.de</code> [7] already applies binary puncturing <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) to quaternary codes (for instance, shortening [[91, 79, 5]]<sub>4</sub> to lengths 52, 55, 56, 59, 60, 67&mdash;precisely the weights &equiv; 0, 3 (mod 4) &le; 67 attainable in <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>). Our work supplies the complete quantitative evaluation of <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) = <i>P<sub>s</sub></i>(<i>S</i>), the explicit verified check matrices, and formal Lean 4 proofs.</p>

<div class="box">
  <div class="box-title">Definition 2.1 (Trace-Symplectic <span class="bb">&#120125;</span><sub>4</sub>-Multiplier Puncture Code <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) [3, 4]).</div>
  Let <i>S</i> = row<sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>H</i>) &sube; <span class="bb">&#120125;</span><sub>4</sub><sup>2<i>N</i></sup> be an additive quaternary stabilizer code with check matrix <i>H</i> = [<i>H<sub>X</sub></i> | <i>H<sub>Z</sub></i>] &isin; <span class="bb">&#120125;</span><sub>4</sub><sup><i>r</i><sub>2</sub>&times;2<i>N</i></sup>. Define the <span class="bb">&#120125;</span><sub>2</sub>-linear multiplier space <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) &sube; <span class="bb">&#120125;</span><sub>4</sub><sup><i>N</i></sup> by
  <div class="eq-row" style="margin:3.5pt 0 2pt 0">
    <div class="eq-body">P<sub><span class="bb">&#120125;</span><sub>4</sub></sub>(S) = { &lambda; &isin; <span class="bb">&#120125;</span><sub>4</sub><sup>N</sup> : &sum;<sub>j=0</sub><sup>N&minus;1</sup> Tr<sub><span class="bb">&#120125;</span><sub>4</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(&lambda;<sub>j</sub> (H<sub>X,i,j</sub> H<sub>Z,k,j</sub> + H<sub>Z,i,j</sub> H<sub>X,k,j</sub>)) = 0 &nbsp;&forall; 0 &le; i &lt; k &lt; r<sub>2</sub> }.</div>
    <div class="eq-num">(2)</div>
  </div>
  Because <i>S</i> commutes, <b>1</b> &isin; <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>), so dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>)) &ge; 1. Whenever <i>S</i> is <span class="bb">&#120125;</span><sub>4</sub>-linear (which holds for all 13 ququart parents in Table 1), <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) coincides identically with Ketkar et al.'s <span class="bb">&#120125;</span><sub>4</sub>-Euclidean puncture code <i>P<sub>s</sub></i>(<i>S</i>) [4, Section XII].
</div>

<p>Because the Frobenius squaring map <i>x</i> &rarr; <i>x</i><sup>2</sup> is an automorphism of <span class="bb">&#120125;</span><sub>4</sub>, every nonzero multiplier &lambda;<sub><i>j</i></sub> &isin; <span class="bb">&#120125;</span><sub>4</sub><sup>&times;</sup> has a unique square root &mu;<sub><i>j</i></sub> = &lambda;<sub><i>j</i></sub><sup>2</sup> &isin; <span class="bb">&#120125;</span><sub>4</sub><sup>&times;</sup> satisfying &mu;<sub><i>j</i></sub><sup>2</sup> = &lambda;<sub><i>j</i></sub> (&radic;1 = 1, &radic;<i>a</i> = <i>a</i><sup>2</sup>, &radic;<i>a</i><sup>2</sup> = <i>a</i>). For any &lambda; &isin; <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) with support <i>J</i> = supp(&lambda;) &sube; {0, &hellip;, <i>N</i>&minus;1} of size <i>m</i> = |<i>J</i>|, define the length-<i>m</i> conformal-punctured check matrix <i>H</i>&prime; = [<i>H</i>&prime;<sub><i>X</i></sub> | <i>H</i>&prime;<sub><i>Z</i></sub>] &isin; <span class="bb">&#120125;</span><sub>4</sub><sup><i>r</i><sub>2</sub>&times;2<i>m</i></sup> by</p>
<div class="eq-row">
  <div class="eq-body">H&prime;<sub>X,i,j</sub> = &mu;<sub>j</sub> H<sub>X,i,j</sub>, &emsp;&emsp; H&prime;<sub>Z,i,j</sub> = &mu;<sub>j</sub> H<sub>Z,i,j</sub> &emsp;&emsp; (j &isin; J).</div>
  <div class="eq-num">(3)</div>
</div>
<p>This symmetric scaling is locally Clifford-equivalent to Ketkar et al.'s asymmetric scaling (<i>H</i><sub><i>X</i>,<i>i</i>,<i>j</i></sub>, &lambda;<sub><i>j</i></sub><i>H</i><sub><i>Z</i>,<i>i</i>,<i>j</i></sub>) via diag(&mu;<sub><i>j</i></sub>, &mu;<sub><i>j</i></sub><sup>&minus;1</sup>) &isin; SL<sub>2</sub>(<span class="bb">&#120125;</span><sub>4</sub>) at each coordinate <i>j</i> &isin; <i>J</i>, while keeping (<i>X</i>, <i>Z</i>) completely symmetric for Lean 4 formalization.</p>

<div class="box box-thm">
  <div class="box-title">Theorem 2.2 (Conformal-Symplectic Pure Puncturing [3, 4] &mdash; Formalized in Lean 4).</div>
  Let <i>S</i> = row<sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>H</i>) be a <i>pure</i> [[<i>N</i>, <i>N</i> &minus; <i>r</i><sub>4</sub>, &ge; <i>d</i>]]<sub>4</sub> stabilizer code (<i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i>). Let &lambda; &isin; <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) have support <i>J</i> of size <i>m</i> = |<i>J</i>|, and let <i>H</i>&prime; be defined by Eq. (3). Then:
  (1) <b>Commutativity:</b> <i>H</i>&prime; is trace-symplectic self-orthogonal (<i>S</i>&prime; &sube; (<i>S</i>&prime;)<sup>&perp;</sup>);
  (2) <b>Pure Distance Preservation:</b> every nonzero <i>v</i> &isin; (<i>S</i>&prime;)<sup>&perp;</sup> \ {0} satisfies wt(<i>v</i>) &ge; <i>d</i>, i.e., <i>d</i><sub>pure</sub>(<i>S</i>&prime;) &ge; <i>d</i>;
  (3) <b>Parameters:</b> whenever rank<sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>H</i>&prime;) = rank<sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>H</i>) = <i>r</i><sub>2</sub>, <i>H</i>&prime; defines a <i>pure</i> [[<i>m</i>, <i>m</i> &minus; <i>r</i><sub>4</sub>, &ge; <i>d</i>]]<sub>4</sub> stabilizer code.
</div>
<div class="proof"><span class="proof-label">Proof.</span> (1) For every <i>j</i> &isin; <i>J</i>, <i>H</i>&prime;<sub><i>X</i>,<i>i</i>,<i>j</i></sub><i>H</i>&prime;<sub><i>Z</i>,<i>k</i>,<i>j</i></sub> + <i>H</i>&prime;<sub><i>Z</i>,<i>i</i>,<i>j</i></sub><i>H</i>&prime;<sub><i>X</i>,<i>k</i>,<i>j</i></sub> = &mu;<sub><i>j</i></sub><sup>2</sup>(<i>H</i><sub><i>X</i>,<i>i</i>,<i>j</i></sub><i>H</i><sub><i>Z</i>,<i>k</i>,<i>j</i></sub> + <i>H</i><sub><i>Z</i>,<i>i</i>,<i>j</i></sub><i>H</i><sub><i>X</i>,<i>k</i>,<i>j</i></sub>) = &lambda;<sub><i>j</i></sub>(<i>H</i><sub><i>X</i>,<i>i</i>,<i>j</i></sub><i>H</i><sub><i>Z</i>,<i>k</i>,<i>j</i></sub> + <i>H</i><sub><i>Z</i>,<i>i</i>,<i>j</i></sub><i>H</i><sub><i>X</i>,<i>k</i>,<i>j</i></sub>). Summing the trace over <i>j</i> &isin; <i>J</i> equals the sum over all <i>j</i> since &lambda;<sub><i>j</i></sub> = 0 outside <i>J</i>, vanishing by Eq. (2). (2) Given <i>v</i> = (<i>v<sub>X</sub></i> | <i>v<sub>Z</sub></i>) &isin; (<i>S</i>&prime;)<sup>&perp;</sup> \ {0}, define the zero-padded lifted vector <i>w</i> &isin; <span class="bb">&#120125;</span><sub>4</sub><sup>2<i>N</i></sup> by (<i>w</i><sub><i>X</i>,<i>j</i></sub>, <i>w</i><sub><i>Z</i>,<i>j</i></sub>) = (&mu;<sub><i>j</i></sub><i>v</i><sub><i>X</i>,<i>j</i></sub>, &mu;<sub><i>j</i></sub><i>v</i><sub><i>Z</i>,<i>j</i></sub>) for <i>j</i> &isin; <i>J</i> and (0, 0) for <i>j</i> &notin; <i>J</i>. Since &mu;<sub><i>j</i></sub> &ne; 0 on <i>J</i>, <i>w</i> &ne; 0 and wt(<i>w</i>) = wt(<i>v</i>). Moreover, &lang;<i>H<sub>i</sub></i>, <i>w</i>&rang;<sub>Tr</sub> = &lang;<i>H</i>&prime;<sub><i>i</i></sub>, <i>v</i>&rang;<sub>Tr</sub> = 0 for every check row <i>i</i>, so <i>w</i> &isin; <i>S</i><sup>&perp;</sup> \ {0}, whence wt(<i>v</i>) = wt(<i>w</i>) &ge; <i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i>. Statement (3) is immediate. <span class="qed">&#9633;</span></div>
<p>In <code>StabilizerQ4.lean</code>, item (2) is formalized universally as <code>conformal_puncture_pure_distance</code> for arbitrary nonzero &mu;, while items (1) and (3) are certified directly by the Lean 4 kernel on each of the 176 punctured matrices.</p>

<div class="box box-rem">
  <div class="box-title">Remark 2.3 (Role of Parent Purity vs. Impure Puncturing).</div>
  As proved by Ketkar et al. [4, Theorem 63], parent purity <i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i> is <i>not</i> required to preserve minimum distance <i>d</i>(<i>S</i>&prime;) &ge; <i>d</i>(<i>S</i>) when <i>k</i>&prime; &ge; 1 (iterating the lift-and-puncture cycle <i>v</i> &rarr; &mu;<i>v</i> &rarr; &mu;<sup>2</sup><i>v</i> three times yields &mu;<sup>6</sup><i>v</i> = <i>v</i> &isin; <i>S</i>&prime; since &mu;<sub><i>j</i></sub><sup>3</sup> = 1, ruling out low-weight logicals even for impure parents). Parent purity <i>is</i>, however, essential for two reasons in our work: (i) it guarantees that every punctured child <i>S</i>&prime; is itself <i>pure</i> (<i>d</i><sub>pure</sub>(<i>S</i>&prime;) &ge; <i>d</i>), which is strictly required to apply pure shortening [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>&minus;1, <i>k</i>+1, <i>d</i>&minus;1]]<sub>4</sub> during table propagation; and (ii) it enables the direct one-step kernel proof <code>conformal_puncture_pure_distance</code> in Lean 4 without iterative quotient reasoning.
</div>

<h3>2.3 Puncture Dimension Explosion and Three-Tier Audited Code Gains</h3>
<p>Evaluating <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) versus <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) = <i>P<sub>s</sub></i>(<i>S</i>) across live <code>codetables.de</code> quaternary parents explains why hundreds of open gaps persisted beneath Bierbrauer&ndash;Edel [5] and EGLOO [6] codes (Table 1 and Figure 1B). On 8 of our 13 proven-pure parents&mdash;including all length-64 Bierbrauer&ndash;Edel codes with <i>d</i> &ge; 9, all three length-85 Bierbrauer&ndash;Edel codes (<i>d</i> = 7, 8, 9), and EGLOO's [[97, 73, 8]]<sub>4</sub> and [[51, 25, 10]]<sub>4</sub>&mdash;binary prime-field puncturing <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) is literally <i>trivial</i> (dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> = 1, admitting zero puncturings), whereas <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>(<i>S</i>) expands to dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> &isin; {8, 10, 16, 22, 38, 50, 54}. Even where <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub>(<i>S</i>) is nontrivial, it misses critical weight parities (on [[64, 53, 5]]<sub>4</sub>, <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub> yields only even lengths while <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub> closes all 24/24 open holes including all 16 exact-optimal codes <i>n</i> = 47, &hellip;, 62).</p>

<p>We extract multipliers via exact Gray-code exhaustion whenever dim<sub><span class="bb">&#120125;</span><sub>2</sub></sub> &le; 22 and random + targeted hill-climbing search for larger dimensions. Every extracted child across all 13 parents achieved <i>zero rank drops</i> and verified exact trace-symplectic commutativity (checked in Python, Lean 4, and the exported executable Magma script). Propagation uses strict purity-aware closure (pure shortening [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>&minus;1, <i>k</i>+1, <i>d</i>&minus;1]]<sub>4</sub> only on proven-pure codes, lengthening [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>+1, <i>k</i>, <i>d</i>]]<sub>4</sub> guarded by <i>k</i> &ge; 1, subcode [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>, <i>k</i>&minus;1, <i>d</i>]]<sub>4</sub>). Table 1 gives the complete per-parent breakdown and Table 2 highlights our flagship exact-optimal and +2-jump records.</p>

<div class="box">
  <div class="box-title">Remark 2.4 (Diagnostic Sweep Across Other Non-Binary Alphabets <i>q</i> &isin; {3, 5, 7, 8}).</div>
  We also evaluated prime-field and <span class="bb">&#120125;</span><sub><i>q</i></sub>-multiplier puncturing across <i>q</i> &isin; {3, 5, 7, 8}. On qutrits (<i>q</i> = 3), prime-field puncturing of EGLOO's [[83, 65, 6]]<sub>3</sub> (whose dual distance <i>d</i><sup>&perp;</sup> = 61 &gg; 6 we verified exhaustively over all 3<sup>18</sup> &minus; 1 = 387,420,488 stabilizers) yields [[75, 57, 6]]<sub>3</sub>, which beats live <code>codetables.de</code> and <code>CertBounds</code> (5&ndash;8 &rarr; 6&ndash;8) but was matched in <code>nondoli11/qutrit-code-records</code> and strictly dominated in dimension by [[75, 59, 6]]<sub>3</sub> in [12]. On <i>q</i> = 7, 8, exact puncture spectra of candidate parents (e.g., [[50, 38, 7]]<sub>7</sub> with minimum puncture weight 28 &gt; 23, and [[65, 51, 8]]<sub>8</sub> missing odd holes 37, 39 and small holes 15, &hellip;, 19) yielded no improvements. We therefore focus this study and the accompanying Lean 4 codebase strictly on the quaternary (<i>q</i> = 4) results.
</div>

<table class="t1">
  <caption><b>Table 1.</b> Complete summary of all 13 quaternary (<i>q</i> = 4) parent codes yielding <b>176 unique direct pure codes</b> (385 cells vs. live <code>codetables.de</code> + <code>CertBounds</code> 84k) and <b>140 strictly novel direct codes</b> (<b>134 propagation-irreducible</b>; <b>304 cells</b> after strict purity-aware propagation) over all eight audited sources [7, 9, 12, 13]. Zero rank drops occurred across all extracted codes. (&dagger;Raw hits sum to 195; 19 cells are hit by two equal-<i>r</i><sub>4</sub> parents with <i>r</i><sub>4</sub> &isin; {20, 24, 26}, giving 195 &minus; 19 = 176 unique direct codes. &ddagger;On <code>codetables.de</code>, [[91, 79, 5]]<sub>4</sub> carries construction type <code>EzermanGrasslLingOzbudakOzkaya</code> [added Sept. 29, 2024; not explicitly listed in v2 of <code>arXiv:2405.15057</code>]. *For [[97, 73, 8]]<sub>4</sub> and [[51, 25, 10]]<sub>4</sub>, <i>d</i><sup>&perp;</sup> &ge; 40, 15 is proved unconditionally in Lean 4 while <i>d</i>(<i>S</i>) &ge; 8, 10 remains an explicit Lean hypothesis that is independently and exhaustively verified directly on the Lean 4 matrices via <code>scripts/verify_egloo_parents_distance.py</code>.)</caption>
  <thead>
    <tr>
      <th>Parent Code</th><th>Ref.</th><th><i>r</i><sub>4</sub></th><th>dim <i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub></th><th>dim <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub></th><th>Live Hits&dagger;</th><th>Novel ('26)</th><th>Purity Proof (Scope)</th><th>Lean 4?</th>
    </tr>
  </thead>
  <tbody>
    <tr class="gold"><td><b>[[64, 53, 5]]<sub>4</sub></b></td><td>[5]</td><td>11</td><td>18</td><td><b>54</b></td><td>24 / 24</td><td><span class="accent">24 (16 opt.)</span></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange + MacW. LP (Uncond.)</td><td><span class="green">All 24</span></td></tr>
    <tr><td><b>[[91, 79, 5]]<sub>4</sub></b></td><td>[7]&ddagger;</td><td>12</td><td>25</td><td><b>110</b></td><td>29 / 29</td><td>2 (27 shared)</td><td><span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) rays + BF (Uncond.)</td><td><span class="green">All 29</span></td></tr>
    <tr class="highlight"><td><b>[[64, 50, 6]]<sub>4</sub></b></td><td>[5]</td><td>14</td><td>18</td><td><b>54</b></td><td>13 / 13</td><td><b>13</b></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 13</span></td></tr>
    <tr class="highlight"><td><b>[[64, 47, 7]]<sub>4</sub></b></td><td>[5]</td><td>17</td><td>10</td><td><b>40</b></td><td>27 / 27</td><td><b>27</b></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 27</span></td></tr>
    <tr><td><b>[[85, 65, 7]]<sub>4</sub></b></td><td>[5]</td><td>20</td><td>1</td><td><b>54</b></td><td>21 / 21</td><td><b>15</b> (of 20 unq.)</td><td><span class="bb">&#120125;</span><sub>256</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 20</span></td></tr>
    <tr class="highlight"><td><b>[[64, 44, 8]]<sub>4</sub></b></td><td>[5]</td><td>20</td><td>7</td><td><b>22</b></td><td>9 / 26</td><td><b>8</b> (1 shared)</td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 9</span></td></tr>
    <tr><td><b>[[85, 61, 8]]<sub>4</sub></b></td><td>[5]</td><td>24</td><td>1</td><td><b>38</b></td><td>17 / 19</td><td><b>16</b> (1 shared)</td><td><span class="bb">&#120125;</span><sub>256</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 17</span></td></tr>
    <tr><td>[[97, 73, 8]]<sub>4</sub></td><td>[6]</td><td>24</td><td>1</td><td><b>50</b></td><td>28 / 30</td><td><b>11</b> (of 11 unq.)</td><td><i>R</i><sub>12</sub> BCH <i>d</i><sup>&perp;</sup> &ge; 40 (<i>d</i> &ge; 8 from [6])*</td><td><span class="green">All 11*</span></td></tr>
    <tr class="highlight"><td><b>[[64, 41, 9]]<sub>4</sub></b></td><td>[5]</td><td>23</td><td>1</td><td><b>16</b></td><td>6 / 27</td><td><b>6</b></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 6</span></td></tr>
    <tr><td><b>[[85, 57, 9]]<sub>4</sub></b></td><td>[5]</td><td>28</td><td>1</td><td><b>22</b></td><td>12 / 17</td><td><b>10</b> (2 shared)</td><td><span class="bb">&#120125;</span><sub>256</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 12</span></td></tr>
    <tr class="highlight"><td><b>[[64, 38, 10]]<sub>4</sub></b></td><td>[5]</td><td>26</td><td>1</td><td><b>16</b></td><td>5 / 26</td><td><b>5</b></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 5</span></td></tr>
    <tr><td>[[51, 25, 10]]<sub>4</sub></td><td>[6]</td><td>26</td><td>1</td><td><b>10</b></td><td>3 / 15</td><td><b>2</b> (of 2 unq.)</td><td><span class="bb">&#120125;</span><sub>256</sub> BCH <i>b</i>=5: <i>d</i><sup>&perp;</sup> &ge; 15 [6]*</td><td><span class="green">All 2*</span></td></tr>
    <tr class="highlight"><td><b>[[64, 35, 11]]<sub>4</sub></b></td><td>[5]</td><td>29</td><td>1</td><td><b>8</b></td><td>1 / 27</td><td><b>1</b></td><td><span class="bb">&#120125;</span><sub>64</sub> Lagrange&ndash;Vandermonde (Uncond.)</td><td><span class="green">All 1</span></td></tr>
    <tr class="total"><td colspan="5">Unique Direct Codes</td><td><b>176</b></td><td><b>140 (134 irred.)</b></td><td colspan="2"><b>All 176 in Lean 4 (163 uncond. + 13 EGLOO*)</b></td></tr>
    <tr class="total" style="border-top:0.4pt solid #90a4ae"><td colspan="5">Propagated Cells (T1 / T2 / T3)</td><td><b>385</b></td><td><b>379 / 304</b></td><td colspan="2"><b>All 385 in Lean 4 (355 T1 / 276 T3 uncond.); 16 LP opt.</b></td></tr>
  </tbody>
</table>

<table class="left-cols">
  <caption><b>Table 2.</b> Flagship quaternary constructions and three-tier prior-art comparison: Tier 1 = live <code>codetables.de</code> + <code>CertBounds</code> 84k; Tier 2 = Tier 1 + <code>arXiv:2612.33468v1</code> [12]; Tier 3 = Tier 2 + five Dec. 2026 public GitHub/Zenodo quaternary QECC collections [13]. For all 16 exact-optimal <i>d</i> = 5 codes, Lean 4 now certifies <i>both</i> the lower bound <i>d</i><sub>pure</sub> &ge; 5 and the MacWilliams/Delsarte LP upper bound <i>d</i><sub>max</sub> &le; 5 (pure or degenerate) purely inside the kernel with zero external LP trust.</caption>
  <thead>
    <tr>
      <th>Category</th><th>Parameters</th><th>Live T1</th><th>All '26 T3</th><th>New</th><th>Status &amp; Verification</th>
    </tr>
  </thead>
  <tbody>
    <tr class="gold"><td><b>16 Exact Optimal</b></td><td>[[<i>n</i>, <i>n</i>&minus;11, 5]]<sub>4</sub>, <i>n</i> &isin; {47, &hellip;, 62}</td><td>4&ndash;5</td><td>4&ndash;5</td><td><span class="accent">5 (opt.)</span></td><td><b>All 16 novel (T1&ndash;T3)</b>; <span class="green">Lean 4</span> (<i>d</i> &ge; 5 &amp; MacW. LP &le; 5)</td></tr>
    <tr class="highlight"><td><b>All-Source +2</b></td><td><b>[[48, 19, 11]]<sub>4</sub></b></td><td>9&ndash;15</td><td>9&ndash;15</td><td><span class="accent">11</span>&ndash;15</td><td><b>Novel +2 (T1&ndash;T3)</b>; <span class="green">Lean 4</span> (<code>D8_D11</code>)</td></tr>
    <tr class="highlight"><td><b>All-Source +2</b></td><td><b>[[48, 22, 10]]<sub>4</sub></b></td><td>8&ndash;13</td><td>8&ndash;13</td><td><span class="accent">10</span>&ndash;13</td><td><b>Novel +2 (T1&ndash;T3)</b>; <span class="green">Lean 4</span> (<code>D8_D11</code>)</td></tr>
    <tr class="sep highlight"><td><b>Live +2 / T3 +1</b></td><td><b>[[55, 35, 8]]<sub>4</sub></b> (+ prop. [[56, 35, 8]]<sub>4</sub>)</td><td>6&ndash;10</td><td>7&ndash;10</td><td><b>8</b>&ndash;10</td><td><b>Novel +1 over <code>nondoli11</code></b> (7 &rarr; 8); <span class="green">Lean 4</span></td></tr>
    <tr class="highlight"><td><b>Live +2 / T2 +1</b></td><td><b>[[55, 38, 7]]<sub>4</sub></b>, <b>[[56, 39, 7]]<sub>4</sub></b>, <b>[[57, 40, 7]]<sub>4</sub></b></td><td>5&ndash;8</td><td>6&ndash;8</td><td><b>7</b>&ndash;8</td><td><b>Novel +1 over [12]</b> (6 &rarr; 7); <span class="green">Lean 4</span></td></tr>
    <tr><td><b>Odd-<i>r</i> <i>d</i> = 5 (+1)</b></td><td>[[<i>n</i>, <i>n</i>&minus;11, 5]]<sub>4</sub>, <i>n</i> &isin; {35, 37, 39, 41, 43, &hellip;, 46}</td><td>4&ndash;6</td><td>4&ndash;6</td><td><b>5</b>&ndash;6</td><td><b>All 8 novel (T1&ndash;T3)</b>; <span class="green">Lean 4</span> + Direct BF</td></tr>
    <tr class="sep"><td><b>Shared Dec. '26</b></td><td>36 direct <i>q</i> = 4 (incl. [[36, 16, 8]]<sub>4</sub>, [[56, 36, 7]]<sub>4</sub>)</td><td>open</td><td>matched</td><td>matched</td><td>Rediscovery vs. [13] (beats live CT/CB)</td></tr>
  </tbody>
</table>

<h2>3. Algebraic Purity Proofs via Extended Lagrange&ndash;Vandermonde Interpolation</h2>
<p>To apply Theorem 2.2 with zero unverified purity assumptions&mdash;and to enable pure-kernel Lean 4 certification up to <i>d</i> = 11, where meet-in-the-middle weight-&le;5 syndrome enumeration on [[64, 35, 11]]<sub>4</sub> requires 5.82 &times; 10<sup>12</sup> operations (and 1.30 &times; 10<sup>12</sup> on [[48, 19, 11]]<sub>4</sub>)&mdash;we establish explicit algebraic purity proofs for the Bierbrauer&ndash;Edel parent families and state the exact trust boundary for the remaining parents.</p>

<h3>3.1 The <span class="bb">&#120125;</span><sub>64</sub> Extended Lagrange&ndash;Vandermonde Theorem (All Seven Length-64 Parents)</h3>
<p>All seven Bierbrauer&ndash;Edel length-64 codes [[64, 64 &minus; 3<i>t</i> &minus; 2, <i>t</i> + 2]]<sub>4</sub> (<i>t</i> = 3, &hellip;, 9, giving <i>d</i> = 5, &hellip;, 11) form a strictly nested <span class="bb">&#120125;</span><sub>4</sub>-linear chain <i>S</i><sub>5</sub> &sub; <i>S</i><sub>6</sub> &sub; &hellip; &sub; <i>S</i><sub>11</sub> invariant under cyclic shifts on {0, &hellip;, 62} fixing coordinate 63. Represent <span class="bb">&#120125;</span><sub>64</sub> = <span class="bb">&#120125;</span><sub>2</sub>[<i>w</i>]/(<i>w</i><sup>6</sup> + <i>w</i> + 1) with subfield <span class="bb">&#120125;</span><sub>4</sub> = {0, 1, <i>w</i><sup>21</sup>, <i>w</i><sup>42</sup>} and set &beta; = <i>w</i><sup>13</sup> &isin; <span class="bb">&#120125;</span><sub>64</sub> \ <span class="bb">&#120125;</span><sub>4</sub>. Define the 64 distinct evaluation points &alpha;<sub><i>j</i></sub> = &beta;<sup><i>j</i></sup> (0 &le; <i>j</i> &le; 62) and &alpha;<sub>63</sub> = 0 (exhausting <span class="bb">&#120125;</span><sub>64</sub>), together with the injective <span class="bb">&#120125;</span><sub>4</sub>-linear Pauli embedding</p>
<div class="eq-row">
  <div class="eq-body">&phi; : <span class="bb">&#120125;</span><sub>4</sub> &times; <span class="bb">&#120125;</span><sub>4</sub> &rarr; <span class="bb">&#120125;</span><sub>64</sub>, &emsp;&emsp; &phi;(v<sub>X</sub>, v<sub>Z</sub>) = v<sub>Z</sub> + &beta; v<sub>X</sub>.</div>
  <div class="eq-num">(4)</div>
</div>
<p>Because &beta; &notin; <span class="bb">&#120125;</span><sub>4</sub>, &phi;(<i>v<sub>X</sub></i>, <i>v<sub>Z</sub></i>) = 0 iff (<i>v<sub>X</sub></i>, <i>v<sub>Z</sub></i>) = (0, 0). By the tower property of field traces, every <i>u</i>, <i>a</i> &isin; <span class="bb">&#120125;</span><sub>64</sub> and (<i>v<sub>X</sub></i>, <i>v<sub>Z</sub></i>) &isin; <span class="bb">&#120125;</span><sub>4</sub><sup>2</sup> satisfy</p>
<div class="eq-row">
  <div class="eq-body">Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(u &middot; &phi;(v<sub>X</sub>, v<sub>Z</sub>) &middot; a) = Tr<sub><span class="bb">&#120125;</span><sub>4</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>4</sub></sub>(u a) v<sub>Z</sub> + Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>4</sub></sub>(u &beta; a) v<sub>X</sub>).</div>
  <div class="eq-num">(5)</div>
</div>

<div class="box box-thm">
  <div class="box-title">Theorem 3.1 (Extended Lagrange&ndash;Vandermonde Pure-Distance Theorem &mdash; Formalized in Lean 4).</div>
  Let <i>S</i> &sube; <span class="bb">&#120125;</span><sub>4</sub><sup>128</sup> be any length-64 ququart stabilizer code whose <span class="bb">&#120125;</span><sub>2</sub>-rowspace contains the Vandermonde trace rows <i>h</i><sup>(<i>m</i>,<i>e</i>)</sup> = (Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>4</sub></sub>(<i>w<sup>e</sup></i> &alpha;<sub><i>j</i></sub><sup><i>m</i></sup>) | Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>4</sub></sub>(<i>w<sup>e</sup></i> &beta; &alpha;<sub><i>j</i></sub><sup><i>m</i></sup>))<sub><i>j</i>=0</sub><sup>63</sup> for all 0 &le; <i>m</i> &le; <i>d</i> &minus; 2 and 0 &le; <i>e</i> &le; 5. Then <i>S</i> has <i>pure distance</i> <i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i>.
</div>
<div class="proof"><span class="proof-label">Proof.</span> Let <i>v</i> = (<i>v<sub>X</sub></i> | <i>v<sub>Z</sub></i>) &isin; <i>S</i><sup>&perp;</sup> \ {0} and set <i>c<sub>j</sub></i> = &phi;(<i>v</i><sub><i>X</i>,<i>j</i></sub>, <i>v</i><sub><i>Z</i>,<i>j</i></sub>) &isin; <span class="bb">&#120125;</span><sub>64</sub>, so wt(<i>c</i>) = wt(<i>v</i>) &ge; 1 by Eq. (4). Orthogonality &lang;<i>h</i><sup>(<i>m</i>,<i>e</i>)</sup>, <i>v</i>&rang;<sub>Tr</sub> = 0 and Eq. (5) yield Tr<sub><span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(<i>w<sup>e</sup></i> &sum;<sub><i>j</i>=0</sub><sup>63</sup> <i>c<sub>j</sub></i> &alpha;<sub><i>j</i></sub><sup><i>m</i></sup>) = 0 for all 0 &le; <i>e</i> &le; 5; by non-degeneracy of the trace, &sum;<sub><i>j</i>=0</sub><sup>63</sup> <i>c<sub>j</sub></i> &alpha;<sub><i>j</i></sub><sup><i>m</i></sup> = 0 for all 0 &le; <i>m</i> &le; <i>d</i> &minus; 2. Suppose for contradiction |supp(<i>c</i>)| &le; <i>d</i> &minus; 1, pick <i>j</i><sub>0</sub> &isin; supp(<i>c</i>), and form the Lagrange vanishing polynomial <i>P</i>(<i>X</i>) = &prod;<sub><i>j</i> &isin; supp(<i>c</i>) \ {<i>j</i><sub>0</sub>}</sub> (<i>X</i> + &alpha;<sub><i>j</i></sub>) = &sum;<sub><i>m</i>=0</sub><sup><i>d</i>&minus;2</sup> <i>p<sub>m</sub></i> <i>X<sup>m</sup></i> &isin; <span class="bb">&#120125;</span><sub>64</sub>[<i>X</i>] of degree &le; <i>d</i> &minus; 2. By linearity, 0 = &sum;<sub><i>m</i></sub> <i>p<sub>m</sub></i> &sum;<sub><i>j</i></sub> <i>c<sub>j</sub></i> &alpha;<sub><i>j</i></sub><sup><i>m</i></sup> = &sum;<sub><i>j</i> &isin; supp(<i>c</i>)</sub> <i>c<sub>j</sub></i> <i>P</i>(&alpha;<sub><i>j</i></sub>) = <i>c</i><sub><i>j</i><sub>0</sub></sub> &prod;<sub><i>j</i> &ne; <i>j</i><sub>0</sub></sub> (&alpha;<sub><i>j</i><sub>0</sub></sub> + &alpha;<sub><i>j</i></sub>). Because the points &alpha;<sub><i>j</i></sub> are pairwise distinct and <span class="bb">&#120125;</span><sub>64</sub> has no zero divisors, <i>c</i><sub><i>j</i><sub>0</sub></sub> = 0, a contradiction. Hence wt(<i>v</i>) = wt(<i>c</i>) &ge; <i>d</i>. <span class="qed">&#9633;</span></div>

<p>We verify explicitly (and kernel-certify in <code>QECCProof.CodeQ4_BE64_Parents</code>) that all <i>d</i> &minus; 1 consecutive Vandermonde rows lie in the <span class="bb">&#120125;</span><sub>2</sub>-rowspace of every length-64 Bierbrauer&ndash;Edel parent for <i>d</i> = 5, &hellip;, 11.</p>

<h3>3.2 Purity Verification and Trust Boundaries of the Remaining Six Parents</h3>
<p>All six non-BE64 quaternary parents are now formalized directly inside Lean 4 (<code>QECCProof</code>) and independently cross-checked in <code>scripts/verify_non_be64_parents_purity.py</code>, falling cleanly into two verification tiers:</p>
<ul>
  <li><b>Unconditional Pure-Kernel Proofs of <i>d</i><sub>pure</sub>(<i>S</i>) &ge; <i>d</i> (4 additional parents; 11/13 total, 163/176 unique direct codes):</b>
    <ul>
      <li><i>Bierbrauer&ndash;Edel Length-85 Codes ([[85, 65, 7]]<sub>4</sub>, [[85, 61, 8]]<sub>4</sub>, [[85, 57, 9]]<sub>4</sub>; <code>GF256Lagrange</code> + <code>CodeQ4_BE85_Parents</code>):</i> The same Lagrange&ndash;Vandermonde proof holds over <span class="bb">&#120125;</span><sub>256</sub> = <span class="bb">&#120125;</span><sub>2</sub>[<i>w</i>]/(<i>w</i><sup>8</sup> + <i>w</i><sup>4</sup> + <i>w</i><sup>3</sup> + <i>w</i><sup>2</sup> + 1) with <span class="bb">&#120125;</span><sub>4</sub> = {0, 1, <i>w</i><sup>85</sup>, <i>w</i><sup>170</sup>}, primitive 85th root &zeta; = <i>w</i><sup>3</sup>, and &beta;<sub>85</sub> = <i>w</i><sup>68</sup> &isin; <span class="bb">&#120125;</span><sub>16</sub> \ <span class="bb">&#120125;</span><sub>4</sub>. All consecutive powers <i>m</i> &isin; {6, &hellip;, 11} (<i>d</i> = 7; note the <span class="bb">&#120125;</span><sub>16</sub>-cyclotomic coset collapse 6&middot;16 &equiv; 11 mod 85), {5, &hellip;, 11} (<i>d</i> = 8), and {4, &hellip;, 11} (<i>d</i> = 9) lie in the <span class="bb">&#120125;</span><sub>2</sub>-rowspace, proving <i>d</i><sub>pure</sub>(<i>S</i>) &ge; 7, 8, 9 unconditionally inside Lean 4.</li>
      <li><i><span class="bb">&#120125;</span><sub>16</sub>-Constacyclic Projective-Ray Certification of [[91, 79, 5]]<sub>4</sub> (<code>CodeQ4_Parent91</code>):</i> Representing the 24 &times; 182 stabilizer matrix as a 6 &times; 91 check matrix <i>M</i><sub>6</sub> over <span class="bb">&#120125;</span><sub>16</sub> under the exact Hermitian trace bridge &lang;<i>h</i>, <i>v</i>&rang;<sub>Tr</sub> = Tr<sub><span class="bb">&#120125;</span><sub>16</sub>/<span class="bb">&#120125;</span><sub>2</sub></sub>(enc(<i>h</i>)&thinsp;enc(<i>v</i>)<sup>4</sup>), we verify in Lean 4 that <i>M</i><sub>6</sub> is invariant under the constacyclic shift (<i>u</i><sub>0</sub>, &hellip;, <i>u</i><sub>90</sub>) &rarr; (<i>w</i><sup>3</sup><i>u</i><sub>90</sub>, <i>u</i><sub>0</sub>, &hellip;, <i>u</i><sub>89</sub>). Any centralizer vector of weight &le; 4 can therefore be shifted so coordinate 0 is nonzero and the shortest cyclic gap <i>g</i> &isin; {1, &hellip;, 30} places a second nonzero coordinate at <i>g</i>. For each <i>g</i> &isin; {1, &hellip;, 30}, a 4 &times; 6 nullspace projection <i>P<sub>g</sub></i> over <span class="bb">&#120125;</span><sub>16</sub> annihilates columns 0 and <i>g</i> while mapping the remaining 89 columns to 89 strictly ordered, pairwise distinct projective rays in <span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) (certified via a sorted ray table and inverse rank map), ruling out all weights 1, 2, 3, 4 unconditionally inside Lean 4 (independently cross-checked by exhaustive <i>W</i><sub>&le;2</sub> syndrome injectivity: 922,741 syndromes, 0 collisions in 1.72 s).</li>
    </ul>
  </li>
  <li><b>Kernel-Conditional Purity with Exhaustive Direct Matrix Verification (2 EGLOO [6] parents; <code>CodeQ4_EGLOO_Parents</code> + <code>scripts/verify_egloo_parents_distance.py</code>):</b> For [[97, 73, 8]]<sub>4</sub> and [[51, 25, 10]]<sub>4</sub>, all classical cyclic/constacyclic defining-set bounds on <i>S</i><sup>&perp;</sup> fall strictly below true distance ([[97, 73, 8]]<sub>4</sub>: BCH 3, Hartmann&ndash;Tzeng 4, Roos 4, van Lint&ndash;Wilson shift 4 &lt; 8; [[51, 25, 10]]<sub>4</sub>: BCH 4, Hartmann&ndash;Tzeng 5, Roos 5, shift 7 &lt; 10), and even Riemann&ndash;Roch algebraic-geometry bounds over <span class="bb">&#120125;</span><sub>16</sub> cannot reach them (Goppa designed distance &ge; <i>d</i> forces genus <i>g</i> &le; <i>r</i><sub>16</sub> + 1 &minus; <i>d</i>, with special divisors excluded by Clifford's theorem, giving Hasse&ndash;Weil ceilings 57 &lt; 97 and 49 &lt; 51). Moreover, direct projective-ray orbit certification has information-theoretic lower bounds of &ge; 660 orbits for <i>n</i> = 97 (under its order-4,656 semilinear affine automorphism group) and &ge; 7,883 orbits for <i>n</i> = 51 (under its order-408 semilinear monomial automorphism group), putting pure-kernel Lean proofs without <code>native_decide</code> out of reach. We therefore establish two complementary guarantees:
    <ul>
      <li><i>Inside the Lean 4 kernel (<code>CodeQ4_EGLOO_Parents</code>):</i> We prove <i>d</i><sup>&perp;</sup> &gt; <i>d</i> <i>unconditionally</i> and derive formal purity reductions <code>isDistanceGe d &rarr; isPureDistanceGe d</code>. For [[97, 73, 8]]<sub>4</sub> (11 unique novel codes; cyclic [97, 12]<sub>16</sub> with degree-85 generator <i>g</i><sub>97</sub>(<i>x</i>) | <i>x</i><sup>97</sup> &minus; 1), we construct the commutative quotient ring <i>R</i><sub>12</sub> = <span class="bb">&#120125;</span><sub>16</sub>[<i>t</i>]/(<i>Q</i>(<i>t</i>)) symbolically, certify 96 unit inverses (&alpha;<sup><i>k</i></sup> + 1)<sup>&minus;1</sup> &isin; <i>R</i><sub>12</sub> and 39 consecutive cyclic roots <i>g</i><sub>97</sub>(&alpha;<sup>78+<i>m</i></sup>) = 0 (<i>m</i> = 0, &hellip;, 38, stride 3), proving <i>d</i><sup>&perp;</sup> &ge; 40 &gg; 8. For [[51, 25, 10]]<sub>4</sub> (2 unique novel codes; <span class="bb">&#120125;</span><sub>16</sub>-constacyclic [51, 13]<sub>16</sub> with constant <i>w</i><sup>6</sup> and degree-38 generator <i>g</i><sub>51</sub>(<i>x</i>) splitting in <span class="bb">&#120125;</span><sub>256</sub>), factoring <i>M</i><sub>13</sub> = <i>C</i><sub>51</sub>&thinsp;Toeplitz(<i>g</i><sub>51</sub>) with coprime stride <i>b</i> = 5 reduces the 14-root Vandermonde check to 546 <span class="bb">&#120125;</span><sub>256</sub> multiplications, proving <i>d</i><sup>&perp;</sup> &ge; 15 &gt; 10.</li>
      <li><i>Direct exhaustive external verification on the Lean 4 matrices (<code>scripts/verify_egloo_parents_distance.py</code>):</i> By an elementary <i>Balanced Circular Split Lemma</i>&mdash;for any odd <i>n</i> = 2<i>M</i> + 1 and nonempty <i>S</i> &sube; <span class="bb">&#8484;</span><sub><i>n</i></sub> of size 1 &le; |<i>S</i>| &le; 2<i>m</i> + 1, some <i>x</i> &isin; <i>S</i> places at most <i>m</i> points of <i>S</i> in each open half-circle {<i>x</i>+1, &hellip;, <i>x</i>+<i>M</i>} and {<i>x</i>+<i>M</i>+1, &hellip;, <i>x</i>+2<i>M</i>} (proved via <i>D</i>(<i>i</i>) + <i>D</i>(<i>i</i>+<i>k</i>+1) &le; 2<i>M</i> on the odd (2<i>k</i>+1)-cycle of <i>k</i>-step clockwise arcs)&mdash;cyclic (<i>c</i> = 1) and <span class="bb">&#120125;</span><sub>16</sub>-constacyclic (<i>c</i> = <i>w</i><sup>6</sup>) invariance plus <span class="bb">&#120125;</span><sub>16</sub><sup>&times;</sup> scaling reduce exact distance checking to matching weight-&le;<i>m</i> left and right half-syndromes anchored at <i>u</i><sub>0</sub> = 1. Parsing the exact bit-sliced matrices directly from <code>CodeQ4_EGLOO_Parents.lean</code>, explicitly checking <span class="bb">&#120125;</span><sub>16</sub>-linearity and (consta)cyclic invariance, and passing positive calibration controls (detecting 3,011 real weight-5 hits on [[91, 79, 5]]<sub>4</sub> and planted boundary vectors at weight 7 and 9), multi-pass radix-bucketed binary search confirms <i>zero</i> weight-&le;7 centralizer vectors in [[97, 73, 8]]<sub>4</sub> (58,628,521 per side in <b>6.7 s</b>) and <i>zero</i> weight-&le;9 centralizer vectors in [[51, 25, 10]]<sub>4</sub> (648,236,626 per side in <b>130 s</b>, &lt; 1 GB RAM), directly certifying <i>d</i><sub>pure</sub> &ge; 8 and <i>d</i><sub>pure</sub> &ge; 10 on our exact matrices with zero reliance on unchecked literature claims.</li>
    </ul>
  </li>
</ul>

<h2>4. Standalone, Mathlib-Free Lean 4 Kernel Verification (<code>QECCProof</code>)</h2>
<p>To achieve zero-trust mathematical certainty without Mathlib, external SAT/SMT/LP oracles, or compiler reflection (<code>native_decide</code> / <code>Lean.ofReduceBool</code>), we implemented the complete quaternary verification engine <code>QECCProof</code> in Lean 4.37.1 [14] (22 modules, 14,224 lines, 1,656 public / 2,049 total theorems; 5,989 lines and 338 theorems of reusable core theory across 9 modules). Every theorem reduces directly inside the Lean 4 kernel, compiles from <code>lake clean</code> with zero warnings in <b>5 min 55 s</b>, passes standalone kernel replay (<code>lake env leanchecker QECCProof</code>, exit 0 in <b>3 min 01 s</b>), and is audited via <code>#print axioms</code> to depend exclusively on standard Lean axioms <code>[propext, Classical.choice, Quot.sound]</code>.</p>

<h3>4.1 Architecture of the Quaternary Algebraic, LP, and Propagation Engine</h3>
<ul>
  <li><b>Core Stabilizer, <span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>256</sub> Lagrange, and Bit-Sliced Engines (<code>StabilizerQ4</code>, <code>GF64Lagrange</code>, <code>FastCheckQ4</code>, <code>FastVandermonde</code>, <code>GF256Lagrange</code>, <code>FastCheckQ4Wide</code>, <code>FastVandermonde256</code>; 3,077 lines, 201 theorems):</b> Formalizes <span class="bb">&#120125;</span><sub>4</sub> trace-symplectic arithmetic, right-inverse rank certificates, Theorem 2.2 (<code>conformal_puncture_pure_distance</code>), both <span class="bb">&#120125;</span><sub>64</sub> and <span class="bb">&#120125;</span><sub>256</sub> finite fields with <i>O</i>(<i>d</i><sub>ext</sub><sup>3</sup>) basis-bilinearity proofs and Lagrange vanishing-polynomial distance bounds (Theorem 3.1), and 64-/128-bit GMP bit-sliced commutativity, rank, and precomputed Vandermonde checkers (Figure 2A).</li>
  <li><b>Quaternary MacWilliams Identity &amp; Delsarte LP Engine (<code>MacWilliamsLP</code> + <code>ExactOptimalD5Bounds</code>; 1,535 lines, 98 theorems):</b> Formalizes the general minimum distance predicate <code>isDistanceGe</code> (handling both pure and degenerate codes), the exact centralizer cardinality 2<sup><i>r</i></sup>|<i>S</i><sup>&perp;</sup>| = 16<sup><i>n</i></sup>, the 16-ary symplectic Krawtchouk polynomials <i>K<sub>j</sub></i>(<i>i</i>; <i>n</i>, 16) and exact MacWilliams weight-enumerator identity 2<sup><i>r</i></sup><i>B<sub>j</sub></i> = &sum;<sub><i>i</i>=0</sub><sup><i>n</i></sup> <i>A<sub>i</sub></i><i>K<sub>j</sub></i>(<i>i</i>), and the Delsarte LP infeasibility theorem (<code>no_q4_stab_code_of_fast_delsarte_cert</code>). Instantiating exact integer dual certificates rules out <i>any</i> pure or degenerate [[<i>n</i>, <i>n</i>&minus;11, &ge; 6]]<sub>4</sub> additive stabilizer code for every 47 &le; <i>n</i> &le; 62, combining with <code>CodeQ4_Records_D5</code> to certify <b>all 16 exact-optimal <i>d</i> = 5 codes internally in Lean 4</b> (<code>exact_optimal_47_36_5</code> through <code>exact_optimal_62_51_5</code>) with zero external LP trust.</li>
  <li><b>General Propagation Rules &amp; Complete Table-Bound DAG (<code>PropagationQ4</code> + <code>PropagatedTableBounds</code>; 2,695 lines, 456 public / 849 total theorems):</b> Formalizes existence predicates <code>ExistsPureQ4Code</code> and <code>ExistsQ4Code</code> and proves the three standard quaternary QECC propagation rules inside the kernel: <code>q4_subcode_pure</code> (1 &le; <i>k</i> &le; <i>n</i>) / <code>q4_subcode</code> (2 &le; <i>k</i> &le; <i>n</i>, [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>, <i>k</i>&minus;1, <i>d</i>]]<sub>4</sub>, using 2<sup><i>r</i></sup>|<i>S</i><sup>&perp;</sup>| = 16<sup><i>n</i></sup> &gt; 2<sup>2<i>r</i></sup>), <code>q4_lengthening</code> (1 &le; <i>k</i> &le; <i>n</i>, [[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> &rarr; [[<i>n</i>+1, <i>k</i>, <i>d</i>]]<sub>4</sub> via an ancilla stabilized by (0, 1), (0, <i>a</i>)), and <code>q4_pure_shortening</code> ([[<i>n</i>, <i>k</i>, <i>d</i>]]<sub>4</sub> (pure) &rarr; [[<i>n</i>&minus;1, <i>k</i>+1, <i>d</i>&minus;1]]<sub>4</sub> (pure) via 4-step coordinate-0 Gaussian elimination). The guards <i>k</i> &ge; 2 on <code>q4_subcode</code> and <i>k</i> &ge; 1 on <code>q4_lengthening</code> ensure that general propagation never enters the vacuous <i>k</i> = 0 self-dual regime (where <i>S</i><sup>&perp;</sup> \ <i>S</i> = &empty; and pure distance <code>ExistsPureQ4Code</code> is the standard notion); all 385 certified bounds have <i>k</i> &ge; 10. Chaining these three rules over a 393-node derivation DAG in <code>PropagatedTableBounds</code> certifies <b>all 385 Tier-1 live cells and all 304 Tier-3 novel table cells</b> directly from our 176 Lean-verified direct codes (<b>355/385 Tier-1</b> and <b>276/304 Tier-3 100% unconditional</b>; 30/385 Tier-1 / 28/304 Tier-3 reduced solely to <code>egloo_97_73_8.isDistanceGe 8</code> or <code>egloo_51_25_10.isDistanceGe 10</code>).</li>
</ul>

<h3>4.2 Complete Formalization of All 189 Quaternary Stabilizer Codes and 385 Table Bounds</h3>
<p>Across 11 concrete code modules (6,917 lines, 901 theorems), <code>QECCProof</code> formalizes <b>all 13 parent codes and all 176 direct punctured children</b> (189 codes total): all 92 length-64 BE64 codes, all 52 length-85 BE85 codes, and all 30 length-91 codes are <b>100% unconditionally certified pure</b> (163/176 direct codes, 11/13 parents, 127/140 Tier-3 novel direct codes), while both EGLOO parents and their 13 children have unconditional commutativity, full rank, and parent dual-distance bounds (<i>d</i><sup>&perp;</sup> &ge; 40, 15) with pure distance reduced solely to the two externally verified parent distance hypotheses. Every concrete matrix in Lean 4 matches its JSON and Grassl/Magma certificate bit-for-bit. Table 3 and Figure 2B summarize all 22 modules.</p>

<table class="t3">
  <caption><b>Table 3.</b> Complete Lean 4.37.1 kernel audit of all 22 modules in <code>QECCProof</code> (14,224 lines; 1,656 public / 2,049 total theorems; <b>189 formalized quaternary codes</b> = all 13 parents + all 176 direct children, <b>16 internal MacWilliams LP exact-optimal closures</b>, and <b>all 385 Tier-1 / 304 Tier-3 table bounds</b>; zero Mathlib, zero <code>sorry</code>, zero <code>native_decide</code>; clean parallel build <b>5 min 55 s</b> with zero warnings; standalone <code>leanchecker QECCProof</code> replay <b>3 min 01 s</b>, exit 0).</caption>
  <thead>
    <tr>
      <th>Lean Module</th><th>Lines</th><th>Scope</th><th>Theorems</th><th>Module Time</th><th>Kernel-Verified Properties</th>
    </tr>
  </thead>
  <tbody>
    <tr><td><code>StabilizerQ4</code></td><td>683</td><td>core</td><td>43</td><td>0.8 s</td><td><span class="bb">&#120125;</span><sub>4</sub> symplectic formalism, rank cert., Theorem 2.2</td></tr>
    <tr><td><code>GF64Lagrange</code></td><td>807</td><td>core</td><td>60</td><td>3.0 s</td><td><span class="bb">&#120125;</span><sub>64</sub> field, trace bridge (5), Theorem 3.1</td></tr>
    <tr><td><code>FastCheckQ4</code></td><td>357</td><td>core</td><td>19</td><td>0.9 s</td><td>Tree-XOR parity, 64-bit GMP bit-sliced checkers</td></tr>
    <tr><td><code>FastVandermonde</code></td><td>134</td><td>core</td><td>7</td><td>20 s</td><td>Precomputed 10 &times; 6 bit-sliced Vandermonde targets (<i>n</i> = 64)</td></tr>
    <tr><td><code>MacWilliamsLP</code></td><td>1,412</td><td>core</td><td>66</td><td>1.9 s</td><td>Quaternary MacWilliams identity &amp; Delsarte LP infeasibility</td></tr>
    <tr><td><code>GF256Lagrange</code></td><td>837</td><td>core</td><td>62</td><td>11 s</td><td><span class="bb">&#120125;</span><sub>256</sub> field, trace bridge, shifted Vandermonde theorem</td></tr>
    <tr><td><code>FastCheckQ4Wide</code></td><td>128</td><td>core</td><td>3</td><td>0.6 s</td><td>128-bit GMP bit-sliced checkers &amp; <span class="bb">&#120125;</span><sub>256</sub> Vandermonde bridge</td></tr>
    <tr><td><code>FastVandermonde256</code></td><td>131</td><td>core</td><td>7</td><td>39 s</td><td>Precomputed 8 &times; 8 bit-sliced <span class="bb">&#120125;</span><sub>256</sub> Vandermonde targets (<i>n</i> = 85)</td></tr>
    <tr><td><code>PropagationQ4</code></td><td>1,500</td><td>core</td><td>71</td><td>31 s</td><td>Subcode (<i>k</i> &ge; 2), lengthening (<i>k</i> &ge; 1), pure shortening</td></tr>
    <tr class="sep highlight"><td><code>CodeQ4_BE64_Parents</code></td><td>206</td><td>7 par.</td><td>21</td><td>19 s</td><td>Length-64 BE parents: comm., rank, <b>pure <i>d</i> &ge; 5, &hellip;, 11</b> (uncond.)</td></tr>
    <tr class="gold"><td><code>CodeQ4_Records_D5</code></td><td>552</td><td>24 dir.</td><td>96</td><td>107 s</td><td><b>16 exact-opt.</b> + 8 novel <i>d</i> = 5 codes; pure (uncond.)</td></tr>
    <tr class="highlight"><td><code>CodeQ4_Records_D6_D7</code></td><td>904</td><td>40 dir.</td><td>160</td><td>198 s</td><td>13 (<i>d</i> = 6) + 27 (<i>d</i> = 7), all 40/40 novel (T3); pure (uncond.)</td></tr>
    <tr class="highlight"><td><code>CodeQ4_Records_D8_D11</code></td><td>486</td><td>21 dir.</td><td>84</td><td>177 s</td><td>20/21 novel (T3), incl. <b>[[48, 19, 11]]<sub>4</sub>, [[48, 22, 10]]<sub>4</sub></b> (uncond.)</td></tr>
    <tr><td><code>CodeQ4_BE85_Parents</code></td><td>100</td><td>3 par.</td><td>9</td><td>38 s</td><td>Length-85 BE parents: comm., rank, <b>pure <i>d</i> &ge; 7, 8, 9</b> (<span class="bb">&#120125;</span><sub>256</sub>, uncond.)</td></tr>
    <tr><td><code>CodeQ4_BE85_D7</code></td><td>472</td><td>20 dir.</td><td>80</td><td>156 s</td><td>All 20 pure <i>d</i> = 7 children of [[85, 65, 7]]<sub>4</sub> (uncond.)</td></tr>
    <tr><td><code>CodeQ4_BE85_D8_D9</code></td><td>670</td><td>29 dir.</td><td>116</td><td>257 s</td><td>All 29 pure <i>d</i> = 8, 9 children of [[85, 61, 8]]<sub>4</sub>, [[85, 57, 9]]<sub>4</sub> (uncond.)</td></tr>
    <tr><td><code>CodeQ4_Parent91</code></td><td>1,104</td><td>1 par.</td><td>56</td><td>167 s</td><td>[[91, 79, 5]]<sub>4</sub>: <b>pure <i>d</i> &ge; 5</b> via <span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) rays (uncond.)</td></tr>
    <tr><td><code>CodeQ4_Records_P91</code></td><td>668</td><td>29 dir.</td><td>116</td><td>98 s</td><td>All 29 pure <i>d</i> = 5 children of [[91, 79, 5]]<sub>4</sub> (uncond.)</td></tr>
    <tr><td><code>CodeQ4_EGLOO_Parents</code></td><td>1,436</td><td>2 par.</td><td>111</td><td>78 s</td><td>[[51, 25, 10]]<sub>4</sub> (<i>d</i><sup>&perp;</sup> &ge; 15) &amp; [[97, 73, 8]]<sub>4</sub> (<i>R</i><sub>12</sub>, <i>d</i><sup>&perp;</sup> &ge; 40 uncond.); <code>pure_of_dist</code></td></tr>
    <tr><td><code>CodeQ4_Records_EGLOO</code></td><td>319</td><td>13 dir.</td><td>52</td><td>83 s</td><td>All 13 EGLOO children: uncond. comm./rank; pure <i>d</i> from parent <i>d</i></td></tr>
    <tr class="sep gold"><td><code>ExactOptimalD5Bounds</code></td><td>123</td><td>16 opt.</td><td>32</td><td>29 s</td><td><b>All 16 [[47..62, 36..51, 5]]<sub>4</sub> exact-optimal</b> via MacWilliams LP (uncond.)</td></tr>
    <tr class="highlight"><td><code>PropagatedTableBounds</code></td><td>1,195</td><td>385 tbl.</td><td>385 (778)</td><td>1.2 s</td><td><b>All 385 T1 / 304 T3 table bounds</b> (355 T1 / 276 T3 uncond.)</td></tr>
    <tr class="total"><td><b>Total (22 Modules)</b></td><td><b>14,224</b></td><td><b>189+385</b></td><td><b>1,656 (2,049)</b></td><td><b>5m 55s</b></td><td><b>Clean parallel build 5m 55s; <code>leanchecker</code> 3m 01s (exit 0)</b></td></tr>
  </tbody>
</table>

<figure>
  __FIG2__
  <figcaption><b>Figure 2. Pure-kernel Lean 4.37.1 verification performance across all 22 modules in <code>QECCProof</code>.</b> <b>(A)</b> Proof compression of the <span class="bb">&#120125;</span><sub>64</sub> Extended Lagrange&ndash;Vandermonde certificate (24(<i>d</i> &minus; 1) bit-sliced checks) relative to meet-in-the-middle syndrome enumeration over <i>W</i><sub>&le;&lceil;(<i>d</i>&minus;1)/2&rceil;</sub> on length-64 parents, reaching 2.4 &times; 10<sup>10</sup>&times; at <i>d</i> = 11. <b>(B)</b> Public kernel-verified theorem counts across all seven functional groups of <code>QECCProof</code> (1,656 public / 2,049 total theorems across 14,224 lines; all 189 stabilizer codes, 16 internal MacWilliams LP exact-optimal closures, and all 385 Tier-1 / 304 Tier-3 table bounds; zero Mathlib, zero <code>sorry</code>, zero <code>native_decide</code>; clean parallel build 5 min 55 s; standalone <code>leanchecker</code> replay 3 min 01 s, exit 0).</figcaption>
</figure>

<h2>5. Related Work, Practical Scope, and Artifact Availability</h2>

<h3>5.1 Positioning Within 2026 Formal QECC Verification and Non-Binary Discovery</h3>
<p>Building on foundational formalizations of classical error-correcting codes in interactive theorem provers (notably Affeldt, Garrigue, and Saikawa's Coq/MathComp library for linear and LDPC codes [15]), three complementary Lean 4 QECC verification frameworks appeared in 2026: <code>Lean-QEC</code> [10] (Mathlib4 + verified SAT-oracle reductions scaling binary CSS qLDPC codes up to 144 qubits), An &amp; Yang [11] (provable-size certificates across 39 structured families up to <i>n</i> = 2,304), and <code>CertBounds</code> [9] (84,842-cell multi-alphabet LP upper-bound and witness registry). Our quaternary <code>QECCProof</code> engine occupies a distinct zero-trust niche: <i>zero Mathlib, zero SAT/SMT/LP oracle, zero <code>native_decide</code></i>, handling non-CSS, non-<span class="bb">&#120125;</span><sub>16</sub>-linear quaternary stabilizer codes, combining internal MacWilliams/Delsarte LP upper-bound proofs with <span class="bb">&#120125;</span><sub>64</sub>/<span class="bb">&#120125;</span><sub>256</sub> Lagrange&ndash;Vandermonde, <span class="bb">&#8473;</span><sup>3</sup>(<span class="bb">&#120125;</span><sub>16</sub>) projective-ray, symbolic <i>R</i><sub>12</sub> cyclic-root, conformal-puncture, and general propagation theorems to certify all 189 codes, all 16 exact-optimal closures, and all 385 table bounds inside the Lean 4 kernel.</p>

<p>On the discovery side, alongside concurrent December 2026 non-binary advances [12, 13], explicitly computing Ketkar et al.'s <span class="bb">&#120125;</span><sub>4</sub>-multiplier puncture space <i>P<sub>s</sub></i>(<i>S</i>) on Bierbrauer&ndash;Edel and EGLOO twisted parents resolves <b>304 open quaternary cells</b> (140 direct pure codes, 134 propagation-irreducible, including all 16 exact-optimal [[47, &hellip;, 62, 36, &hellip;, 51, 5]]<sub>4</sub> codes and all-source +2 jumps [[48, 19, 11]]<sub>4</sub>, [[48, 22, 10]]<sub>4</sub>) across all eight audited sources (385 cells relative to live <code>codetables.de</code> + <code>CertBounds</code>). Candidly, these high-rate finite-length codes have high stabilizer weights (so they are not low-density parity-check codes for near-term noisy hardware); their contribution is foundational&mdash;closing 16 exact-optimal quaternary parameters with internal formal optimality proofs, advancing finite-length coding bounds, and demonstrating scalable zero-dependency formal verification in Lean 4.</p>

<h3>5.2 Registry Submission and Artifact Availability</h3>
<p style="text-align:left">All code, formal proofs, check matrices, and reproducibility scripts are publicly available under the MIT license at <a href="https://github.com/treeboom/quaternary-qecc-lean4"><code>https://github.com/treeboom/quaternary-qecc-lean4</code></a>. The repository includes complete Grassl <code>[Hx | Hz]</code> stabilizer matrix bundles for all 176 direct pure <i>q</i> = 4 codes (<code>results/certificates/all_176_q4_grassl_matrices.txt</code>), dedicated bundles for the 16 exact-optimal and flagship +2-jump codes, a self-contained executable Magma verification script (<code>results/certificates/verify_all_176_q4_records.m</code>), the machine-readable three-tier audited CSV index (<code>results/certificates/all_176_q4_direct_codes_audited.csv</code>), Git-tracked 5,150-cell <code>codetables.de</code> / <code>CertBounds</code> CSV snapshots (<code>data/</code>), standalone Python verifiers (<code>scripts/audit_2026_prior_art.py</code>, <code>scripts/verify_non_be64_parents_purity.py</code>, and <code>scripts/verify_egloo_parents_distance.py</code>), and the complete 22-module standalone Lean 4.37.1 library <code>QECCProof</code> (<code>cd lean &amp;&amp; lake build &amp;&amp; lake env leanchecker QECCProof</code>). Natural extensions include extending explicit <i>P<sub>s</sub></i>(<i>S</i>) computation to algebraic-geometry and higher-<i>q</i> quasi-twisted parents and developing compact algebraic distance certificates for non-BCH EGLOO parents such as [[97, 73, 8]]<sub>4</sub> and [[51, 25, 10]]<sub>4</sub>.</p>

<h2>Acknowledgments and AI-Assistance Disclosure</h2>
<p>The computational puncture search, Lean 4 formalization (<code>QECCProof</code>), automated three-tier prior-art audit scripts, and manuscript preparation were developed with extensive assistance from <b>Antigravity</b> (Google DeepMind, powered by Gemini). In accordance with arXiv authorship policy, the human author takes full responsibility for all claims and content. The formal proof artifacts are checked directly by the standalone Lean 4.37.1 kernel (<code>leanchecker QECCProof</code>, exit 0, zero <code>sorry</code>, zero <code>native_decide</code>, standard axioms only), certifying that all 22 modules prove their stated Lean theorems on the exact exported check matrices, while <code>scripts/verify_egloo_parents_distance.py</code> independently verifies the two remaining EGLOO parent distance bounds directly on those Lean matrices and all 176 check matrices include self-contained Magma and Python verifiers. Components outside kernel verification&mdash;namely alignment between the Lean definitions and intended mathematical concepts, puncture-space dimension counts (<i>P</i><sub><span class="bb">&#120125;</span><sub>2</sub></sub> vs. <i>P</i><sub><span class="bb">&#120125;</span><sub>4</sub></sub>), the eight-source prior-art audit, and archived live-table snapshots&mdash;are documented and preserved in the repository for direct manual audit.</p>

<h2>References</h2>
<ol class="refs">
  <li>A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, &ldquo;Quantum error correction via codes over GF(4),&rdquo; <i>IEEE Trans. Inf. Theory</i>, 44(4):1369&ndash;1387, 1998.</li>
  <li>D. Gottesman, <i>Stabilizer Codes and Quantum Error Correction</i>, Ph.D. thesis, Caltech, 1997 (arXiv:quant-ph/9705052).</li>
  <li>E. M. Rains, &ldquo;Nonbinary quantum codes,&rdquo; <i>IEEE Trans. Inf. Theory</i>, 45(6):1827&ndash;1832, 1999.</li>
  <li>A. Ketkar, A. Klappenecker, S. Kumar, and P. K. Sarvepalli, &ldquo;Nonbinary stabilizer codes over finite fields,&rdquo; <i>IEEE Trans. Inf. Theory</i>, 52(11):4892&ndash;4914, 2006.</li>
  <li>J. Bierbrauer and Y. Edel, &ldquo;Quantum twisted codes,&rdquo; <i>J. Combin. Des.</i>, 8(3):174&ndash;188, 2000.</li>
  <li>M. F. Ezerman, M. Grassl, S. Ling, F. &Ouml;zbudak, and B. &Ouml;zkaya, &ldquo;Characterization of nearly self-orthogonal quasi-twisted codes and related quantum codes,&rdquo; arXiv:2405.15057 (2024); <i>IEEE Trans. Inf. Theory</i>, 2025.</li>
  <li>M. Grassl, &ldquo;Bounds on the minimum distance of linear codes and quantum codes,&rdquo; <code>http://www.codetables.de</code>, 2007 (accessed Dec. 25, 2026).</li>
  <li>M. Grassl, &ldquo;Searching for linear codes with large minimum distance,&rdquo; in <i>Discovering Mathematics with Magma</i>, Springer, pp. 287&ndash;313, 2007.</li>
  <li>B. Sanchez, &ldquo;CertBounds: Machine-checked distance bounds and evidence for additive quantum stabilizer codes,&rdquo; <code>https://github.com/Brsanch/certbounds</code>, 2026 (accessed Dec. 25, 2026).</li>
  <li>M. Ehatamm, Y. Lee, X. Wu, and R. Tao, &ldquo;End-to-End Formalization of Quantum Error Correction&rdquo; (<code>Lean-QEC</code>), arXiv:2605.16523, May 2026.</li>
  <li>S. An and F. Yang, &ldquo;Quantum error-correcting code parameters, checkable by a certificate of provable size,&rdquo; arXiv:2610.03214, Oct. 2026.</li>
  <li>Y. Li, S. Ling, R. Qiu, and Z. Sun, &ldquo;Improved Quantum Stabilizer Codes From Bivariate Polynomials and Trace Maps,&rdquo; arXiv:2612.33468, Dec. 20, 2026.</li>
  <li>Public Dec. 2026 quaternary QECC collections audited via <code>scripts/audit_2026_prior_art.py</code>: <code>verifyhash/coding-theory-records</code>, <code>verifyhash/boolean-circuits</code> (v1.4.0, Dec. 13, 2026; Zenodo DOI: 10.5281/zenodo.25159331), <code>ramuza0113-sketch/qecc-codetables-2026</code>, <code>nondoli11/quaternary-code-records</code>, and <code>omar7550/stabilizer-codetables-records</code> (accessed Dec. 25, 2026).</li>
  <li>L. de Moura and S. Ullrich, &ldquo;The Lean 4 theorem prover and programming language,&rdquo; in <i>Proc. CADE-28</i>, Springer LNCS 12699, pp. 625&ndash;635, 2021.</li>
  <li>R. Affeldt, J. Garrigue, and T. Saikawa, &ldquo;A library for formalization of linear error-correcting codes,&rdquo; <i>J. Autom. Reason.</i>, 64:1123&ndash;1164, 2020.</li>
</ol>

</body>
</html>
"""

html = (
    html.replace("__FIG1__", fig1_svg)
        .replace("__FIG2__", fig2_svg)
)

html_path = PAPER_DIR / "main.html"
pdf_path = PAPER_DIR / "main.pdf"
html_path.write_text(html, encoding="utf-8")

chrome_candidates = [
    shutil.which("google-chrome"),
    shutil.which("chromium"),
    shutil.which("chromium-browser"),
    r"C:\Program Files\Google\Chrome\Application\chrome.exe",
    r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
    r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
    r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
]
browser = next((p for p in chrome_candidates if p and Path(p).exists()), None)
assert browser is not None, "No Chrome/Edge executable found!"

cmd = [
    browser,
    "--headless=new",
    "--disable-gpu",
    "--no-pdf-header-footer",
    f"--print-to-pdf={pdf_path}",
    html_path.as_uri(),
]
subprocess.run(cmd, check=True)
print(f"Rendered {pdf_path} ({pdf_path.stat().st_size:,} bytes) using {browser}")

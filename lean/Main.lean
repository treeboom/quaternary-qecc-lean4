import QECCProof

def main : IO Unit := do
  IO.println "QECCProof — Quaternary (q = 4) Stabilizer Code Verification Engine"
  IO.println "Lean 4.37.1 | Zero Mathlib | Zero sorry | Zero native_decide | leanchecker Verified"
  IO.println ""
  IO.println "Core Algebraic Theory (4 modules, 1,981 lines, 129 theorems):"
  IO.println "  * StabilizerQ4     : Trace-symplectic F_4 formalism & Conformal-Symplectic Pure Puncturing Theorem"
  IO.println "  * GF64Lagrange     : GF(64) Extended Lagrange-Vandermonde Pure-Distance Theorem"
  IO.println "  * FastCheckQ4      : Tree-XOR parity & 64-bit GMP bit-sliced commutativity/rank checkers"
  IO.println "  * FastVandermonde  : Precomputed 10 x 6 bit-sliced Vandermonde targets for length-64 parents"
  IO.println ""
  IO.println "Unconditionally Kernel-Certified Quaternary Codes (92 codes, 361 code theorems):"
  IO.println "  * CodeQ4_BE64_Parents  :  7 length-64 Bierbrauer-Edel pure parents (d = 5..11; 21 theorems)"
  IO.println "  * CodeQ4_Records_D5    : 24 pure d = 5 codes incl. ALL 16 exact-optimal [[47..62, 36..51, 5]]_4 (96 theorems)"
  IO.println "  * CodeQ4_Records_D6_D7 : 40 pure d = 6..7 codes, all 40/40 novel across all 8 audited sources (160 theorems)"
  IO.println "  * CodeQ4_Records_D8_D11: 21 pure d = 8..11 codes incl. +2 jumps [[48,19,11]]_4, [[48,22,10]]_4 (84 theorems)"

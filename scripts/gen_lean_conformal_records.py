import urllib.request, re, json
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean" / "QECCProof"
Q4_DIR = ROOT / "results" / "q4_records"

MUL4  = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.int32)
TR4   = np.array([0, 0, 1, 1], dtype=np.int32)
TOK4  = {"0": 0, "1": 1, "a": 2, "a^2": 3}

POLY64 = 0b1000011
def mul64(a, b):
    res = 0
    for _ in range(6):
        if b & 1: res ^= a
        a <<= 1
        if a & 64: a ^= POLY64
        b >>= 1
    return res
def pow64(a, e):
    if e == 0: return 1
    r = 1
    for _ in range(e): r = mul64(r, a)
    return r
pows64 = [1]
for _ in range(62): pows64.append(mul64(pows64[-1], 2))
gf4_64 = [0, 1, pows64[21], pows64[42]]
beta64 = pows64[13]
alpha64 = [pows64[(13 * j) % 63] for j in range(63)] + [0]
def tr64_4(x):
    x2 = mul64(x, x); x4 = mul64(x2, x2); x8 = mul64(x4, x4); x16 = mul64(x8, x8)
    return gf4_64.index(x ^ x4 ^ x16)

def fetch_q4(n, k):
    url = f"https://www.codetables.de/QECC/QECC.php?q=16&n={n}&k={k}"
    html = urllib.request.urlopen(url, timeout=25).read().decode("latin1", errors="ignore")
    txt = re.sub(r"<[^>]+>", " ", html); txt = re.sub(r"\s+", " ", txt)
    pos = txt.find("stabilizer matrix:")
    rows = re.findall(r"\[([^\[\]]+)\]", txt[pos + len("stabilizer matrix:"):])
    Hx, Hz = [], []
    for row in rows:
        if "|" not in row: continue
        l, r = row.split("|")
        lt, rt = l.strip().split(), r.strip().split()
        if len(lt) != n or len(rt) != n: continue
        Hx.append([TOK4[t] for t in lt]); Hz.append([TOK4[t] for t in rt])
    return np.array(Hx, dtype=np.int32), np.array(Hz, dtype=np.int32)

def to_raw_bin(Hx, Hz):
    r, n = Hx.shape
    M = np.zeros((r, 4 * n), dtype=np.int32)
    for i in range(r):
        for j in range(n):
            M[i, 4*j + 0] = Hx[i, j] & 1
            M[i, 4*j + 1] = (Hx[i, j] >> 1) & 1
            M[i, 4*j + 2] = Hz[i, j] & 1
            M[i, 4*j + 3] = (Hz[i, j] >> 1) & 1
    return M

def find_rank_cert_bitsliced(Hx, Hz):
    M = to_raw_bin(Hx, Hz)
    r, nc = M.shape
    A = M.copy() & 1
    piv_cols = []; row = 0
    for col in range(nc):
        piv = next((i for i in range(row, r) if A[i, col]), -1)
        if piv == -1: continue
        A[[row, piv]] = A[[piv, row]]
        for i in range(r):
            if i != row and A[i, col]: A[i] ^= A[row]
        piv_cols.append(col); row += 1
        if row == r: break
    assert len(piv_cols) == r
    P = M[:, piv_cols].copy() & 1
    Aug = np.hstack([P, np.eye(r, dtype=np.int32)])
    for col in range(r):
        piv = next(i for i in range(col, r) if Aug[i, col])
        Aug[[col, piv]] = Aug[[piv, col]]
        for i in range(r):
            if i != col and Aug[i, col]: Aug[i] ^= Aug[col]
    inv = Aug[:, r:] & 1
    assert np.array_equal((P @ inv) % 2, np.eye(r, dtype=np.int32))
    # Pack hRowMask[i] = bitmask of row i of P, invColMask[m] = bitmask of col m of inv!
    h_row_masks = [sum(int(P[i, k]) << k for k in range(r)) for i in range(r)]
    inv_col_masks = [sum(int(inv[k, m]) << k for k in range(r)) for m in range(r)]
    return piv_cols, h_row_masks, inv_col_masks, inv

def bit_slice_q4(Hx, Hz):
    r, n = Hx.shape
    x0 = [sum((int(Hx[i, j]) & 1) << j for j in range(n)) for i in range(r)]
    x1 = [sum(((int(Hx[i, j]) >> 1) & 1) << j for j in range(n)) for i in range(r)]
    z0 = [sum((int(Hz[i, j]) & 1) << j for j in range(n)) for i in range(r)]
    z1 = [sum(((int(Hz[i, j]) >> 1) & 1) << j for j in range(n)) for i in range(r)]
    return x0, x1, z0, z1

def find_vandermonde_coeffs(Hx, Hz, d, piv_cols, inv):
    r = Hx.shape[0]
    coeffs = []
    for m in range(d - 1):
        row_m = []
        for e in range(6):
            u = 1 << e
            vx = np.array([tr64_4(mul64(u, pow64(alpha64[j], m))) for j in range(64)], dtype=np.int32)
            vz = np.array([tr64_4(mul64(mul64(u, beta64), pow64(alpha64[j], m))) for j in range(64)], dtype=np.int32)
            tgt = to_raw_bin(vx[None, :], vz[None, :])[0]
            c = (tgt[piv_cols] @ inv) % 2
            mask = sum(1 << i for i in range(r) if c[i])
            row_m.append(mask)
        coeffs.append(row_m)
    return coeffs

def emit_match(var, vals):
    return f"match {var} with " + " ".join([f"| {i} => {v}" for i, v in enumerate(vals[:-1])] + [f"| _ => {vals[-1]}"])

def pack_f4_row(arr):
    return sum((int(x) & 3) << (2 * j) for j, x in enumerate(arr))

parents_info = [
    (53,  5, "be64_d5"),
    (50,  6, "be64_d6"),
    (47,  7, "be64_d7"),
    (44,  8, "be64_d8"),
    (41,  9, "be64_d9"),
    (38, 10, "be64_d10"),
    (35, 11, "be64_d11"),
]

parent_lines = [
    "/-",
    "  QECCProof/CodeQ4_BE64_Parents.lean",
    "  Pure-kernel Lean 4 formalization and algebraic pure-distance certification of",
    "  all seven Bierbrauer-Edel extended Quantum Twisted Codes of length 64 over GF(4):",
    "    [[64, 53, 5]]_4, [[64, 50, 6]]_4, [[64, 47, 7]]_4, [[64, 44, 8]]_4,",
    "    [[64, 41, 9]]_4, [[64, 38, 10]]_4, [[64, 35, 11]]_4.",
    "",
    "  Each parent code is proved commuting, full F_2-rank r = 2(64 - k), and",
    "  PURE DISTANCE >= d directly in the Lean 4 kernel via the GF(64) Extended",
    "  Lagrange-Vandermonde Theorem + 64-bit GMP bit-sliced checkers.",
    "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
    "-/",
    "import QECCProof.FastVandermonde",
    "",
    "namespace QECCProof.BE64",
    "",
    "open QECCProof.Q4",
    "open QECCProof.Q4.Fast",
    "open QECCProof.GF64",
    "",
    "set_option maxRecDepth 20000",
    "set_option maxHeartbeats 4000000",
    "",
    "@[inline] def unpackF4 (row : Nat) (j : Nat) : F4 :=",
    "  ⟨(row >>> (2 * j)) % 4, Nat.mod_lt _ (by decide)⟩",
    "",
    "@[inline] def unpackPivCol {n : Nat} (packed : Nat) (k : Nat) (hn : 0 < n) : Fin n × Fin 4 :=",
    "  let v := (packed >>> (9 * k)) % 512",
    "  (⟨(v >>> 2) % n, Nat.mod_lt _ hn⟩, ⟨v % 4, Nat.mod_lt _ (by decide)⟩)",
    "",
]

for k, d, name in parents_info:
    Hx, Hz = fetch_q4(64, k)
    r = Hx.shape[0]
    x0, x1, z0, z1 = bit_slice_q4(Hx, Hz)
    piv_cols, h_row_masks, inv_col_masks, inv = find_rank_cert_bitsliced(Hx, Hz)
    coeffs = find_vandermonde_coeffs(Hx, Hz, d, piv_cols, inv)
    piv_packed = sum(col << (9 * idx) for idx, col in enumerate(piv_cols))

    parent_lines.append(f"/-! ### Parent {name}: [[64, {k}, {d}]]_4 (r = {r}) -/")
    parent_lines.append(f"def {name}_x0 (i : Fin {r}) : Nat := " + emit_match("i.val", x0))
    parent_lines.append(f"def {name}_x1 (i : Fin {r}) : Nat := " + emit_match("i.val", x1))
    parent_lines.append(f"def {name}_z0 (i : Fin {r}) : Nat := " + emit_match("i.val", z0))
    parent_lines.append(f"def {name}_z1 (i : Fin {r}) : Nat := " + emit_match("i.val", z1))
    parent_lines.append(f"def {name} : Q4StabCode 64 {r} := mkBitSlicedCode 64 {r} {name}_x0 {name}_x1 {name}_z0 {name}_z1")
    parent_lines.append(f"def {name}_pivCols (k : Fin {r}) : Fin 64 × Fin 4 := unpackPivCol {piv_packed} k.val (by decide)")
    parent_lines.append(f"def {name}_hRowMask (i : Fin {r}) : Nat := " + emit_match("i.val", h_row_masks))
    parent_lines.append(f"def {name}_invColMask (m : Fin {r}) : Nat := " + emit_match("m.val", inv_col_masks))
    parent_lines.append(f"def {name}_coeffs (m : Fin {d - 1}) (e : Fin 6) : UInt64 :=")
    parent_lines.append("  match m.val with")
    for m_idx, row_m in enumerate(coeffs):
        inner = " ".join([f"| {ei} => {mv}" for ei, mv in enumerate(row_m[:-1])] + [f"| _ => {row_m[-1]}"])
        pat = str(m_idx) if m_idx < d - 2 else "_"
        parent_lines.append(f"  | {pat} => match e.val with {inner}")
    parent_lines.append(f"theorem {name}_commuting : {name}.commuting :=")
    parent_lines.append(f"  commuting_of_fastCommCheck (by decide) {name}_x0 {name}_x1 {name}_z0 {name}_z1 (by decide)")
    parent_lines.append(f"theorem {name}_fullRank : {name}.fullRank :=")
    parent_lines.append(f"  fullRank_of_fastRankCheck (by decide) {name} {name}_pivCols {name}_hRowMask {name}_invColMask (by decide)")
    parent_lines.append(f"theorem {name}_pure_d : {name}.isPureDistanceGe {d} :=")
    parent_lines.append(f"  pure_distance_of_instantVandermondeCheck (by decide) {name}_x0 {name}_x1 {name}_z0 {name}_z1 {name}_coeffs (by decide)")
    parent_lines.append("")

parent_lines.append("end QECCProof.BE64")
(LEAN_DIR / "CodeQ4_BE64_Parents.lean").write_text("\n".join(parent_lines) + "\n", encoding="utf-8")
print(f"Wrote bit-sliced CodeQ4_BE64_Parents.lean ({len(parent_lines)} lines)")

# Now generate bit-sliced CodeQ4_Records_D5.lean (all 24 d=5 records!)
# and CodeQ4_Records_D6_11.lean (split into D6_D7 and D8_D11 for parallel compilation!)
manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
be64_parent_names = {f"[[64, {k}, {d}]]_4": (k, d, name) for k, d, name in parents_info}

recs_d5, recs_d6_7, recs_d8_11 = [], [], []
for entry in manifest["q4_direct_codes"]:
    p = entry["parent"]
    if p not in be64_parent_names: continue
    m, kc, d = entry["n"], entry["k"], entry["new_d"]
    rec = json.loads((Q4_DIR / f"qecc_q4_n{m}_k{kc}_d{d}_pure.json").read_text(encoding="utf-8"))
    if d == 5: recs_d5.append((entry, rec))
    elif d in (6, 7): recs_d6_7.append((entry, rec))
    else: recs_d8_11.append((entry, rec))

def emit_fast_records_file(filename, ns_suffix, title, recs):
    lines = [
        "/-",
        f"  QECCProof/{filename}",
        f"  {title}",
        "  Every code is pure-kernel certified in Lean 4 with commuting, full F_2-rank,",
        "  and pure distance >= d via the Conformal-Symplectic GF(4)-Multiplier Puncture",
        "  Master Theorem + 64-bit GMP bit-sliced checkers.",
        "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
        "-/",
        "import QECCProof.CodeQ4_BE64_Parents",
        "",
        f"namespace QECCProof.BE64.{ns_suffix}",
        "",
        "open QECCProof.Q4",
        "open QECCProof.Q4.Fast",
        "open QECCProof.GF64",
        "open QECCProof.BE64",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 8000000",
        "",
        "@[inline] def unpackSupp (packed : Nat) (j : Nat) : Fin 64 :=",
        "  ⟨(packed >>> (6 * j)) % 64, Nat.mod_lt _ (by decide)⟩",
        "",
    ]
    for entry, rec in recs:
        m, kc, d = rec["n"], rec["k"], rec["d"]
        _, _, pname = be64_parent_names[entry["parent"]]
        r = 2 * (m - kc)
        supp = rec["support"]; mu = rec["mu_on_support"]
        Hxc = np.array(rec["Hx"], dtype=np.int32); Hzc = np.array(rec["Hz"], dtype=np.int32)
        cx0, cx1, cz0, cz1 = bit_slice_q4(Hxc, Hzc)
        piv_cols, h_row_masks, inv_col_masks, _ = find_rank_cert_bitsliced(Hxc, Hzc)
        piv_packed = sum(col << (9 * idx) for idx, col in enumerate(piv_cols))
        supp_packed = sum(s << (6 * idx) for idx, s in enumerate(supp))
        mu_packed = pack_f4_row(mu)

        cname = f"code_{m}_{kc}_{d}"
        opt_tag = " [EXACT OPTIMAL]" if entry["new_d"] == entry["ub"] else f" [old {entry['old_lb']}-{entry['ub']} -> {d}-{entry['ub']}]"
        lines.append(f"/-! ### [[{m}, {kc}, {d}]]_4{opt_tag} (from {entry['parent']}) -/")
        lines.append(f"def {cname}_supp (j : Fin {m}) : Fin 64 := unpackSupp {supp_packed} j.val")
        lines.append(f"def {cname}_mu (j : Fin {m}) : F4 := unpackF4 {mu_packed} j.val")
        lines.append(f"def {cname}_x0 (i : Fin {r}) : Nat := " + emit_match("i.val", cx0))
        lines.append(f"def {cname}_x1 (i : Fin {r}) : Nat := " + emit_match("i.val", cx1))
        lines.append(f"def {cname}_z0 (i : Fin {r}) : Nat := " + emit_match("i.val", cz0))
        lines.append(f"def {cname}_z1 (i : Fin {r}) : Nat := " + emit_match("i.val", cz1))
        lines.append(f"def {cname} : Q4StabCode {m} {r} := mkBitSlicedCode {m} {r} {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1")
        lines.append(f"def {cname}_pivCols (k : Fin {r}) : Fin {m} × Fin 4 := unpackPivCol {piv_packed} k.val (by decide)")
        lines.append(f"def {cname}_hRowMask (i : Fin {r}) : Nat := " + emit_match("i.val", h_row_masks))
        lines.append(f"def {cname}_invColMask (m : Fin {r}) : Nat := " + emit_match("m.val", inv_col_masks))
        lines.append(f"theorem {cname}_eq_puncture : {cname} = {pname}.conformalPuncture {cname}_supp {cname}_mu :=")
        lines.append(f"  eq_conformalPuncture_of_check {pname} {cname}_supp {cname}_mu {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_commuting : {cname}.commuting :=")
        lines.append(f"  commuting_of_fastCommCheck (by decide) {cname}_x0 {cname}_x1 {cname}_z0 {cname}_z1 (by decide)")
        lines.append(f"theorem {cname}_fullRank : {cname}.fullRank :=")
        lines.append(f"  fullRank_of_fastRankCheck (by decide) {cname} {cname}_pivCols {cname}_hRowMask {cname}_invColMask (by decide)")
        lines.append(f"theorem {cname}_pure_d : {cname}.isPureDistanceGe {d} := by")
        lines.append(f"  rw [{cname}_eq_puncture]")
        lines.append(f"  exact {pname}.conformal_puncture_pure_distance {cname}_supp {cname}_mu")
        lines.append(f"    (inj_of_check {cname}_supp (by decide)) (muNz_of_check {cname}_mu (by decide)) {pname}_pure_d")
        lines.append("")
    lines.append(f"end QECCProof.BE64.{ns_suffix}")
    (LEAN_DIR / filename).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote bit-sliced {filename} ({len(lines)} lines, {len(recs)} codes)")

emit_fast_records_file("CodeQ4_Records_D5.lean", "D5", "All 24 pure d=5 quaternary codes (incl. 16 exact optimal)", recs_d5)
emit_fast_records_file("CodeQ4_Records_D6_D7.lean", "D6_D7", "All 40 pure d=6 and d=7 quaternary codes from BE64 parents", recs_d6_7)
emit_fast_records_file("CodeQ4_Records_D8_D11.lean", "D8_D11", "All 21 pure d=8, 9, 10, 11 quaternary codes from BE64 parents (incl. [[48,19,11]]_4)", recs_d8_11)

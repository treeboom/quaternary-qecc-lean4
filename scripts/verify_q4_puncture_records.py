import urllib.request, re, json, time
import numpy as np
from numba import njit
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent.parent / "results" / "q4_records"
OUT_DIR.mkdir(parents=True, exist_ok=True)

MUL4 = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.int32)
TR4  = np.array([0, 0, 1, 1], dtype=np.int32)
# Square root in GF(4): 0->0, 1->1 (1^2=1), 2(a)->3(a^2)^2=a, 3(a^2)->2(a)^2=a^2!
SQRT4 = np.array([0, 1, 3, 2], dtype=np.int32)

# Verify SQRT4
for x in range(4):
    assert MUL4[SQRT4[x], SQRT4[x]] == x

# Convert GF(4) element (0,1,2,3) to 2-bit trace-dual coordinates so standard F_2 symplectic inner product equals Tr_{GF(4)/GF(2)}(x*z' + z*x')!
# Let basis of GF(4) over F_2 be {1, a} where a^2 = a + 1.
# Tr(1*1)=0, Tr(1*a)=1, Tr(a*1)=1, Tr(a*a)=Tr(a+1)=1.
# Wait: for dual basis {b0, b1} satisfying Tr(e_i * b_j) = delta_{ij}:
#   e0 = 1, e1 = a -> b0 = a^2 (Tr(1*a^2)=1, Tr(a*a^2)=Tr(1)=0), b1 = 1? Wait: Tr(1*1)=0, Tr(a*1)=1 -> YES!!
# CHECK:
#   Write x = x0*1 + x1*a  (x0 = x & 1, x1 = (x >> 1) & 1)
#   Write z = z0*a^2 + z1*1 -> since a^2 = 1 + a:
#     if z = 0 -> (0,0); z = 1 -> (0,1); z = a = 1+a^2 -> (1,1); z = a^2 -> (1,0)!
#   Check Tr(x * z) = x0*z0 + x1*z1 mod 2 for ALL 16 pairs (x, z)!!
Z_TO_DUAL = np.array([[0,0],[0,1],[1,1],[1,0]], dtype=np.int32)
for x in range(4):
    x0, x1 = x & 1, (x >> 1) & 1
    for z in range(4):
        z0, z1 = Z_TO_DUAL[z]
        assert ((x0 * z0 + x1 * z1) % 2) == TR4[MUL4[x, z]], f"Dual basis mismatch at ({x},{z})"
print("Verified exact GF(4) trace-dual basis -> standard F_2 symplectic form on 2m qubits!")

@njit
def verify_q4_d5_exact(cols_bin, n):
    # cols_bin[q, p] for q in 0..n-1, p in 0..14 (the 15 nonzero single-ququart Pauli syndromes, 24-bit ints!)
    # Check 100% exact injectivity on all 1 + 15*n + 225*n*(n-1)/2 weight <= 2 ququart Paulis!
    # 2^24 = 16,777,216 uint8 array -> 16 MB!! Exact in 0.05s!!
    seen = np.zeros(1 << 24, dtype=np.uint8)
    seen[0] = 1
    for i in range(n):
        for p in range(15):
            s = cols_bin[i, p]
            if seen[s] != 0:
                return False, 1, i, -1
            seen[s] = 1
    for i in range(n):
        for j in range(i + 1, n):
            for p in range(15):
                si = cols_bin[i, p]
                for q in range(15):
                    s = si ^ cols_bin[j, q]
                    if seen[s] != 0:
                        return False, 2, i, j
                    seen[s] = 1
    return True, 0, -1, -1

def gf4_to_binary_symplectic(Hx4, Hz4):
    # Hx4, Hz4: (24, m) over {0,1,2,3}
    # For each ququart j, we create 2 binary qubits (2j, 2j+1):
    #   X-bits = (x0, x1) in primal basis {1, a}
    #   Z-bits = (z0, z1) in dual basis {a^2, 1}
    # Then standard binary symplectic inner product < (X,Z), (X',Z') > = X.Z' + Z.X' mod 2
    # EQUALS sum_j Tr(Hx4[j]*Hz4'[j] + Hz4[j]*Hx4'[j]) mod 2!!
    r, m = Hx4.shape
    Bx = np.zeros((r, 2 * m), dtype=np.int32)
    Bz = np.zeros((r, 2 * m), dtype=np.int32)
    for a in range(r):
        for j in range(m):
            x = int(Hx4[a, j]); z = int(Hz4[a, j])
            Bx[a, 2*j]     = x & 1
            Bx[a, 2*j + 1] = (x >> 1) & 1
            Bz[a, 2*j]     = Z_TO_DUAL[z, 0]
            Bz[a, 2*j + 1] = Z_TO_DUAL[z, 1]
    return Bx, Bz

def check_code_complete(Hx4, Hz4):
    r, m = Hx4.shape
    Bx, Bz = gf4_to_binary_symplectic(Hx4, Hz4)
    # 1) Exact F_2 symplectic commutativity
    comm = (Bx @ Bz.T + Bz @ Bx.T) % 2
    assert np.all(comm == 0), "NOT COMMUTING!"
    # 2) Exact F_2 rank
    S = np.hstack([Bx, Bz]).copy() % 2
    rk = 0
    for col in range(4 * m):
        piv = -1
        for i in range(rk, r):
            if S[i, col]: piv = i; break
        if piv == -1: continue
        S[[rk, piv]] = S[[piv, rk]]
        for i in range(r):
            if i != rk and S[i, col]: S[i] ^= S[rk]
        rk += 1
    if rk != r:
        return False, rk, "rank_drop"
    # 3) Build 15 single-ququart Pauli syndromes (24-bit ints) for each ququart j
    # A ququart error on j is any nonzero 4-bit vector (ex0, ex1, ez0, ez1) in {1..15}!
    # Syndrome bit a = (Bx[a,2j]*ez0 + Bx[a,2j+1]*ez1 + Bz[a,2j]*ex0 + Bz[a,2j+1]*ex1) mod 2!
    c_x0 = np.zeros(m, dtype=np.int32); c_x1 = np.zeros(m, dtype=np.int32)
    c_z0 = np.zeros(m, dtype=np.int32); c_z1 = np.zeros(m, dtype=np.int32)
    for j in range(m):
        vx0 = vx1 = vz0 = vz1 = 0
        for a in range(r):
            if Bx[a, 2*j]:     vx0 |= (1 << a)
            if Bx[a, 2*j + 1]: vx1 |= (1 << a)
            if Bz[a, 2*j]:     vz0 |= (1 << a)
            if Bz[a, 2*j + 1]: vz1 |= (1 << a)
        c_x0[j] = vx0; c_x1[j] = vx1; c_z0[j] = vz0; c_z1[j] = vz1
    cols_bin = np.zeros((m, 15), dtype=np.int32)
    for j in range(m):
        for mask in range(1, 16):
            s = 0
            if mask & 1: s ^= c_z0[j]  # ex0
            if mask & 2: s ^= c_z1[j]  # ex1
            if mask & 4: s ^= c_x0[j]  # ez0
            if mask & 8: s ^= c_x1[j]  # ez1
            cols_bin[j, mask - 1] = s
    ok, fail_w, fi, fj = verify_q4_d5_exact(cols_bin, m)
    return ok, rk, f"ok={ok} fail_w={fail_w} ({fi},{fj})"

# Fetch [[91,79,5]]_4 from codetables.de
url = "https://www.codetables.de/QECC/QECC.php?q=16&n=91&k=79"
html = urllib.request.urlopen(url, timeout=20).read().decode("latin1", errors="ignore")
txt = re.sub(r'<[^>]+>', ' ', html)
txt = re.sub(r'\s+', ' ', txt)
m_pos = txt.find("stabilizer matrix:")
rows = re.findall(r'\[([^\[\]]+)\]', txt[m_pos + len("stabilizer matrix:"):])
tok_map = {"0": 0, "1": 1, "a": 2, "a^2": 3}
Hx = []; Hz = []
for row in rows:
    if "|" not in row: continue
    left, right = row.split("|")
    lx = [tok_map[t] for t in left.strip().split()]
    rz = [tok_map[t] for t in right.strip().split()]
    if len(lx) == 91 and len(rz) == 91:
        Hx.append(lx); Hz.append(rz)
Hx = np.array(Hx, dtype=np.int32); Hz = np.array(Hz, dtype=np.int32)
r, n = Hx.shape

t0 = time.time()
ok91, rk91, msg91 = check_code_complete(Hx, Hz)
print(f"Parent [[91,79,5]]_4 independent check: {msg91}, rank={rk91} ({time.time()-t0:.2f}s)")

# Build P_GF4(S) nullspace (dim 110 over F_2 in GF(4)^91)
eqs = []
for i in range(r):
    for k in range(i + 1, r):
        row = np.zeros(2 * n, dtype=np.int8)
        for c in range(n):
            x = MUL4[Hx[i,c], Hz[k,c]] ^ MUL4[Hz[i,c], Hx[k,c]]
            row[c] = TR4[x]; row[n + c] = TR4[MUL4[2, x]]
        if np.any(row): eqs.append(row)
M = np.array(eqs, dtype=np.int8)
A = M.copy(); m_rows, n_cols = A.shape
pivs = []; row = 0
for col in range(n_cols):
    piv = -1
    for i in range(row, m_rows):
        if A[i, col]: piv = i; break
    if piv == -1: continue
    A[[row, piv]] = A[[piv, row]]
    for i in range(m_rows):
        if i != row and A[i, col]: A[i] ^= A[row]
    pivs.append(col); row += 1
free = [c for c in range(n_cols) if c not in pivs]
B = np.zeros((len(free), n_cols), dtype=np.int8)
for idx, fc in enumerate(free):
    B[idx, fc] = 1
    for pi, pc in enumerate(pivs):
        if A[pi, fc]: B[idx, pc] = 1

# Find codewords of EVERY target open weight in [53..90]!
targets = [53,54,57,58,61,66,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90]
found_vecs = {}
rng = np.random.default_rng(2026)
ones_u = np.zeros(2 * n, dtype=np.int8); ones_u[:n] = 1
ones_v = np.zeros(2 * n, dtype=np.int8); ones_v[n:] = 1
ones_uv = ones_u ^ ones_v

# 1) Fast random sampling over ALL 110 basis vectors (expected weight ~ 68.25, easily spans 50..85!)
# Plus low-weight XORs with ones_u/ones_v/ones_uv to reach 80..90!!
for trial in range(400_000):
    if len(found_vecs) == len(targets): break
    if trial < 150_000:
        # Uniform random element of P_GF4(S): hits 53..82 effortlessly!
        c = rng.integers(0, 2, size=len(free), dtype=np.int8)
        v = (c @ B) % 2
    else:
        # Sparse combinations + all-ones shifts to hit high weights 78..90!
        kp = int(rng.integers(1, 7))
        idxs = rng.choice(len(free), size=kp, replace=False)
        v = np.bitwise_xor.reduce(B[idxs], axis=0)
    for vec in (v, v ^ ones_u, v ^ ones_v, v ^ ones_uv):
        w = int(np.sum(vec[:n] | vec[n:]))
        if w in targets and w not in found_vecs:
            found_vecs[w] = vec.copy()

print(f"\nFound {len(found_vecs)}/{len(targets)} target open weights: {sorted(found_vecs.keys())}")
missing = [t for t in targets if t not in found_vecs]
if missing: print(f"Still missing: {missing}")

# INDEPENDENTLY VERIFY EVERY SINGLE ONE!
verified = []
for m in sorted(found_vecs.keys()):
    vec = found_vecs[m]
    lam = vec[:n] + 2 * vec[n:]  # 0, 1, 2(a), 3(a^2)
    J = np.where(lam != 0)[0]
    assert len(J) == m
    mu = SQRT4[lam[J]]
    Hx_new = MUL4[Hx[:, J], mu[None, :]]
    Hz_new = MUL4[Hz[:, J], mu[None, :]]
    t1 = time.time()
    ok, rk, msg = check_code_complete(Hx_new, Hz_new)
    print(f"  VERIFY [[{m:2d},{m-12:2d},5]]_4: {msg}, rank={rk} ({time.time()-t1:.2f}s)")
    if ok and rk == 24:
        verified.append(m)
        out = {
            "q": 4, "n": int(m), "k": int(m - 12), "d": 5, "pure": True,
            "parent": "[[91,79,5]]_4",
            "support": [int(x) for x in J],
            "mu_gf4": [int(x) for x in mu],
            "Hx4": Hx_new.tolist(), "Hz4": Hz_new.tolist()
        }
        (OUT_DIR / f"qecc_q4_n{m}_k{m-12}_d5_pure.json").write_text(json.dumps(out))

print(f"\n*** TOTAL 100% INDEPENDENTLY BRUTE-FORCE VERIFIED PURE d=5 QUQUART RECORDS: {len(verified)}/{len(targets)}!! ***")
print("Verified lengths m:", verified)

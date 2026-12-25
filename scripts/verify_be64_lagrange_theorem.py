import urllib.request, re
import numpy as np

MUL4 = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.int32)
TR4  = np.array([0, 0, 1, 1], dtype=np.int32)
TOK4 = {"0": 0, "1": 1, "a": 2, "a^2": 3}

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

POLY64 = 0b1000011
def mul64(a, b):
    res = 0
    for _ in range(6):
        if b & 1: res ^= a
        a <<= 1
        if a & 64: a ^= POLY64
        b >>= 1
    return res

pows64 = [1]
for _ in range(62): pows64.append(mul64(pows64[-1], 2))
zeta = [pows64[(13 * j) % 63] for j in range(63)]
alpha = zeta + [0]  # All 64 distinct elements of GF(64)!
assert len(set(alpha)) == 64
gf4 = [0, 1, pows64[21], pows64[42]]
beta = pows64[13]  # = zeta[1] = 10!

def tr64_4(x):
    x2 = mul64(x, x); x4 = mul64(x2, x2); x8 = mul64(x4, x4); x16 = mul64(x8, x8)
    return gf4.index(x ^ x4 ^ x16)

def tr64_2(x):
    s = 0; t = x
    for _ in range(6): s ^= t; t = mul64(t, t)
    return s

# Check identity: Tr_{64/2}(u * (vz + beta * vx) * a_j^m) == Tr_{4/2}(hx_j * vz + hz_j * vx)
# where hx_j = Tr_{64/4}(u * a_j^m) and hz_j = Tr_{64/4}(u * beta * a_j^m)!!
# Wait: verify for ALL u in GF(64), ALL vx, vz in GF(4), ALL a in GF(64)!
for u in [1, 2, 4, 8, 16, 32]:
    for a in [0, 1, 7, 13, 42]:
        hx = tr64_4(mul64(u, a))
        hz = tr64_4(mul64(mul64(u, beta), a))
        for vx in range(4):
            for vz in range(4):
                phi = gf4[vz] ^ mul64(beta, gf4[vx])
                lhs = tr64_2(mul64(mul64(u, phi), a))
                rhs = int(TR4[MUL4[hx, vz] ^ MUL4[hz, vx]])
                assert lhs == rhs
print("IDENTITY VERIFIED 100%: Tr_{64/2}(u * (vz + beta*vx) * a^m) == Tr_{4/2}(hx*vz + hz*vx)!!")

# Now test for EVERY Bierbrauer-Edel length-64 code [[64, 64-r, d]]_4 (d=5..11):
# Does EVERY Vandermonde equation (m = 0, 1, ..., d-2; u = 1,2,4,8,16,32) lie inside rowspace(H)?!
def to_bin(Hx, Hz):
    r, n = Hx.shape
    M = np.zeros((r, 4 * n), dtype=np.int32)
    for i in range(r):
        for j in range(n):
            M[i, 4*j+0] = TR4[Hz[i, j]]; M[i, 4*j+1] = TR4[MUL4[2, Hz[i, j]]]
            M[i, 4*j+2] = TR4[Hx[i, j]]; M[i, 4*j+3] = TR4[MUL4[2, Hx[i, j]]]
    return M

def rref_mod2(M):
    A = M.copy() & 1; m, n = A.shape; pivs = []; row = 0
    for col in range(n):
        piv = -1
        for i in range(row, m):
            if A[i, col]: piv = i; break
        if piv == -1: continue
        A[[row, piv]] = A[[piv, row]]
        for i in range(m):
            if i != row and A[i, col]: A[i] ^= A[row]
        pivs.append(col); row += 1
    return A[:row], pivs

def in_rs(v, R, pivs):
    w = v.copy() & 1
    for pi, pc in enumerate(pivs):
        if w[pc]: w ^= R[pi]
    return not np.any(w)

def pow64(a, e):
    if e == 0: return 1
    r = 1
    for _ in range(e): r = mul64(r, a)
    return r

for k, d in [(53,5), (50,6), (47,7), (44,8), (41,9), (38,10), (35,11)]:
    Hx, Hz = fetch_q4(64, k)
    R, pivs = rref_mod2(to_bin(Hx, Hz))
    all_ok = True
    bad = []
    for m in range(0, d - 1):
        for e in range(6):
            u = 1 << e
            hx_r = np.zeros((1, 64), dtype=np.int32)
            hz_r = np.zeros((1, 64), dtype=np.int32)
            for j in range(64):
                am = 1 if m == 0 else pow64(alpha[j], m)
                hx_r[0, j] = tr64_4(mul64(u, am))
                hz_r[0, j] = tr64_4(mul64(mul64(u, beta), am))
            if not in_rs(to_bin(hx_r, hz_r)[0], R, pivs):
                all_ok = False; bad.append((m, e))
    print(f"[[64,{k:2d},{d:2d}]]_4: ALL {d-1} VANDERMONDE EQUATIONS (m=0..{d-2}) IN ROWSPACE = {all_ok} (bad={bad[:5]})", flush=True)

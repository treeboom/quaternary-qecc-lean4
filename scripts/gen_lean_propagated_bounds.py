"""
Generate standalone pure-kernel Lean 4 module:
  - PropagatedTableBounds.lean
    Certifies ALL 385 live-registry (Tier-1) quaternary QECC table improvements —
    including ALL 304 audited Tier-3 novel table cells — directly from our 176
    Lean-verified direct codes via the three kernel-proved propagation rules in
    `PropagationQ4.lean` (`q4_pure_shortening`, `q4_subcode_pure`, `q4_subcode`,
    `q4_lengthening`):
      * 355 / 385 Tier-1 cells (276 / 304 Tier-3 novel cells): 100% UNCONDITIONAL!
      *  30 / 385 Tier-1 cells ( 28 / 304 Tier-3 novel cells): reduced SOLELY to
        `egloo_97_73_8.isDistanceGe 8` or `egloo_51_25_10.isDistanceGe 10`.

ZERO sorry, ZERO native_decide, ZERO Mathlib.
"""
import json
import re
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean" / "QECCProof"

DIRECT_MODULES = [
    ("QECCProof.CodeQ4_Records_D5", "QECCProof.BE64.D5", "uncond"),
    ("QECCProof.CodeQ4_Records_D6_D7", "QECCProof.BE64.D6_D7", "uncond"),
    ("QECCProof.CodeQ4_Records_D8_D11", "QECCProof.BE64.D8_D11", "uncond"),
    ("QECCProof.CodeQ4_BE85_D7", "QECCProof.BE85.D7", "uncond"),
    ("QECCProof.CodeQ4_BE85_D8_D9", "QECCProof.BE85.D8_D9", "uncond"),
    ("QECCProof.CodeQ4_Records_P91", "QECCProof.P91.Records", "uncond"),
    ("QECCProof.CodeQ4_Records_EGLOO", "QECCProof.EGLOO.Records", "egloo"),
]


def load_direct_symbols():
    """Map (n, k, d) -> (qualified_prefix, tag) from the 7 direct Lean files."""
    manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    parent_by_nkd = {(c["n"], c["k"], c["new_d"]): c["parent"] for c in manifest["q4_direct_codes"]}
    syms = {}
    for mod, ns, kind in DIRECT_MODULES:
        fname = mod.split(".")[-1] + ".lean"
        txt = (LEAN_DIR / fname).read_text(encoding="utf-8")
        for m in re.finditer(r"^def\s+(code_(\d+)_(\d+)_(\d+))\s*:", txt, re.M):
            cname, n, k, d = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
            par = parent_by_nkd[(n, k, d)]
            if kind == "uncond":
                tag = "uncond"
            elif par == "[[97, 73, 8]]_4":
                tag = "egloo97"
            else:
                assert par == "[[51, 25, 10]]_4"
                tag = "egloo51"
            syms[(n, k, d)] = (f"{ns}.{cname}", tag)
    assert len(syms) == 176
    return syms


def run_bfs(seeds: list[tuple[int, int, int, str]]):
    """
    BFS over states (n, k, d, is_pure) for a single provenance tag.
    Returns dict: state -> derivation tuple:
      ("direct", qual_name)
      ("pure_shortening", parent_state)
      ("subcode_pure", parent_state)
      ("subcode", parent_state)
      ("lengthening", parent_state)
      ("of_pure", parent_state)
    """
    deriv = {}
    best_pure = {}
    best_gen = {}
    q = deque()

    for n, k, d, qname in seeds:
        st_p = (n, k, d, True)
        deriv[st_p] = ("direct", qname)
        best_pure[(n, k)] = max(best_pure.get((n, k), 0), d)
        best_gen[(n, k)] = max(best_gen.get((n, k), 0), d)
        q.append(st_p)

    while q:
        n, k, d, is_pure = q.popleft()
        st = (n, k, d, is_pure)

        def push(nn, kk, dd, ip, rule):
            if nn < 1 or nn > 100 or kk < 0 or kk > nn or dd < 1:
                return
            nst = (nn, kk, dd, ip)
            if ip:
                if dd > best_pure.get((nn, kk), 0):
                    best_pure[(nn, kk)] = dd
                    if dd > best_gen.get((nn, kk), 0):
                        best_gen[(nn, kk)] = dd
                    deriv[nst] = (rule, st)
                    q.append(nst)
            else:
                if dd > best_gen.get((nn, kk), 0):
                    best_gen[(nn, kk)] = dd
                    deriv[nst] = (rule, st)
                    q.append(nst)

        # 1. Pure shortening: (n,k,d,True) -> (n-1,k+1,d-1,True)
        if is_pure and n >= 2 and d >= 2 and k + 2 <= n:
            push(n - 1, k + 1, d - 1, True, "pure_shortening")
        # 2. Subcode: (n,k,d,ip) -> (n,k-1,d,ip) (k >= 1 if pure, k >= 2 if general)
        if (k >= 1 if is_pure else k >= 2) and k <= n:
            push(n, k - 1, d, is_pure, "subcode_pure" if is_pure else "subcode")
        # 3. Lengthening: (n,k,d,any) -> (n+1,k,d,False) (guarded by 1 <= k <= n)
        if 1 <= k <= n and n < 100:
            if is_pure:
                # Pass through of_pure implicitly in proof term!
                push(n + 1, k, d, False, "lengthening_from_pure")
            else:
                push(n + 1, k, d, False, "lengthening")

    return deriv, best_pure, best_gen


def main():
    syms = load_direct_symbols()
    manifest = json.loads((ROOT / "results" / "conformal_q4_manifest.json").read_text(encoding="utf-8"))
    audit = json.loads((ROOT / "results" / "prior_art_audit_2026.json").read_text(encoding="utf-8"))

    tier1_cells = sorted(
        [(c["n"], c["k"], c["new_lb"]) for c in manifest["q4_total_propagated_cells"]]
    )
    tier3_set = {(c["n"], c["k"], c["new_lb"]) for c in audit["q4_tier3_novel_cells"]}
    assert len(tier1_cells) == 385 and len(tier3_set) == 304

    seeds_by_tag = {"uncond": [], "egloo97": [], "egloo51": []}
    for (n, k, d), (qname, tag) in sorted(syms.items()):
        seeds_by_tag[tag].append((n, k, d, qname))

    bfs_res = {tag: run_bfs(seeds) for tag, seeds in seeds_by_tag.items()}

    # Choose best provenance for every target cell (priority: uncond > egloo97 > egloo51)
    # Also find exact state (n, k, d_achieved, is_pure) with d_achieved >= d_req!
    needed_nodes = []  # ordered (tag, state)
    seen_nodes = set()

    def ensure_node(tag, st):
        key = (tag, st)
        if key in seen_nodes:
            return
        deriv = bfs_res[tag][0]
        rule, arg = deriv[st]
        if rule != "direct":
            ensure_node(tag, arg)
        seen_nodes.add(key)
        needed_nodes.append(key)

    target_bindings = []  # (n, k, d_req, tag, achieved_state, is_tier3)
    counts_t1 = {"uncond": 0, "egloo97": 0, "egloo51": 0}
    counts_t3 = {"uncond": 0, "egloo97": 0, "egloo51": 0}

    for n, k, d_req in tier1_cells:
        chosen = None
        for tag in ("uncond", "egloo97", "egloo51"):
            deriv, bp, bg = bfs_res[tag]
            if bp.get((n, k), 0) >= d_req:
                d_ach = bp[(n, k)]
                chosen = (tag, (n, k, d_ach, True))
                break
            if bg.get((n, k), 0) >= d_req:
                d_ach = bg[(n, k)]
                chosen = (tag, (n, k, d_ach, False))
                break
        assert chosen is not None, f"Unreachable cell ({n},{k},{d_req})!"
        tag, st = chosen
        ensure_node(tag, st)
        is_t3 = (n, k, d_req) in tier3_set
        counts_t1[tag] += 1
        if is_t3:
            counts_t3[tag] += 1
        target_bindings.append((n, k, d_req, tag, st, is_t3))

    print(f"Tier-1 (385): {counts_t1}")
    print(f"Tier-3 (304): {counts_t3}")
    print(f"Total DAG step nodes needed: {len(needed_nodes)}")

    def node_name(tag, st):
        n, k, d, ip = st
        p = "p" if ip else "g"
        return f"dag_{tag}_{p}_{n}_{k}_{d}"

    def hyp_sig(tag):
        if tag == "uncond":
            return ""
        elif tag == "egloo97":
            return "(hpar : QECCProof.EGLOO.egloo_97_73_8.isDistanceGe 8) "
        else:
            return "(hpar : QECCProof.EGLOO.egloo_51_25_10.isDistanceGe 10) "

    def hyp_arg(tag):
        return "" if tag == "uncond" else " hpar"

    lines = [
        "/-",
        "  QECCProof/PropagatedTableBounds.lean",
        "  Pure-kernel Lean 4 formalization of ALL 385 live-registry (Tier-1) quaternary",
        "  QECC table lower bounds — including ALL 304 audited Tier-3 novel table cells —",
        "  derived directly from the 176 kernel-verified direct codes via the three",
        "  kernel-proved propagation rules in `PropagationQ4.lean`:",
        "    - 355 / 385 Tier-1 cells (276 / 304 Tier-3 novel cells): 100% UNCONDITIONAL",
        "    -  30 / 385 Tier-1 cells ( 28 / 304 Tier-3 novel cells): reduced solely to",
        "      `egloo_97_73_8.isDistanceGe 8` or `egloo_51_25_10.isDistanceGe 10`.",
        "",
        "  ZERO sorry, ZERO native_decide, ZERO Mathlib.",
        "-/",
        "import QECCProof.PropagationQ4",
        "import QECCProof.CodeQ4_Records_D5",
        "import QECCProof.CodeQ4_Records_D6_D7",
        "import QECCProof.CodeQ4_Records_D8_D11",
        "import QECCProof.CodeQ4_BE85_D7",
        "import QECCProof.CodeQ4_BE85_D8_D9",
        "import QECCProof.CodeQ4_Records_P91",
        "import QECCProof.CodeQ4_Records_EGLOO",
        "",
        "namespace QECCProof.Q4.TableBounds",
        "",
        "open QECCProof.Q4",
        "",
        "/-! ### 1. Derivation DAG Nodes (Pure & General Propagated Codes) -/",
        "",
    ]

    for tag, st in needed_nodes:
        n, k, d, ip = st
        nm = node_name(tag, st)
        pred = f"ExistsPureQ4Code {n} {k} {d}" if ip else f"ExistsQ4Code {n} {k} {d}"
        rule, arg = bfs_res[tag][0][st]
        if rule == "direct":
            qname = arg
            pure_thm = f"{qname}_pure_d" if tag == "uncond" else f"({qname}_pure_d hpar)"
            body = f"⟨{qname}, {qname}_commuting, {qname}_fullRank, {pure_thm}⟩"
        elif rule == "pure_shortening":
            pnm = node_name(tag, arg)
            body = f"q4_pure_shortening (by decide) (by decide) (by decide) ({pnm}{hyp_arg(tag)})"
        elif rule == "subcode_pure":
            pnm = node_name(tag, arg)
            body = f"q4_subcode_pure (by decide) (by decide) ({pnm}{hyp_arg(tag)})"
        elif rule == "subcode":
            pnm = node_name(tag, arg)
            body = f"q4_subcode (by decide) (by decide) ({pnm}{hyp_arg(tag)})"
        elif rule == "lengthening_from_pure":
            pnm = node_name(tag, arg)
            body = f"q4_lengthening (by decide) (by decide) (ExistsQ4Code.of_pure ({pnm}{hyp_arg(tag)}))"
        elif rule == "lengthening":
            pnm = node_name(tag, arg)
            body = f"q4_lengthening (by decide) (by decide) ({pnm}{hyp_arg(tag)})"
        else:
            raise ValueError(rule)
        lines.append(f"private theorem {nm} {hyp_sig(tag)}: {pred} := {body}")

    lines.append("")
    lines.append("/-! ### 2. All 385 Tier-1 Live-Registry Bounds (Including All 304 Audited Tier-3 Novel Bounds) -/")
    lines.append("")

    for n, k, d_req, tag, st, is_t3 in target_bindings:
        _, _, d_ach, ip = st
        pnm = node_name(tag, st)
        expr = f"({pnm}{hyp_arg(tag)})"
        if ip:
            expr = f"ExistsQ4Code.of_pure {expr}"
        if d_ach > d_req:
            expr = f"ExistsQ4Code.mono_d (by decide) ({expr})"
        tier_note = "Tier-3 novel" if is_t3 else "Tier-1 live"
        lines.append(f"/-- [[{n}, {k}, >= {d_req}]]_4 ({tier_note}, {tag}). -/")
        lines.append(f"theorem bound_{n}_{k}_{d_req} {hyp_sig(tag)}: ExistsQ4Code {n} {k} {d_req} := {expr}")

    lines.append("")
    lines.append("end QECCProof.Q4.TableBounds")
    (LEAN_DIR / "PropagatedTableBounds.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote PropagatedTableBounds.lean ({len(target_bindings)} table-bound theorems)!")


if __name__ == "__main__":
    main()

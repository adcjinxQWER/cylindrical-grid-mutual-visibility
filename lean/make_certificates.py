"""Build kernel-checkable route certificates from the eight layouts in Table 2.

The search is untrusted. Certificates.lean verifies every step, every internal
vertex and the exact shortest length independently of this program.
"""
from collections import deque
from pathlib import Path
import importlib.util
import sys

sys.dont_write_bytecode = True
project = Path(__file__).resolve().parent
source = project.parent / "scripts" / "check_small.py"
spec = importlib.util.spec_from_file_location("paper_witnesses", source)
witnesses = importlib.util.module_from_spec(spec)
spec.loader.exec_module(witnesses)

def paths_by_start(s, t, points, start):
    selected = set(points)
    prev = {start: None}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        a, b = u
        for direction, v in enumerate(((a + 1, b), (a - 1, b),
                                       (a, (b + 1) % t), (a, (b - 1) % t))):
            if v in prev or not 0 <= v[0] < s:
                continue
            prev[v] = (u, direction)
            if v not in selected:
                queue.append(v)
    codes = []
    for v in points:
        u = v
        code = 0
        length = 0
        while u != start:
            u, direction = prev[u]
            code = 4 * code + direction
            length += 1
        d = abs(start[1] - v[1])
        assert length == abs(start[0] - v[0]) + min(d, t - d)
        codes.append(code)
    return codes

def write_module(filename, layouts):
    body = ["import Certificates", "", "namespace Cylinder.Small", "",
            "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", ""]
    outline = []
    for t, rows in layouts:
        s = len(rows)
        pts = [(i, c) for i, row in enumerate(rows) for c in sorted(row)]
        name = f"h{s}t{t}"
        body += [f"def {name} : List Vertex := [" + ", ".join(f"({r},{c})" for r,c in pts) + "]", ""]
        strings = ["[" + ",".join(map(str, paths_by_start(s, t, pts, u))) + "]" for u in pts]
        body += [f"private def {name}Routes : List (List Nat) := [", "  " + ",\n  ".join(strings) + "]", "",
                 f"theorem {name}_mutual : Mutual {s} {t} {name} := by",
                 f"  apply certified (codes := {name}Routes)", "  · decide",
                 f"  · exact List.all_eq_true.mp (show {name}.all (fun u => decide (Inside {s} {t} u)) = true by decide) |> fun h u hu => of_decide_eq_true (h u hu)",
                 "  · rfl", "",
                 f"theorem {name}_size : {name}.length = {len(pts)} := by decide", ""]
        outline.append((s,t,len(pts),name))
    body += ["end Cylinder.Small", ""]
    (project / filename).write_text("\n".join(body), encoding="utf-8")
    for entry in outline:
        print(entry)


main_layouts = [(t, witnesses.make_rows(t, pattern, order))
                for t, pattern, order in witnesses.CERTIFICATES]
write_module("Small.lean", main_layouts)
# The paper obtains the short layout by removing the initial singleton row.
# These two independent certificates also check the row renumbering.
write_module("ShortCases.lean", [(t, rows[1:]) for t, rows in main_layouts if t in (14, 17)])

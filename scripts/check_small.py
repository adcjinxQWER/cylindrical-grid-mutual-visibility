"""Verify the eight small witnesses in the paper, using only Python 3.

For each pair, unfold each shortest circular arc to a rectangle. Dynamic
programming decides whether a monotone path avoids the other marked vertices.
Run: python -B check_small.py
"""

from itertools import combinations


# Circumference, block pattern, common order for both ordinary blocks.
CERTIFICATES = (
    (12, "BB",   (0, 1, 3, 2)),
    (13, "BB",   (0, 1, 3, 2)),
    (13, "AMB",  (0, 2, 1, 3)),
    (14, "EAMB", (0, 2, 3, 1)),
    (15, "BB",   (0, 1, 2, 4, 3)),
    (16, "BB",   (0, 1, 2, 4, 3)),
    (16, "AMB",  (0, 1, 3, 4, 2)),
    (17, "EAMB", (0, 1, 3, 4, 2)),
)


def make_rows(t, pattern, order):
    k, r = divmod(t, 3)
    if sorted(order) != list(range(k)):
        raise ValueError("invalid row permutation")
    gap = k + int(r == 2)
    bottom = [(j, j + gap, j + 2 * gap) for j in order]
    if pattern == "BB" and r in (0, 1):
        return bottom + bottom
    top = [tuple((col + k + 1) % t for col in row) for row in bottom]
    if pattern == "AMB" and r == 1:
        return top + [(k, 3 * k)] + bottom
    if pattern == "EAMB" and r == 2:
        return [(2 * k + 1,)] + top + [(0, k, 2 * k + 1)] + bottom
    raise ValueError("block pattern does not match the circumference")


def visible(u, v, marked, t):
    row, col = u
    last_row, last_col = v
    height = abs(last_row - row)
    row_step = 1 if last_row >= row else -1
    clockwise = (last_col - col) % t
    width = min(clockwise, t - clockwise)
    obstacles = marked - {u, v}

    for sign in (1, -1):
        if (col + sign * width) % t != last_col:
            continue
        # Before an update, previous[j] is the value on the preceding row.
        previous = [False] * (width + 1)
        for i in range(height + 1):
            current = [False] * (width + 1)
            for j in range(width + 1):
                vertex = (row + row_step * i, (col + sign * j) % t)
                if vertex in obstacles:
                    continue
                current[j] = ((i == j == 0) or previous[j]
                              or (j > 0 and current[j - 1]))
            previous = current
        if previous[width]:
            return True
    return False


def main():
    total = 0
    for t, pattern, order in CERTIFICATES:
        rows = make_rows(t, pattern, order)
        marked = {(i, col) for i, entries in enumerate(rows) for col in entries}
        if any(col < 0 or col >= t for _, col in marked):
            raise ValueError("column outside the cycle")
        if len(marked) != min(3 * len(rows), 2 * t):
            raise ValueError("unexpected witness cardinality")
        if pattern == "EAMB" and len(rows[0]) != 1:
            raise ValueError("first row must be removable")
        if pattern == "BB" and any(len(entries) != 3 for entries in rows):
            raise ValueError("the short-height witness must have three points per row")
        pairs = 0
        for u, v in combinations(sorted(marked), 2):
            if not visible(u, v, marked, t):
                raise ValueError(f"blocked pair at t={t}: {u}, {v}")
            pairs += 1
        total += pairs
        print(f"t={t:2}, {pattern:4}, rows={len(rows):2}, points={len(marked):2}, pairs={pairs}")
    print(f"Passed all {len(CERTIFICATES)} certificates and {total} unordered pairs.")


if __name__ == "__main__":
    main()

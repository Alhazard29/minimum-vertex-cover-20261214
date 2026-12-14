import os

BITS = [1 << i for i in range(40)]


def alpha_component(cmask, adj, comp):
    """Size of a maximum independent set inside cmask (alpha), via maximum
    clique search on the complement graph with greedy-colouring bound.
    Colour classes are cliques in the original graph, so a class is built
    by repeatedly intersecting the candidate set with adjacency masks."""
    # Greedy incumbent: take lowest-numbered available vertex repeatedly,
    # then the same from the high end; keep the better.
    best = 0
    p = cmask
    while p:
        v = (p & -p).bit_length() - 1
        best += 1
        p &= comp[v]
    c = 0
    p = cmask
    while p:
        v = p.bit_length() - 1
        c += 1
        p &= comp[v]
    if c > best:
        best = c
    bl = [best]

    def expand(r, cand, adj=adj, comp=comp, bl=bl, bits=BITS):
        # Colour-sort candidates: vertices sharing a colour form a clique
        # in the original graph, so r + colour is an upper bound on any
        # independent set reachable from here.
        order = []
        ap = order.append
        color = 0
        p = cand
        while p:
            color += 64
            q = p
            while q:
                lsb = q & -q
                v = lsb.bit_length() - 1
                ap(color | v)
                p ^= lsb
                q &= adj[v]
        if color == len(order) << 6:
            # Every colour class is a singleton: cand itself is an
            # independent set.
            if r + len(order) > bl[0]:
                bl[0] = r + len(order)
            return
        while order:
            e = order.pop()
            if r + (e >> 6) <= bl[0]:
                return
            v = e & 63
            newp = cand & comp[v]
            if newp:
                expand(r + 1, newp)
            elif r + 1 > bl[0]:
                bl[0] = r + 1
            cand ^= bits[v]

    expand(0, cmask)
    return bl[0]


def min_vertex_cover(n, adj):
    if n == 0:
        return 0
    bits = BITS
    alive = (1 << n) - 1
    alpha = 0
    deg = [a.bit_count() for a in adj]
    # In denser graphs, folding a degree-2 vertex whose neighbours have
    # high degree tends to hurt the search; leave those in the core.
    fold_cap = sum(deg) > 6 * n
    queue = [v for v in range(n) if deg[v] <= 2]
    qi = 0
    while qi < len(queue):
        v = queue[qi]
        qi += 1
        if not (alive >> v) & 1:
            continue
        nb = adj[v] & alive
        d = nb.bit_count()
        if d == 0:
            # Isolated vertex: always taken.
            alpha += 1
            alive ^= bits[v]
        elif d == 1:
            # Leaf: some maximum independent set contains the leaf, so
            # take it and drop its neighbour.
            u = nb.bit_length() - 1
            alpha += 1
            alive ^= bits[v] | bits[u]
            mm = adj[u] & alive
            while mm:
                lsb = mm & -mm
                w = lsb.bit_length() - 1
                mm ^= lsb
                deg[w] -= 1
                if deg[w] <= 2:
                    queue.append(w)
        elif d == 2:
            lsb = nb & -nb
            u = lsb.bit_length() - 1
            w = (nb ^ lsb).bit_length() - 1
            if (adj[u] >> w) & 1:
                # Triangle v-u-w with v of degree 2: some maximum
                # independent set contains v, so take it and drop u, w.
                alpha += 1
                alive ^= bits[v] | bits[u] | bits[w]
                mm = (adj[u] | adj[w]) & alive
                while mm:
                    lsb = mm & -mm
                    x = lsb.bit_length() - 1
                    mm ^= lsb
                    deg[x] = (adj[x] & alive).bit_count()
                    if deg[x] <= 2:
                        queue.append(x)
            elif fold_cap and (deg[u] > 5 or deg[w] > 5):
                continue
            else:
                # Degree-2 folding: u and w are non-adjacent, so either v
                # or both of u, w can be taken.  Fold u and w into v
                # (v becomes adjacent to all their other neighbours) and
                # count one extra independent vertex.
                alpha += 1
                alive ^= bits[u] | bits[w]
                newnb = ((adj[u] | adj[w]) & alive) ^ bits[v]
                mm = newnb
                while mm:
                    lsb = mm & -mm
                    x = lsb.bit_length() - 1
                    mm ^= lsb
                    adj[x] = (adj[x] ^ (adj[x] & nb)) | bits[v]
                    deg[x] = (adj[x] & alive).bit_count()
                    if deg[x] <= 2:
                        queue.append(x)
                adj[v] = newnb
                deg[v] = newnb.bit_count()
                if deg[v] <= 2:
                    queue.append(v)
    if not alive:
        return n - alpha
    full = (1 << n) - 1
    comp = [full ^ a ^ b for a, b in zip(adj, bits)]
    # Split the remaining core into connected components; alpha adds up.
    remaining = alive
    while remaining:
        seed = remaining & -remaining
        cmask = seed
        frontier = seed
        while frontier:
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                nxt |= adj[lsb.bit_length() - 1]
                f ^= lsb
            frontier = nxt & (alive ^ cmask)
            cmask |= frontier
        remaining ^= cmask
        if cmask.bit_count() <= 2:
            alpha += 1
        else:
            alpha += alpha_component(cmask, adj, comp)
    return n - alpha


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = os.listdir(in_dir)
    name = None
    for cand in names:
        if cand.endswith(".in"):
            name = cand
            break
    if name is None:
        name = names[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read()
    nums = list(map(int, data.split()))
    answers = []
    append = answers.append
    bits = BITS
    mvc = min_vertex_cover
    if nums:
        idx = 1
        for _ in range(nums[0]):
            n = nums[idx]
            m = nums[idx + 1]
            idx += 2
            end = idx + 2 * m
            us = nums[idx:end:2]
            vs = nums[idx + 1:end:2]
            idx = end
            adj = [0] * n
            for u, v in zip(us, vs):
                adj[u] |= bits[v]
                adj[v] |= bits[u]
            # Relabel by ascending degree when degrees vary enough: the
            # colouring bound and greedy incumbent both work better with
            # low-degree vertices first. Skipped for dense/regular graphs,
            # where it does not pay for itself.
            if n >= 28 and 2 * n <= m <= 8 * n:
                deg = [a.bit_count() for a in adj]
                if max(deg) - min(deg) >= 4:
                    order = sorted(range(n), key=deg.__getitem__)
                    pos = [0] * n
                    for new, old in enumerate(order):
                        pos[old] = new
                    adj = [0] * n
                    for u, v in zip(us, vs):
                        pu = pos[u]
                        pv = pos[v]
                        adj[pu] |= bits[pv]
                        adj[pv] |= bits[pu]
            append(str(mvc(n, adj)))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    out_path = os.path.join(out_dir, out_name)
    with open(out_path, "w") as fh:
        fh.write("\n".join(answers))
        if answers:
            fh.write("\n")
    os.chmod(out_path, 0o644)


if __name__ == "__main__":
    main()

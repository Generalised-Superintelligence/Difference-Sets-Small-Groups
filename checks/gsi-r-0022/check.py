#!/usr/bin/env python3
"""Checker for GSI-R-0022: difference sets in non-abelian groups of order below 100 (the four DifSets gaps)
and (100,45,20) difference sets in two of the 16 groups of order 100.  Python 3 standard library only.

What it verifies, from the data files next to it:
  [1] the groups H3 and H4 of order 100, built from their presentations (order, associativity, relations, action of z
      on E = <x,y>), and their automorphism groups by exhaustive search over the images of the generators;
  [2] every listed set (16 + 46 class representatives) is a (100,45,20) difference set, by counting all quotients;
      the representatives are pairwise inequivalent under D -> g.phi(D) (g in G, phi in Aut(G); complements are
      not identified); the order of each stabiliser; the shape of every set;
  [3] eight published sets (Jorgensen-Klin 2003, Table 8.2) are difference sets in the same groups and lie in the
      listed classes;
  [4] the four groups of order 70, 75, 78, 78 built from presentations; the parameter arithmetic; every admissible
      image of a difference set on an abelian quotient (and on the quotient D10) by exhaustive enumeration, with
      the number of classes under translation and induced automorphisms.
Pairwise inequivalence is checked twice: by normal forms, and by brute force over all pairs (g, phi) of G x Aut(G).
It does NOT reproduce that no further class exists in [2], nor that no image in [4] lifts to a difference set.
"""
import sys, os, time, random, hashlib, itertools
from collections import Counter, defaultdict
from math import isqrt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("  FAILED:", msg)
    return cond


def stamp():
    return "%.1f s" % (time.time() - T0)


# --------------------------------------------------------------------------------------------------------------
# Section 0: file digests
# --------------------------------------------------------------------------------------------------------------
def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def section0():
    print("[0] SHA256SUMS")
    path = os.path.join(HERE, "SHA256SUMS")
    if not os.path.exists(path):
        check(False, "SHA256SUMS missing")
        return
    n = 0
    for line in open(path):
        if not line.strip():
            continue
        digest, name = line.split()
        if name == "check.out":
            continue  # the output of this very run
        full = os.path.join(HERE, name)
        ok = os.path.exists(full) and sha256(full) == digest
        check(ok, "digest of " + name)
        n += ok
    print("  %d files match their digests (check.out excluded)" % n)


# --------------------------------------------------------------------------------------------------------------
# Section 1: the groups H3 (beta = 2) and H4 (beta = 3) of order 100
#   <x, y, z | x^5 = y^5 = z^4 = 1, xy = yx, z x z^-1 = x^2, z y z^-1 = y^beta>
#   element x^a y^b z^c has index 25 c + 5 a + b; E = <x, y> is identified with F_5^2 by (a, b), index 5 a + b
# --------------------------------------------------------------------------------------------------------------
class G100:
    def __init__(self, beta):
        self.beta = beta
        self.name = {2: "H3 (z acts as the scalar 2: Iiams' G16, SmallGroup(100,11))",
                     3: "H4 (z acts as diag(2,3): Iiams' G13, SmallGroup(100,12))"}[beta]
        b = beta
        pw2 = [pow(2, c, 5) for c in range(4)]
        pwb = [pow(b, c, 5) for c in range(4)]
        self.tri = [(i % 25 // 5, i % 5, i // 25) for i in range(100)]

        def mul(i, j):
            a1, b1, c1 = self.tri[i]
            a2, b2, c2 = self.tri[j]
            return 25 * ((c1 + c2) % 4) + 5 * ((a1 + pw2[c1] * a2) % 5) + (b1 + pwb[c1] * b2) % 5

        self.T = [[mul(i, j) for j in range(100)] for i in range(100)]
        self.inv = [next(j for j in range(100) if self.T[i][j] == 0) for i in range(100)]
        # the action of Z^c on E, as tables on the 25 points a*5+b
        self.Zp = []
        for c in range(4):
            self.Zp.append([5 * ((pw2[c] * (p // 5)) % 5) + (pwb[c] * (p % 5)) % 5 for p in range(25)])
        self.add = [[5 * ((p // 5 + q // 5) % 5) + (p % 5 + q % 5) % 5 for q in range(25)] for p in range(25)]
        self.sub = [[5 * ((p // 5 - q // 5) % 5) + (p % 5 - q % 5) % 5 for q in range(25)] for p in range(25)]
        self.neg = [5 * ((-(p // 5)) % 5) + (-(p % 5)) % 5 for p in range(25)]
        # (Z - 1)^{-1}
        zm1 = [self.sub[self.Zp[1][w]][w] for w in range(25)]
        self.inv_zm1 = [None] * 25
        for w in range(25):
            self.inv_zm1[zm1[w]] = w
        assert None not in self.inv_zm1
        # translation of a 25-bit mask of E
        rot = [[((r << s) | (r >> (5 - s))) & 31 for r in range(32)] for s in range(5)]
        self._rot = rot

    def transl(self, mask, t):
        tx, ty = divmod(t, 5)
        out = 0
        rot = self._rot[ty]
        for x in range(5):
            r = (mask >> (5 * x)) & 31
            if r:
                out |= rot[r] << (5 * ((x + tx) % 5))
        return out

    @staticmethod
    def maskmap(mask, tab):
        out = 0
        i = 0
        while mask:
            if mask & 1:
                out |= 1 << tab[i]
            mask >>= 1
            i += 1
        return out


def verify_group100(G):
    T, inv = G.T, G.inv
    check(all(T[0][i] == i == T[i][0] for i in range(100)), "identity")
    assoc = all(T[T[a][b]][c] == T[a][T[b][c]] for a in range(100) for b in range(100) for c in range(100))
    check(assoc, "associativity of " + G.name)
    x, y, z = 5, 1, 25  # x = (a=1,b=0), y = (a=0,b=1), z = c 1

    def pw(g, m):
        r = 0
        for _ in range(m):
            r = T[r][g]
        return r

    check(pw(x, 5) == 0 and pw(y, 5) == 0 and pw(z, 4) == 0, "x^5 = y^5 = z^4 = 1")
    check(T[x][y] == T[y][x], "xy = yx")
    zi = inv[z]
    check(T[T[z][x]][zi] == pw(x, 2), "z x z^-1 = x^2")
    check(T[T[z][y]][zi] == pw(y, G.beta), "z y z^-1 = y^beta")
    ords = []
    for g in range(100):
        m, r = 1, g
        while r != 0:
            r = T[r][g]
            m += 1
        ords.append(m)
    prof = sorted(Counter(ords).items())
    centre = [g for g in range(100) if all(T[g][h] == T[h][g] for h in range(100))]
    print("  %s" % G.name)
    print("    order 100, associative; element orders %s; centre of order %d" % (prof, len(centre)))
    check(prof == [(1, 1), (2, 25), (4, 50), (5, 24)] and len(centre) == 1, "order profile")
    return ords


def automorphisms100(G, ords):
    """All automorphisms: images of x, y in E, of z among the 50 elements of order 4, satisfying the relations."""
    T, inv = G.T, G.inv

    def pw(g, m):
        r = 0
        for _ in range(m):
            r = T[r][g]
        return r

    E1 = [p for p in range(1, 25)]
    Z4 = [g for g in range(100) if ords[g] == 4]
    auts = []
    for xi in E1:
        x2 = pw(xi, 2)
        for yi in E1:
            if yi in (0, xi, pw(xi, 2), pw(xi, 3), pw(xi, 4)):
                continue  # y' must not lie in <x'>
            yb = pw(yi, G.beta)
            for zi in Z4:
                zinv = inv[zi]
                if T[T[zi][xi]][zinv] == x2 and T[T[zi][yi]][zinv] == yb:
                    auts.append((xi, yi, zi))
    return auts


# canonical form ----------------------------------------------------------------------------------------------
def pieces_of(D):
    P = [0, 0, 0, 0]
    for d in D:
        P[d // 25] |= 1 << (d % 25)
    return P


class Canon:
    """D ~ g.phi(D) with g in G, phi in Aut(G).  Every automorphism acts on E by a matrix A and sends z to e0 z^j; the
    pairs (A, j) form a group L, and e0 only adds inner automorphisms by E.  Left translations by z^s rotate the
    four coset pieces (and twist them by Z^s); left and right translations by E shift the pieces (u + Z^c u').
    So D is brought to a normal form: the unique piece with 15 points in the coset of 1, then its translations
    fixed by minimising, then the least image under L."""

    def __init__(self, G, auts):
        self.G = G
        cnt = Counter()
        for (xi, yi, zi) in auts:
            cnt[(xi, yi, zi // 25)] += 1
        self.L = sorted(cnt)
        self.mult = set(cnt.values())
        self.tabs = []
        for (xi, yi, j) in self.L:
            a1, b1 = divmod(xi, 5)
            a2, b2 = divmod(yi, 5)
            tab = [5 * ((a * a1 + b * a2) % 5) + (a * b1 + b * b2) % 5 for a in range(5) for b in range(5)]
            self.tabs.append((tab, j))

    def rotate15(self, P):
        G = self.G
        ss = [c for c in range(4) if bin(P[c]).count("1") == 15]
        if len(ss) != 1:
            return None
        s = ss[0]
        return [G.maskmap(P[(c + s) % 4], G.Zp[(4 - s) % 4]) for c in range(4)]

    def tform(self, P):
        G = self.G
        transl = G.transl
        c0 = [(transl(P[0], p), p) for p in range(25)]
        m0 = min(c0)[0]
        c1 = [(transl(P[1], p), p) for p in range(25)]
        m1 = min(c1)[0]
        best = None
        for (v, p0) in c0:
            if v != m0:
                continue
            for (w, p1) in c1:
                if w != m1:
                    continue
                up = G.inv_zm1[G.sub[p1][p0]]
                u = G.sub[p0][up]
                s2 = G.add[u][G.Zp[2][up]]
                s3 = G.add[u][G.Zp[3][up]]
                key = (m0, m1, transl(P[2], s2), transl(P[3], s3))
                if best is None or key < best:
                    best = key
        return best

    def images(self, D):
        """The set of normal forms of the orbit under L (after rotating the 15-piece to the identity coset)."""
        G = self.G
        P = self.rotate15(pieces_of(D))
        out = set()
        for (tab, j) in self.tabs:
            Q = [0, 0, 0, 0]
            for c in range(4):
                Q[(j * c) % 4] = G.maskmap(P[c], tab)
            out.add(self.tform(Q))
        return out

    def canon(self, D):
        return min(self.images(D))


def key_to_set(key):
    return sorted(25 * c + p for c in range(4) for p in range(25) if key[c] >> p & 1)


def is_diffset(T, inv, D, v, k, lam):
    D = list(D)
    if len(set(D)) != k or len(D) != k:
        return False
    cnt = [0] * v
    for a in D:
        Ta = T[a]
        for b in D:
            cnt[Ta[inv[b]]] += 1
    return cnt[0] == k and all(cnt[g] == lam for g in range(1, v))


DIRS = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]


def line_type(B):
    """B: 10-subset of F_5^2 as a mask.  For each of the 6 directions, the counts n_u on the 5 parallel lines give
    m_t = sum_u n_u n_{u+t}.  |chi(B)|^2 = 5 on the 4 characters of that direction  <=>  (m0,m1,m2) = (24,19,19);
    = 5 phi^2 and 5 phi^-2 (phi the golden ratio) on two each  <=>  m0 = 26 and {m1, m2} = {21, 16}."""
    flat = 0
    for (a, b) in DIRS:
        n = [0] * 5
        for p in range(25):
            if B >> p & 1:
                n[(a * (p // 5) + b * (p % 5)) % 5] += 1
        m0 = sum(v * v for v in n)
        m1 = sum(n[u] * n[(u + 1) % 5] for u in range(5))
        m2 = sum(n[u] * n[(u + 2) % 5] for u in range(5))
        if (m0, m1, m2) == (24, 19, 19):
            flat += 1
        elif m0 == 26 and {m1, m2} == {21, 16}:
            pass
        else:
            return None
    return flat


def shape(cn, D):
    P = cn.rotate15(pieces_of(D))
    if P is None:
        return None
    sizes = tuple(bin(p).count("1") for p in P)
    types = []
    for c in range(4):
        B = ((1 << 25) - 1) ^ P[c] if sizes[c] == 15 else P[c]
        types.append(line_type(B))
    return sizes, types


def parse_sets(path, delta_add_identity=False):
    sets = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        name, toks = line.split(":", 1)
        D = [25 * int(t[2]) + 5 * int(t[0]) + int(t[1]) for t in toks.split()]
        if delta_add_identity and name.split()[-1].startswith("delta"):
            D.append(0)
        sets.append((name.strip(), sorted(set(D))))
    return sets



def aut_tables(G, auts):
    """phi as a permutation of the 100 elements: x^a y^b z^c -> x'^a y'^b z'^c."""
    T = G.T
    out = []
    for (xi, yi, zi) in auts:
        pw = []
        for h in (xi, yi, zi):
            p = [0]
            for _ in range(4):
                p.append(T[p[-1]][h])
            pw.append(p)
        out.append([T[T[pw[0][i % 25 // 5]][pw[1][i % 5]]][pw[2][i // 25]] for i in range(100)])
    return out


def count_maps(G, tabs, D, D2):
    """Number of pairs (g, phi) with g.phi(D) = D2, found without any normal form: for each phi, g is fixed
    by requiring that phi(d_i) goes to the first element of D2, for one of the 45 d_i."""
    T, inv = G.T, G.inv
    S2 = set(D2)
    first = D2[0]
    count = 0
    for tab in tabs:
        img = [tab[d] for d in D]
        for w in img:
            Tg = T[T[first][inv[w]]]
            for v in img:
                if Tg[v] not in S2:
                    break
            else:
                count += 1
    return count


def section_100():
    print("[1] the groups of order 100 (presentations, relations, automorphisms)  [%s]" % stamp())
    groups = {}
    for beta in (2, 3):
        G = G100(beta)
        ords = verify_group100(G)
        auts = automorphisms100(G, ords)
        cn = Canon(G, auts)
        expect = {2: 12000, 3: 800}[beta]
        print("    automorphisms: %d (all images of x, y, z checked), acting on E through %d pairs (A, j), each from %s "
              "automorphisms; holomorph of order %d" % (len(auts), len(cn.L), sorted(cn.mult), 100 * len(auts)))
        check(len(auts) == expect, "|Aut| = %d" % expect)
        check(cn.mult == {25}, "each (A,j) occurs 25 times")
        check(len(cn.L) * 25 == len(auts), "L size")
        groups[beta] = (G, auts, cn)
    return groups


def section_classes(groups):
    print("[2] the class representatives  [%s]" % stamp())
    # G/E = C4 and G' = E in both groups (z - 1 is invertible on E), so the four characters of C4 give |chi(D)|^2 = 25:
    pats = [a for a in itertools.product(range(26), repeat=4) if sum(a) == 45
            and (a[0] - a[2]) ** 2 + (a[1] - a[3]) ** 2 == 25 and (a[0] - a[1] + a[2] - a[3]) ** 2 == 25]
    rot = lambda a: min(tuple(a[(i + s) % 4] for i in range(4)) for s in range(4))
    print("  coset sizes of E allowed by the linear characters (sum 45, |chi(D)|^2 = 25): %d vectors, %d up to rotation: %s"
          % (len(pats), len(set(map(rot, pats))), sorted(set(map(rot, pats)))))
    check(len(pats) == 12 and sorted(set(map(rot, pats))) == [(8, 11, 12, 14), (8, 14, 12, 11), (10, 10, 10, 15)],
          "admissible coset sizes")
    result = {}
    rng = random.Random(20261206)
    for beta, fn, expect in ((2, "data/classes_100_11.txt", 16), (3, "data/classes_100_12.txt", 46)):
        G, auts, cn = groups[beta]
        sets = parse_sets(os.path.join(HERE, fn))
        print("  %s: %d listed sets (%s)" % (G.name.split(" (")[0], len(sets), fn))
        check(len(sets) == expect, "number of sets in " + fn)
        keys, stabs, shapes = [], [], Counter()
        total = 0
        for (name, D) in sets:
            ok = is_diffset(G.T, G.inv, D, 100, 45, 20)
            check(ok, "%s %s is a (100,45,20) difference set" % (fn, name))
            imgs = cn.images(D)
            keys.append(min(imgs))
            stab = len(cn.L) // len(imgs)
            check(len(cn.L) % len(imgs) == 0, "orbit size divides |L|")
            stabs.append(stab)
            total += 100 * len(auts) // stab
            sh = shape(cn, D)
            check(sh is not None and None not in sh[1] and sh[0] == (15, 10, 10, 10) and all(t == 3 for t in sh[1]),
                  "shape of %s" % name)
            shapes[sh[0]] += 1
        tabs = aut_tables(G, auts)
        brute = [count_maps(G, tabs, D, D) for (name, D) in sets]
        check(brute == stabs, "stabiliser orders by brute force over all of G x Aut(G) agree with the normal forms")
        bad_pairs = 0
        pairs = 0
        for i in range(len(sets)):
            for j in range(i + 1, len(sets)):
                if stabs[i] != stabs[j]:
                    continue  # equivalent sets have conjugate stabilisers, so equal orders
                pairs += 1
                if count_maps(G, tabs, sets[i][1], sets[j][1]):
                    bad_pairs += 1
        check(bad_pairs == 0, "no two listed sets are equivalent (brute force)")
        check(len(set(keys)) == len(keys), "pairwise inequivalent: " + fn)
        check(keys == sorted(keys), "classes listed in order of their normal form: " + fn)
        # the normal form is a function of the class: test it on random equivalent copies
        bad = 0
        for t in range(12):
            idx = rng.randrange(len(sets))
            name, D = sets[idx]
            g = rng.randrange(100)
            xi, yi, zi = rng.choice(auts)

            def pw(h, m):
                r = 0
                for _ in range(m):
                    r = G.T[r][h]
                return r

            img = sorted(set(G.T[g][G.T[G.T[pw(xi, d % 25 // 5)][pw(yi, d % 5)]][pw(zi, d // 25)]] for d in D))
            if cn.canon(img) != cn.canon(D):
                bad += 1
            # control for the brute-force counter: it must find exactly |Stab| maps from D to a copy of D
            if count_maps(G, tabs, D, img) != stabs[idx]:
                bad += 1
        check(bad == 0, "normal form invariant under random g.phi")
        print("    all %d are (100,45,20) difference sets" % len(sets))
        print("    shape: after left translation the cosets of E = <x,y> have %s points; in every piece (the complement "
              "for the 15-point piece) |chi|^2 is 5 on 4 characters of each of 3 of the 6 lines of characters and "
              "5phi^2, 5phi^-2 (phi: golden ratio) on two characters each of the other 3: %s sets of the %d"
              % ("15, 10, 10, 10", dict(shapes).get((15, 10, 10, 10), 0), len(sets)))
        print("    pairwise inequivalent, twice: (i) the %d normal forms are distinct; (ii) brute force over all %d pairs "
              "(g, phi) finds no map between any two of the %d pairs of sets with equal stabiliser order (sets with "
              "different stabiliser orders are inequivalent at once)" % (len(sets), 100 * len(auts), pairs))
        print("    stabiliser orders (of the %d-element holomorph) by normal form and by brute force, identical: %s"
              % (100 * len(auts), dict(sorted(Counter(stabs).items()))))
        print("    the %d classes contain %d difference sets in all (sum of holomorph order / stabiliser order)"
              % (len(sets), total))
        print("    control: for 12 random copies g.phi(D) the normal form is unchanged and the brute-force counter finds "
              "exactly |Stab| maps from D to the copy" if bad == 0 else "    control failed!")
        result[beta] = (sets, keys, stabs)
    return result


def section_jk(groups, result):
    print("[3] published sets (Jorgensen-Klin 2003, Table 8.2)  [%s]" % stamp())
    sets = parse_sets(os.path.join(HERE, "data/jorgensen_klin_table_8_2.txt"), delta_add_identity=True)
    where = {}
    for name, D in sets:
        beta = {"H3": 2, "H4": 3}[name.split()[0]]
        G, auts, cn = groups[beta]
        ok = is_diffset(G.T, G.inv, D, 100, 45, 20)
        check(ok, "JK " + name + " is a difference set")
        key = cn.canon(D)
        keys = result[beta][1]
        cls = keys.index(key) + 1 if key in keys else None
        check(cls is not None, "JK " + name + " lies in a listed class")
        where[name] = cls
        print("    %-14s %2d elements%s: (100,45,20) difference set in %s, class %s of %d" %
              (name, len(D), " (with the identity added)" if name.split()[-1].startswith("delta") else "",
               name.split()[0], cls, len(keys)))
    for h in ("H3", "H4"):
        cl = [v for k, v in where.items() if k.startswith(h)]
        check(len(set(cl)) == len(cl), "the four published sets in %s are pairwise inequivalent" % h)
        print("    in %s the four published sets lie in four different classes: %s" % (h, sorted(cl)))


# --------------------------------------------------------------------------------------------------------------
# Section 4: the four groups below order 100
# --------------------------------------------------------------------------------------------------------------
class Grp:
    def __init__(self, name, elems, mul, gens_orders):
        self.name = name
        self.elems = elems
        self.idx = {e: i for i, e in enumerate(elems)}
        n = len(elems)
        self.n = n
        self.T = [[self.idx[mul(a, b)] for b in elems] for a in elems]
        self.e = 0
        self.inv = [next(j for j in range(n) if self.T[i][j] == 0) for i in range(n)]
        self.gens_orders = gens_orders

    def order(self, g):
        m, r = 1, g
        while r != 0:
            r = self.T[r][g]
            m += 1
        return m

    def check_group(self):
        n, T = self.n, self.T
        check(all(T[0][i] == i == T[i][0] for i in range(n)), self.name + ": identity")
        ok = all(T[T[a][b]][c] == T[a][T[b][c]] for a in range(n) for b in range(n) for c in range(n))
        check(ok, self.name + ": associativity")
        return ok


def make_groups():
    out = {}
    # 70/1 = C7 x D10: (i, j, k) = a^i r^j s^k, a central, s r s = r^-1
    el = [(i, j, k) for i in range(7) for j in range(5) for k in range(2)]
    out["70/1"] = Grp("SmallGroup(70,1) = C7 x D10", el,
                      lambda p, q: ((p[0] + q[0]) % 7, (p[1] + (q[1] if p[2] == 0 else -q[1])) % 5, (p[2] + q[2]) % 2),
                      None)
    # 75/2 = (C5 x C5) : C3, z acts by [[0,4],[1,4]] (order 3, no non-zero fixed vector)
    def Zv(v, c):
        x, y = v
        for _ in range(c):
            x, y = (4 * y) % 5, (x + 4 * y) % 5
        return (x, y)
    el = [(x, y, c) for c in range(3) for x in range(5) for y in range(5)]
    def m75(p, q):
        zx, zy = Zv((q[0], q[1]), p[2])
        return ((p[0] + zx) % 5, (p[1] + zy) % 5, (p[2] + q[2]) % 3)
    out["75/2"] = Grp("SmallGroup(75,2) = (C5 x C5) : C3", el, m75, None)
    # 78/1 = C13 : C6 (z acts as x -> x^4, 4 of order 6 mod 13)
    el = [(i, c) for c in range(6) for i in range(13)]
    out["78/1"] = Grp("SmallGroup(78,1) = C13 : C6", el,
                      lambda p, q: ((p[0] + pow(4, p[1], 13) * q[0]) % 13, (p[1] + q[1]) % 6), None)
    # 78/2 = C2 x (C13 : C3) (z acts as x -> x^3, 3 of order 3 mod 13; t central)
    el = [(i, c, t) for t in range(2) for c in range(3) for i in range(13)]
    out["78/2"] = Grp("SmallGroup(78,2) = C2 x (C13 : C3)", el,
                      lambda p, q: ((p[0] + pow(3, p[1], 13) * q[0]) % 13, (p[1] + q[1]) % 3, (p[2] + q[2]) % 2), None)
    return out


def hom_extends(G, gens, imgs):
    """Does g_i -> imgs[i] extend to an automorphism?  Define phi on a spanning tree of the Cayley graph and test
    phi(h g_i) = phi(h) phi(g_i) for all h, i (then phi is a homomorphism); bijectivity is tested at the end."""
    T = G.T
    phi = {0: 0}
    queue = [0]
    for h in queue:
        for g, im in zip(gens, imgs):
            hg = T[h][g]
            if hg not in phi:
                phi[hg] = T[phi[h]][im]
                queue.append(hg)
    if len(phi) != G.n:
        return None
    for h in range(G.n):
        for g, im in zip(gens, imgs):
            if phi[T[h][g]] != T[phi[h]][im]:
                return None
    if len(set(phi.values())) != G.n:
        return None
    return phi


def automorphisms(G, gens):
    ords = [G.order(g) for g in gens]
    cands = [[h for h in range(G.n) if G.order(h) == o] for o in ords]
    out = []
    for imgs in itertools.product(*cands):
        phi = hom_extends(G, gens, imgs)
        if phi is not None:
            out.append(phi)
    return out


def quotient(G, qfun, qsize):
    """The quotient by the fibres of qfun; returns its multiplication table, checking that it is well defined."""
    tab = [[None] * qsize for _ in range(qsize)]
    for a in range(G.n):
        for b in range(G.n):
            i, j, v = qfun(a), qfun(b), qfun(G.T[a][b])
            if tab[i][j] is None:
                tab[i][j] = v
            elif tab[i][j] != v:
                return None
    return tab


def comps(total, length, cap):
    if length == 1:
        if 0 <= total <= cap:
            yield (total,)
        return
    for a in range(min(cap, total) + 1):
        for rest in comps(total - a, length - 1, cap):
            yield (a,) + rest


def identity_holds(Q, qinv, X, n, lamN):
    q = len(X)
    cnt = [0] * q
    for x in range(q):
        if X[x]:
            for y in range(q):
                if X[y]:
                    cnt[Q[x][qinv[y]]] += X[x] * X[y]
    return all(cnt[g] == (n + lamN if g == 0 else lamN) for g in range(q))


def images_direct(Q, qinv, n, lamN, k, N):
    q = len(Q)
    return [X for X in comps(k, q, N) if identity_holds(Q, qinv, X, n, lamN)]


def images_index2(Q, qinv, Q0, t, n, lamN, k, N):
    """X = R + S t on Q = Q0 u Q0 t.  The Q0-component of X X^-1 is AC(R) + AC(S) = n e + lamN Q0, and the sums
    s0 = sum R, s1 = sum S satisfy (s0 - s1)^2 = n (a character of order 2).  Join on AC, test the identity exactly."""
    q0 = len(Q0)
    pos = {g: i for i, g in enumerate(Q0)}
    r = isqrt(n)
    assert r * r == n
    def ac(R):
        a = [0] * q0
        for i, x in enumerate(Q0):
            if R[i]:
                for j, y in enumerate(Q0):
                    if R[j]:
                        a[pos[Q[x][qinv[y]]]] += R[i] * R[j]
        return tuple(a)
    e0 = pos[0]
    out = []
    for s0 in sorted({(k + r) // 2, (k - r) // 2}):
        s1 = k - s0
        index = defaultdict(list)
        for S in comps(s1, q0, N):
            index[ac(S)].append(S)
        for R in comps(s0, q0, N):
            a = ac(R)
            need = tuple((n if i == e0 else 0) + lamN - a[i] for i in range(q0))
            for S in index.get(need, []):
                X = [0] * len(Q)
                for i, g in enumerate(Q0):
                    X[g] = R[i]
                    X[Q[g][t]] = S[i]
                if identity_holds(Q, qinv, X, n, lamN):
                    out.append(tuple(X))
    return out


def classes_under(Q, qinv, sols, induced):
    """Orbits of image vectors under left translation by Q and the induced automorphisms."""
    q = len(Q)
    S = set(sols)
    seen, sizes = set(), []
    for X in sorted(S):
        if X in seen:
            continue
        orb = set()
        for psi in induced:
            Y0 = [0] * q
            for h in range(q):
                Y0[psi[h]] = X[h]
            for g in range(q):
                Y = [0] * q
                for h in range(q):
                    Y[Q[g][h]] = Y0[h]
                orb.add(tuple(Y))
        assert orb <= S
        seen |= orb
        sizes.append(len(orb))
    return sizes


def section_gaps():
    print("[4] the four groups below order 100 left open by DifSets  [%s]" % stamp())
    gs = make_groups()
    params = {"70/1": (70, 24, 8), "75/2": (75, 37, 18), "78/1": (78, 22, 6), "78/2": (78, 22, 6)}
    gens = {  # element indices of generators in each group
        "70/1": lambda G: [G.idx[(1, 0, 0)], G.idx[(0, 1, 0)], G.idx[(0, 0, 1)]],
        "75/2": lambda G: [G.idx[(1, 0, 0)], G.idx[(0, 1, 0)], G.idx[(0, 0, 1)]],
        "78/1": lambda G: [G.idx[(1, 0)], G.idx[(0, 1)]],
        "78/2": lambda G: [G.idx[(1, 0, 0)], G.idx[(0, 1, 0)], G.idx[(0, 0, 1)]],
    }
    # quotients: (label, qfun, size, N size, index-2 data or None)
    def q70_c5(G):  # G / <r> = C7 x C2: coordinates (a, s)
        return lambda g: G.elems[g][0] * 2 + G.elems[g][2], 14
    def q70_c7(G):  # G / <a> = D10: (r^j s^k) -> 2 j + k
        return lambda g: G.elems[g][1] * 2 + G.elems[g][2], 10
    results = {}
    for key in ("70/1", "75/2", "78/1", "78/2"):
        G = gs[key]
        v, k, lam = params[key]
        n = k - lam
        print("  %s" % G.name)
        G.check_group()
        ords = Counter(G.order(g) for g in range(G.n))
        check(G.n == v and k * (k - 1) == lam * (v - 1), "parameters " + key)
        print("    order %d, associative; element orders %s; (v,k,lambda) = %s, n = %d, k(k-1) = %d = lambda(v-1); "
              "complement (%d,%d,%d)" % (v, dict(sorted(ords.items())), params[key], n, k * (k - 1), v, v - k, v - 2 * k + lam))
        auts = automorphisms(G, gens[key](G))
        print("    |Aut| = %d (exhaustive over images of the generators)" % len(auts))
        results[key] = (G, auts, n, v, k, lam)
    # --- 75/2: quotient by E, C3
    G, auts, n, v, k, lam = results["75/2"]
    qf = lambda g: G.elems[g][2]
    Q = quotient(G, qf, 3); qinv = [(-i) % 3 for i in range(3)]
    def induced(G, auts, qf, qsize):
        out = set()
        for phi in auts:
            psi = [None] * qsize
            for g in range(G.n):
                i, j = qf(g), qf(phi[g])
                if psi[i] is None:
                    psi[i] = j
                else:
                    assert psi[i] == j
            out.add(tuple(psi))
        return sorted(out)
    ind = induced(G, auts, qf, 3)
    sols = images_direct(Q, qinv, n, 25 * lam, k, 25)
    cl_t = classes_under(Q, qinv, sols, [tuple(range(3))])
    cl_a = classes_under(Q, qinv, sols, ind)
    print("    75/2 on G/E = C3 (cosets of E = C5 x C5, entries 0..25): %d admissible images %s; %d class(es) under "
          "translation, %d under translation and the %d induced automorphism(s) of C3"
          % (len(sols), sorted(sols), len(cl_t), len(cl_a), len(ind)))
    check(len(sols) == 6 and len(cl_a) == 1, "75/2 images")
    # --- 78/1 and 78/2: quotient by <x>, C6
    for key, qf, qsize in (("78/1", lambda g: results["78/1"][0].elems[g][1], 6),
                           ("78/2", lambda g: results["78/2"][0].elems[g][1] * 2 + results["78/2"][0].elems[g][2], 6)):
        G, auts, n, v, k, lam = results[key]
        Q = quotient(G, qf, qsize)
        qinv = [next(j for j in range(qsize) if Q[i][j] == 0) for i in range(qsize)]
        ind = induced(G, auts, qf, qsize)
        sols = images_direct(Q, qinv, n, 13 * lam, k, 13)
        cl_t = classes_under(Q, qinv, sols, [tuple(range(qsize))])
        cl_a = classes_under(Q, qinv, sols, ind)
        reps = []
        seen = set()
        for X in sorted(sols):
            if X in seen:
                continue
            orb = set()
            for g in range(qsize):
                Y = [0] * qsize
                for h in range(qsize):
                    Y[Q[g][h]] = X[h]
                orb.add(tuple(Y))
            seen |= orb
            reps.append(X)
        print("    %s on G/<x> = C6 (cosets of C13, entries 0..13, positions in z-order): %d admissible images, %d class(es) "
              "under translation (representatives %s), %d with the %d induced automorphism(s)"
              % (key, len(sols), len(cl_t), reps, len(cl_a), len(ind)))
        check(len(cl_t) == 3 and len(ind) == 1, key + " images")
    # --- 70/1: C14 and D10
    G, auts, n, v, k, lam = results["70/1"]
    qf, qsize = q70_c5(G)
    Q = quotient(G, qf, qsize)
    qinv = [next(j for j in range(qsize) if Q[i][j] == 0) for i in range(qsize)]
    # index-2 subgroup: s-coordinate 0 -> positions 2a ; t = the element with a = 0, s = 1 -> position 1
    Q0 = [2 * a for a in range(7)]
    sols = images_index2(Q, qinv, Q0, 1, n, 5 * lam, k, 5)
    ind = induced(G, auts, qf, qsize)
    cl_t = classes_under(Q, qinv, sols, [tuple(range(qsize))])
    cl_a = classes_under(Q, qinv, sols, ind)
    print("    70/1 on G/<r> = C14 (cosets of C5, entries 0..5): %d admissible images; %d classes under translation; "
          "%d under translation and the %d induced automorphisms (multiplications of C7 by its units)"
          % (len(sols), len(cl_t), len(cl_a), len(ind)))
    check(len(sols) == 700 and len(cl_a) == 11, "70/1 on C14")
    print("      class sizes under translation and induced automorphisms: %s" % sorted(cl_a))
    qf, qsize = q70_c7(G)
    Q = quotient(G, qf, qsize)
    qinv = [next(j for j in range(qsize) if Q[i][j] == 0) for i in range(qsize)]
    Q0 = [2 * j for j in range(5)]
    sols = images_index2(Q, qinv, Q0, 1, n, 7 * lam, k, 7)
    ind = induced(G, auts, qf, qsize)
    cl_t = classes_under(Q, qinv, sols, [tuple(range(qsize))])
    cl_a = classes_under(Q, qinv, sols, ind)
    vals = Counter(tuple(sorted(X)) for X in sols)
    print("    70/1 on G/<a> = D10 (cosets of C7, entries 0..7): %d admissible images, all with sorted entries %s, i.e. "
          "X = 2 D10 + 4 g; %d class under translation; induced automorphism group of order %d"
          % (len(sols), list(vals), len(cl_t), len(ind)))
    check(len(sols) == 10 and len(cl_a) == 1 and list(vals) == [(2, 2, 2, 2, 2, 2, 2, 2, 2, 6)], "70/1 on D10")


def main():
    print("Checker for GSI-R-0022.  Python %s" % sys.version.split()[0])
    section0()
    groups = section_100()
    result = section_classes(groups)
    section_jk(groups, result)
    section_gaps()
    print("[5] conclusion  [%s]" % stamp())
    print("  verified here: the 62 listed sets and the 8 published sets are (100,45,20) difference sets; the 16 and the 46 "
          "listed classes are pairwise inequivalent; the groups, the automorphism groups and the images on quotients of "
          "the four groups below order 100 are as stated.")
    print("  NOT reproduced here: that no further class of (100,45,20) difference sets exists in the two groups, that "
          "none exists in the other two groups of order 100 treated, and that no image of the four groups below order 100 "
          "lifts to a difference set.")
    print("total %s, %s" % (stamp(), "ALL CHECKS PASSED" if not FAILS else "FAILED: %d" % len(FAILS)))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()

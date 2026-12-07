# Difference sets in small groups

Lean proofs, checker and data for [GSI-R-0022](https://generalised.si/research/difference-sets-groups-of-order-100):
the four non-abelian groups below order 100 that DifSets left open contain no difference set, and
(100, 45, 20) difference sets form exactly 16 and 46 classes in two groups of order 100 and none in
two others.

A (v, k, λ) difference set in a group G of order v is a k-subset D in which every non-identity
element is a quotient d₁d₂⁻¹, d₁, d₂ ∈ D, in exactly λ ways; two are equivalent if D′ = g·φ(D)
with g ∈ G and φ ∈ Aut(G), and complements are not identified. SmallGroup(70,1) = ℤ₇ × D₁₀ has no
(70, 24, 8) difference set, SmallGroup(75,2) = (ℤ₅ × ℤ₅) ⋊ ℤ₃ no (75, 37, 18), and
SmallGroup(78,1) = ℤ₁₃ ⋊ ℤ₆ and SmallGroup(78,2) = ℤ₂ × (ℤ₁₃ ⋊ ℤ₃) no (78, 22, 6).
SmallGroup(100,3) and (100,10) have no (100, 45, 20) difference set, SmallGroup(100,11) has exactly
16 classes and SmallGroup(100,12) exactly 46. GSI's discovery engine decided all eight cases.

| Path | What it checks | Command | Time |
|---|---|---|---|
| `lean/` | the 62 class representatives and the eight sets of Jørgensen and Klin in Lean 4: the group laws of (ℤ/n)² ⋊ ℤ/m; each set a (100, 45, 20) difference set; no two representatives equivalent; the class of each set of Jørgensen and Klin | `lake build` | 1 min |
| `checks/gsi-r-0022/check.py` | the digests; the groups of order 100, 100, 70, 75, 78 and 78 from presentations, with their automorphism groups; the 62 listed sets as difference sets, their pairwise inequivalence, twice, and their stabilisers; the eight sets of Table 8.2 of Jørgensen and Klin; every admissible image on the quotients of the four small groups | `python3 check.py` | 9 s |

## The Lean proofs

```lean
theorem classes11 (i : Nat) (hi : i < 16) : IsDS H₃ 100 45 20 (cls11 i)
theorem classes12 (i : Nat) (hi : i < 46) : IsDS H₄ 100 45 20 (cls12 i)

theorem classes11_inequivalent (i j : Nat) (hi : i < 16) (hj : j < 16) (hij : i ≠ j) :
    ¬ Equivalent H₃ (cls11 i) (cls11 j)
theorem classes12_inequivalent (i j : Nat) (hi : i < 46) (hj : j < 46) (hij : i ≠ j) :
    ¬ Equivalent H₄ (cls12 i) (cls12 j)

theorem jk3_classes (i : Nat) (hi : i < 4) : Equivalent H₃ (cls11 (jk3Class i)) (jk3 i)
theorem jk4_classes (i : Nat) (hi : i < 4) : Equivalent H₄ (cls12 (jk4Class i)) (jk4 i)
```

`H₃` and `H₄` are (ℤ/5)² ⋊ ℤ/4 with z x z⁻¹ = x² and z y z⁻¹ = y², resp. y³; `cls11 i` and
`cls12 i` are the representatives of the data files, counted from 0; `jk3 i` and `jk4 i` are the
sets of Jørgensen and Klin. `IsDS` and `Equivalent` (E = g φ(D) with φ an automorphism) are the
definitions above, stated in [`Basic.lean`](lean/DifferenceSets/Basic.lean). The sets of Jørgensen
and Klin are also proved to be difference sets and pairwise inequivalent in each group. The proofs
are described in [`docs/proofs.md`](docs/proofs.md).

| File | Content |
|---|---|
| `Basic.lean` | the groups (ℤ/n)² ⋊ ℤ/m and their group laws; difference sets, automorphisms, equivalence |
| `Check.lean` | a Boolean test the kernel evaluates, with a proof that it implies `IsDS` |
| `Profile.lean` | an invariant of equivalence and its proof; its computation |
| `Maps.lean` | automorphisms given by the images of x, y, z, and a test for E = g φ(D) |
| `Groups.lean` | H₃ and H₄; their relations and normal form |
| `Classes11.lean`, `Classes12.lean` | the 16 and the 46 classes |
| `JorgensenKlin.lean` | the eight sets of Table 8.2 |
| `Data.lean` | the sets, profiles and equivalences, written by `lean/scripts/data.py` |

The proofs use core Lean 4.35.0 and nothing else: no Mathlib, no `sorry`, no `native_decide`. The
checks of the sets are run by the kernel with `decide +kernel`. Every main theorem depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`; `lake build` prints the list for each.

## The checker

`check.py` needs only the Python 3 standard library and exits with status 0 if every check passes.
It reads `data/classes_100_11.txt` (one representative of each of the 16 classes in
SmallGroup(100,11)), `data/classes_100_12.txt` (the 46 in SmallGroup(100,12)) and
`data/jorgensen_klin_table_8_2.txt` (the eight sets of Table 8.2). The output is in `check.out`.
Run the command in the folder of the file. The time is wall-clock on one macOS machine with
Python 3.15.0.

## Not covered

- That the exhaustive computations are free of error. The files verify the sets and the images, not
  the absence of further classes, of difference sets in SmallGroup(100,3) and (100,10), or of lifts
  in the four small groups. These are computations of GSI's discovery engine that are not published;
  separately written verifiers agree. No one outside the lab has reviewed them. The Lean proofs
  cover the 62 representatives and the eight sets of Jørgensen and Klin only.
- That the groups H₃ and H₄ built by `check.py` and by the Lean proofs are SmallGroup(100,11) and
  (100,12) is stated by Jørgensen and Klin. The ids of the four small groups and of (100,3) and (100,10) rest on GAP's
  `IdGroup` as run in the lab, which `check.py` cannot repeat.
- The work of Iiams, Liebler, McFarland, AbuGhneim, Smith, Vučičić and Golemac was read only as
  cited in other papers or by abstract. No set of theirs was compared with the classes here, except
  the eight of Jørgensen and Klin.
- No earlier decision of the four groups and no earlier count of classes at order 100 was found
  (searches of 6 December 2026). The cases of Remark 4.4 of Schmidt with p ≥ 13 stay open.
- The 22 abelian groups of order below 100 for which DifSets has no result are not treated.
- The discovery engine that found these results is not published.

## Citation

Kishan Kumar, The four DifSets gaps below order 100 and the (100, 45, 20) difference sets in the groups of order 100, GSI-R-0022, https://generalised.si/research/difference-sets-groups-of-order-100, 2026.

## License

Apache License 2.0.

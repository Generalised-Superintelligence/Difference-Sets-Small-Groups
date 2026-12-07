# Difference sets in small groups

Checker and data for [GSI-R-0022](https://generalised.si/research/difference-sets-groups-of-order-100):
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
| `checks/gsi-r-0022/check.py` | the digests; the groups of order 100, 100, 70, 75, 78 and 78 from presentations, with their automorphism groups; the 62 listed sets as difference sets, their pairwise inequivalence, twice, and their stabilisers; the eight sets of Table 8.2 of Jørgensen and Klin; every admissible image on the quotients of the four small groups | `python3 check.py` | 6.5 s |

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
  separately written verifiers agree. No one outside the lab has reviewed them.
- That the groups H₃ and H₄ built by `check.py` are SmallGroup(100,11) and (100,12) is stated by
  Jørgensen and Klin. The ids of the four small groups and of (100,3) and (100,10) rest on GAP's
  `IdGroup` as run in the lab, which `check.py` cannot repeat.
- The work of Iiams, Liebler, McFarland, AbuGhneim, Smith, Vučičić and Golemac was read only as
  cited in other papers or by abstract. No set of theirs was compared with the classes here, except
  the eight of Jørgensen and Klin.
- No earlier decision of the four groups and no earlier count of classes at order 100 was found
  (searches of 6 December 2026). The cases of Remark 4.4 of Schmidt with p ≥ 13 stay open.
- The 22 abelian groups of order below 100 for which DifSets has no result are not treated.
- The discovery engine that found these results is not published.
- Lean 4 proofs are in preparation.

## Citation

Kishan Kumar, The four DifSets gaps below order 100 and the (100, 45, 20) difference sets in the groups of order 100, GSI-R-0022, https://generalised.si/research/difference-sets-groups-of-order-100, 2026.

## License

Apache License 2.0.

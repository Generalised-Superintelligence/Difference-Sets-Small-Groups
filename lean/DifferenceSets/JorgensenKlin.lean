import DifferenceSets.Classes11
import DifferenceSets.Classes12

/-!
# The sets of Jørgensen and Klin

Table 8.2 of Jørgensen and Klin lists four sets in each of `H₃` and `H₄`. The sets δ have 44
elements; `δ ∪ {e}` is meant, and `jk3`, `jk4` include the identity. Each set is a
`(100, 45, 20)` difference set and is equivalent to one of the representatives: in `H₃`
`γ₁, δ₁, γ₃, δ₃` lie in classes 3, 9, 4 and 10, and in `H₄` `γ₁′, δ₁′, γ₂, δ₂` lie in classes 24,
18, 5 and 38. Each equivalence is given by an element `g` and the images of `x`, `y`, `z` under an
automorphism. The four sets in each group are pairwise inequivalent.
-/

namespace DifferenceSets

open Semidirect

/-! ## `H₃` -/

set_option maxHeartbeats 4000000 in
theorem jk3_check (i : Nat) (hi : i < 4) : dsB H₃ 100 45 20 (jk3 i) = true ∧
    equivB H₃ (cls11 (jk3Class i)) (jk3 i) (jk3Witness i) = true := by
  iterate 4 (rcases i with _ | i; · decide +kernel)
  omega

/-- The classes of `γ₁, δ₁, γ₃, δ₃`, counted from 0: classes 3, 9, 4 and 10. -/
theorem jk3Class_eq : (List.range 4).map jk3Class = [2, 8, 3, 9] := by decide

theorem jk3Class_lt : ∀ i, i < 4 → jk3Class i < 16 := by decide

theorem jk3Class_inj : ∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → jk3Class i ≠ jk3Class j := by decide

/-- Each of the four sets in `H₃` is a `(100, 45, 20)` difference set. -/
theorem jk3_isDS (i : Nat) (hi : i < 4) : IsDS H₃ 100 45 20 (jk3 i) :=
  isDS_of H₃_group (jk3_check i hi).1

/-- Each of the four sets in `H₃` is equivalent to the representative of its class. -/
theorem jk3_classes (i : Nat) (hi : i < 4) : Equivalent H₃ (cls11 (jk3Class i)) (jk3 i) :=
  equivalent_of H₃_group (jk3_check i hi).2

theorem jk3_profile (i : Nat) (hi : i < 4) (r : Nat) :
    profile H₃ (jk3 i) r = (prof11 (jk3Class i)).getD r 0 := by
  have hc := jk3Class_lt i hi
  rw [profile_eq H₃_group (classes11 _ hc).subset (classes11 _ hc).nodup (jk3_isDS i hi).subset
    (jk3_isDS i hi).nodup (jk3_classes i hi), profile11 _ hc]

/-- No two of the four sets in `H₃` are equivalent. -/
theorem jk3_inequivalent (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    ¬ Equivalent H₃ (jk3 i) (jk3 j) := by
  obtain ⟨r, -, hr⟩ := prof11_distinct _ (jk3Class_lt i hi) _ (jk3Class_lt j hj)
    (jk3Class_inj i hi j hj hij)
  refine not_equivalent H₃_group (jk3_isDS i hi).subset (jk3_isDS i hi).nodup
    (jk3_isDS j hj).subset (jk3_isDS j hj).nodup (r := r) ?_
  rw [jk3_profile i hi, jk3_profile j hj]
  exact Ne.symm hr

/-! ## `H₄` -/

set_option maxHeartbeats 4000000 in
theorem jk4_check (i : Nat) (hi : i < 4) : dsB H₄ 100 45 20 (jk4 i) = true ∧
    equivB H₄ (cls12 (jk4Class i)) (jk4 i) (jk4Witness i) = true := by
  iterate 4 (rcases i with _ | i; · decide +kernel)
  omega

/-- The classes of `γ₁′, δ₁′, γ₂, δ₂`, counted from 0: classes 24, 18, 5 and 38. -/
theorem jk4Class_eq : (List.range 4).map jk4Class = [23, 17, 4, 37] := by decide

theorem jk4Class_lt : ∀ i, i < 4 → jk4Class i < 46 := by decide

theorem jk4Class_inj : ∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → jk4Class i ≠ jk4Class j := by decide

/-- Each of the four sets in `H₄` is a `(100, 45, 20)` difference set. -/
theorem jk4_isDS (i : Nat) (hi : i < 4) : IsDS H₄ 100 45 20 (jk4 i) :=
  isDS_of H₄_group (jk4_check i hi).1

/-- Each of the four sets in `H₄` is equivalent to the representative of its class. -/
theorem jk4_classes (i : Nat) (hi : i < 4) : Equivalent H₄ (cls12 (jk4Class i)) (jk4 i) :=
  equivalent_of H₄_group (jk4_check i hi).2

theorem jk4_profile (i : Nat) (hi : i < 4) (r : Nat) :
    profile H₄ (jk4 i) r = (prof12 (jk4Class i)).getD r 0 := by
  have hc := jk4Class_lt i hi
  rw [profile_eq H₄_group (classes12 _ hc).subset (classes12 _ hc).nodup (jk4_isDS i hi).subset
    (jk4_isDS i hi).nodup (jk4_classes i hi), profile12 _ hc]

/-- No two of the four sets in `H₄` are equivalent. -/
theorem jk4_inequivalent (i j : Nat) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
    ¬ Equivalent H₄ (jk4 i) (jk4 j) := by
  obtain ⟨r, -, hr⟩ := prof12_distinct _ (jk4Class_lt i hi) _ (jk4Class_lt j hj)
    (jk4Class_inj i hi j hj hij)
  refine not_equivalent H₄_group (jk4_isDS i hi).subset (jk4_isDS i hi).nodup
    (jk4_isDS j hj).subset (jk4_isDS j hj).nodup (r := r) ?_
  rw [jk4_profile i hi, jk4_profile j hj]
  exact Ne.symm hr

end DifferenceSets

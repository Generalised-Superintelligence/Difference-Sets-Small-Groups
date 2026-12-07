import DifferenceSets.Groups
import DifferenceSets.Profile
import DifferenceSets.Data

/-!
# The 46 classes in `H₄`

`cls12 i` is the representative of class `i + 1` in `checks/gsi-r-0022/data/classes_100_12.txt`.
Each is a `(100, 45, 20)` difference set, and their profiles are pairwise different, so no two are
equivalent.
-/

namespace DifferenceSets

open Semidirect

set_option maxHeartbeats 4000000 in
theorem ds12_check (i : Nat) (hi : i < 46) : dsB H₄ 100 45 20 (cls12 i) = true := by
  iterate 46 (rcases i with _ | i; · decide +kernel)
  omega

/-- Each of the 46 representatives is a `(100, 45, 20)` difference set in `H₄`. -/
theorem classes12 (i : Nat) (hi : i < 46) : IsDS H₄ 100 45 20 (cls12 i) :=
  isDS_of H₄_group (ds12_check i hi)

set_option maxHeartbeats 4000000 in
theorem profile12_check (i : Nat) (hi : i < 46) : profileB H₄ (cls12 i) (prof12 i) = true := by
  iterate 46 (rcases i with _ | i; · decide +kernel)
  omega

theorem profile12 (i : Nat) (hi : i < 46) (r : Nat) :
    profile H₄ (cls12 i) r = (prof12 i).getD r 0 :=
  profile_of H₄_group (classes12 i hi).subset (profile12_check i hi) r

theorem prof12_distinct : ∀ i, i < 46 → ∀ j, j < 46 → i ≠ j →
    ∃ r, r < 46 ∧ (prof12 i).getD r 0 ≠ (prof12 j).getD r 0 := by
  decide +kernel

/-- No two of the 46 representatives are equivalent. -/
theorem classes12_inequivalent (i j : Nat) (hi : i < 46) (hj : j < 46) (hij : i ≠ j) :
    ¬ Equivalent H₄ (cls12 i) (cls12 j) := by
  obtain ⟨r, -, hr⟩ := prof12_distinct i hi j hj hij
  refine not_equivalent H₄_group (classes12 i hi).subset (classes12 i hi).nodup
    (classes12 j hj).subset (classes12 j hj).nodup (r := r) ?_
  rw [profile12 i hi, profile12 j hj]
  exact Ne.symm hr

end DifferenceSets

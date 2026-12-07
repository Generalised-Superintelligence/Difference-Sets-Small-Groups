import DifferenceSets.Groups
import DifferenceSets.Profile
import DifferenceSets.Data

/-!
# The 16 classes in `H₃`

`cls11 i` is the representative of class `i + 1` in `checks/gsi-r-0022/data/classes_100_11.txt`.
Each is a `(100, 45, 20)` difference set, and their profiles are pairwise different, so no two are
equivalent.
-/

namespace DifferenceSets

open Semidirect

set_option maxHeartbeats 4000000 in
theorem ds11_check (i : Nat) (hi : i < 16) : dsB H₃ 100 45 20 (cls11 i) = true := by
  iterate 16 (rcases i with _ | i; · decide +kernel)
  omega

/-- Each of the 16 representatives is a `(100, 45, 20)` difference set in `H₃`. -/
theorem classes11 (i : Nat) (hi : i < 16) : IsDS H₃ 100 45 20 (cls11 i) :=
  isDS_of H₃_group (ds11_check i hi)

set_option maxHeartbeats 4000000 in
theorem profile11_check (i : Nat) (hi : i < 16) : profileB H₃ (cls11 i) (prof11 i) = true := by
  iterate 16 (rcases i with _ | i; · decide +kernel)
  omega

theorem profile11 (i : Nat) (hi : i < 16) (r : Nat) :
    profile H₃ (cls11 i) r = (prof11 i).getD r 0 :=
  profile_of H₃_group (classes11 i hi).subset (profile11_check i hi) r

theorem prof11_distinct : ∀ i, i < 16 → ∀ j, j < 16 → i ≠ j →
    ∃ r, r < 46 ∧ (prof11 i).getD r 0 ≠ (prof11 j).getD r 0 := by
  decide +kernel

/-- No two of the 16 representatives are equivalent. -/
theorem classes11_inequivalent (i j : Nat) (hi : i < 16) (hj : j < 16) (hij : i ≠ j) :
    ¬ Equivalent H₃ (cls11 i) (cls11 j) := by
  obtain ⟨r, -, hr⟩ := prof11_distinct i hi j hj hij
  refine not_equivalent H₃_group (classes11 i hi).subset (classes11 i hi).nodup
    (classes11 j hj).subset (classes11 j hj).nodup (r := r) ?_
  rw [profile11 i hi, profile11 j hj]
  exact Ne.symm hr

end DifferenceSets

import DifferenceSets.Maps

/-!
# The groups `H₃` and `H₄` of order 100

Both are `(ℤ/5)² ⋊ ℤ/4` with `z x z⁻¹ = x²`. In `H₃` also `z y z⁻¹ = y²`, so `z` acts on
`⟨x, y⟩ ≅ (ℤ/5)²` as the scalar 2; in `H₄`, `z y z⁻¹ = y³`, so `z` acts as `diag(2, 3)`. The
names are those of Jørgensen and Klin.
-/

namespace DifferenceSets

open Semidirect

/-- `H₃ = ⟨x, y, z | x⁵ = y⁵ = z⁴ = 1, xy = yx, z x z⁻¹ = x², z y z⁻¹ = y²⟩`. -/
def H₃ : Semidirect := ⟨5, 4, 2, 2⟩

/-- `H₄ = ⟨x, y, z | x⁵ = y⁵ = z⁴ = 1, xy = yx, z x z⁻¹ = x², z y z⁻¹ = y³⟩`. -/
def H₄ : Semidirect := ⟨5, 4, 2, 3⟩

theorem H₃_group : H₃.IsGroup := ⟨by decide, by decide, by decide, by decide⟩

theorem H₄_group : H₄.IsGroup := ⟨by decide, by decide, by decide, by decide⟩

/-- The defining relations hold in `H₃`. -/
theorem H₃_relations : H₃.pow gx 5 = one ∧ H₃.pow gy 5 = one ∧ H₃.pow gz 4 = one ∧
    H₃.mul gx gy = H₃.mul gy gx ∧ H₃.mul (H₃.mul gz gx) (H₃.inv gz) = H₃.pow gx 2 ∧
    H₃.mul (H₃.mul gz gy) (H₃.inv gz) = H₃.pow gy 2 := by
  decide +kernel

/-- The defining relations hold in `H₄`. -/
theorem H₄_relations : H₄.pow gx 5 = one ∧ H₄.pow gy 5 = one ∧ H₄.pow gz 4 = one ∧
    H₄.mul gx gy = H₄.mul gy gx ∧ H₄.mul (H₄.mul gz gx) (H₄.inv gz) = H₄.pow gx 2 ∧
    H₄.mul (H₄.mul gz gy) (H₄.inv gz) = H₄.pow gy 3 := by
  decide +kernel

theorem H₃_normal_form' : ∀ v ∈ H₃.elems, H₃.hom gx gy gz v = v := by decide +kernel

theorem H₄_normal_form' : ∀ v ∈ H₄.elems, H₄.hom gx gy gz v = v := by decide +kernel

/-- The triple `(a, b, c)` is the product `x^a y^b z^c` in `H₃`. -/
theorem H₃_normal_form {v : Triple} (hv : H₃.Elem v) : H₃.hom gx gy gz v = v :=
  H₃_normal_form' v (mem_elems.mpr hv)

/-- The triple `(a, b, c)` is the product `x^a y^b z^c` in `H₄`. -/
theorem H₄_normal_form {v : Triple} (hv : H₄.Elem v) : H₄.hom gx gy gz v = v :=
  H₄_normal_form' v (mem_elems.mpr hv)

end DifferenceSets

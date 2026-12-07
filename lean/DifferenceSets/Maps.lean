import DifferenceSets.Check

/-!
# Automorphisms given by the images of the generators

For `X, Y, Z ∈ G`, `hom X Y Z` is the map `x^a y^b z^c ↦ X^a Y^b Z^c`. It preserves products as
soon as `φ(u s) = φ(u) φ(s)` for every `u ∈ G` and each generator `s ∈ {x, y, z}`, since every
element is a product of generators [`map_mul_of_gens`]. The test `autB` checks this, that `φ` maps
`G` into itself, and that it is injective and surjective; `isAut_of` proves that it implies
`IsAut`. The test `equivB` adds an element `g` and checks `E = g φ(D)` [`equivalent_of`].
-/

namespace DifferenceSets

open Semidirect

namespace Semidirect

variable (G : Semidirect)

/-- `u^k`. -/
def pow (u : Triple) : Nat → Triple
  | 0 => one
  | k + 1 => G.mul (pow u k) u

/-- The map `x^a y^b z^c ↦ X^a Y^b Z^c`. -/
def hom (X Y Z : Triple) (v : Triple) : Triple :=
  G.mul (G.mul (G.pow X v.1) (G.pow Y v.2.1)) (G.pow Z v.2.2)

variable {G}

/-- Every element other than `e` is `w x`, `w y` or `w z` for an element `w` with a smaller sum
`a + b + c` of exponents. -/
theorem decomp (hG : G.IsGroup) {v : Triple} (hv : G.Elem v) (hne : v ≠ one) :
    ∃ w s, G.Elem w ∧ (s = gx ∨ s = gy ∨ s = gz) ∧ G.mul w s = v ∧
      w.1 + w.2.1 + w.2.2 < v.1 + v.2.1 + v.2.2 := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨ha, hb, hc⟩ := hv
  simp only at ha hb hc ⊢
  have hn := hG.n_pos
  have hm := hG.m_pos
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact absurd rfl hne
      · refine ⟨(a - 1, 0, 0), gx, ⟨by simp; omega, hn, hm⟩, by simp, ?_, by simp; omega⟩
        simp only [mul, gx, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
          Nat.zero_mod, Nat.sub_add_cancel ha0, Nat.mod_eq_of_lt ha]
    · refine ⟨(a, b - 1, 0), gy, ⟨ha, by simp; omega, hm⟩, by simp, ?_, by simp; omega⟩
      simp only [mul, gy, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        Nat.zero_mod, Nat.sub_add_cancel hb0, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · refine ⟨(a, b, c - 1), gz, ⟨ha, hb, by simp; omega⟩, by simp, ?_, by simp; omega⟩
    simp only [mul, gz, Nat.mul_zero, Nat.add_zero, Nat.sub_add_cancel hc0, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

/-- A map that sends `e` to `e` and `G` into `G`, and satisfies `φ(u s) = φ(u) φ(s)` for every
`u ∈ G` and every generator `s`, preserves all products. -/
theorem map_mul_of_gens (hG : G.IsGroup) {φ : Triple → Triple}
    (helem : ∀ u, G.Elem u → G.Elem (φ u)) (hone : φ one = one)
    (hgen : ∀ s, (s = gx ∨ s = gy ∨ s = gz) → ∀ u, G.Elem u → φ (G.mul u s) = G.mul (φ u) (φ s)) :
    ∀ u v, G.Elem u → G.Elem v → φ (G.mul u v) = G.mul (φ u) (φ v) := by
  suffices H : ∀ N v, v.1 + v.2.1 + v.2.2 < N → G.Elem v → ∀ u, G.Elem u →
      φ (G.mul u v) = G.mul (φ u) (φ v) from
    fun u v hu hv => H _ v (Nat.lt_succ_self _) hv u hu
  intro N
  induction N with
  | zero => intro v h; omega
  | succ N ih =>
    intro v hw hv u hu
    by_cases h1 : v = one
    · subst h1
      rw [hone, mul_one hu, mul_one (helem u hu)]
    · obtain ⟨w, s, hw', hs, rfl, hlt⟩ := decomp hG hv h1
      rw [← mul_assoc hG, hgen s hs _ (mul_elem hG u w), ih w (by omega) hw' u hu, mul_assoc hG,
        ← hgen s hs w hw']

/-- `hom X Y Z` is an automorphism of `G`. Checked: it maps `G` into `G` and `e` to `e`, it
satisfies `φ(u s) = φ(u) φ(s)` for `u ∈ G` and `s = x, y, z`, the images of the elements of `G`
are distinct, and every index of an element is the index of an image. -/
def autB (G : Semidirect) (X Y Z : Triple) : Bool :=
  G.elems.all (fun u => decide (G.Elem (G.hom X Y Z u))) && decide (G.hom X Y Z one = one) &&
    G.elems.all (fun u => decide (G.hom X Y Z (G.mul u gx) =
      G.mul (G.hom X Y Z u) (G.hom X Y Z gx))) &&
    G.elems.all (fun u => decide (G.hom X Y Z (G.mul u gy) =
      G.mul (G.hom X Y Z u) (G.hom X Y Z gy))) &&
    G.elems.all (fun u => decide (G.hom X Y Z (G.mul u gz) =
      G.mul (G.hom X Y Z u) (G.hom X Y Z gz))) &&
    nodupB (G.elems.map (G.hom X Y Z)) &&
    allBelow (G.n * G.n * G.m) fun i =>
      (mask (G.elems.map fun u => G.idx (G.hom X Y Z u))).testBit i

theorem isAut_of (hG : G.IsGroup) {X Y Z : Triple} (h : autB G X Y Z = true) :
    IsAut G (G.hom X Y Z) := by
  simp only [autB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨helem, hone⟩, hx⟩, hy⟩, hz⟩, hnd⟩, hsurj⟩ := h
  have helem' : ∀ u, G.Elem u → G.Elem (G.hom X Y Z u) := fun u hu => helem u (mem_elems.mpr hu)
  refine ⟨helem', map_mul_of_gens hG helem' hone ?_, ?_, ?_⟩
  · rintro s (rfl | rfl | rfl) u hu
    · exact hx u (mem_elems.mpr hu)
    · exact hy u (mem_elems.mpr hu)
    · exact hz u (mem_elems.mpr hu)
  · intro u v hu hv e
    exact inj_of_nodup_map (nodup_of hnd) (mem_elems.mpr hu) (mem_elems.mpr hv) e
  · intro y hy
    have := of_allBelow hsurj (G.idx y) (idx_lt hy)
    rw [testBit_mask, decide_eq_true_eq, List.mem_map] at this
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, mem_elems.mp hu, idx_inj (helem' u (mem_elems.mp hu)) hy e⟩

end Semidirect

open Semidirect

/-- `E = g φ(D)` for the element `g` and the automorphism `φ` of the witness `w`. -/
def equivB (G : Semidirect) (D E : List Triple) (w : Witness) : Bool :=
  decide (G.Elem w.g) && autB G w.X w.Y w.Z &&
    D.all (fun d => decide (G.mul w.g (G.hom w.X w.Y w.Z d) ∈ E)) &&
    E.all fun e => D.any fun d => decide (G.mul w.g (G.hom w.X w.Y w.Z d) = e)

theorem equivalent_of {G : Semidirect} (hG : G.IsGroup) {D E : List Triple} {w : Witness}
    (h : equivB G D E w = true) : Equivalent G D E := by
  simp only [equivB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, haut⟩, h1⟩, h2⟩ := h
  refine ⟨w.g, G.hom w.X w.Y w.Z, hg, isAut_of hG haut, fun x _ => ⟨fun hx => h2 x hx, ?_⟩⟩
  rintro ⟨d, hd, rfl⟩
  exact h1 d hd

end DifferenceSets

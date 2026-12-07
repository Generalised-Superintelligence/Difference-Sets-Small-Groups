import DifferenceSets.Check

/-!
# An invariant of equivalence

For `a ∈ G` let `t_D(a)` be the number of `d ∈ D` with `a d ∈ D` and `a² d ∈ D`, and let the
profile of `D` count, for each `r`, the elements `a` with `t_D(a) = r`. If `E = g φ(D)`, then
`t_E(g φ(a) g⁻¹) = t_D(a)`, and `a ↦ g φ(a) g⁻¹` permutes `G`; so equivalent sets have the same
profile [`profile_eq`]. Two sets with different profiles are therefore inequivalent.

The kernel computes a profile in one pass over `G`, with membership read from a bit mask
[`profileB`, `profile_of`].
-/

namespace DifferenceSets

open Semidirect

/-- `t_D(a)`: the number of `d ∈ D` with `a d ∈ D` and `a (a d) ∈ D`. -/
def tri (G : Semidirect) (D : List Triple) (a : Triple) : Nat :=
  D.countP fun d => decide (G.mul a d ∈ D) && decide (G.mul a (G.mul a d) ∈ D)

/-- The number of `a ∈ G` with `t_D(a) = r`. -/
def profile (G : Semidirect) (D : List Triple) (r : Nat) : Nat :=
  (G.elems.map (tri G D)).count r

/-- **Invariance.** Equivalent sets have the same profile. -/
theorem profile_eq {G : Semidirect} (hG : G.IsGroup) {D E : List Triple}
    (hD : ∀ x ∈ D, G.Elem x) (hDn : D.Nodup) (hE : ∀ x ∈ E, G.Elem x) (hEn : E.Nodup)
    (h : Equivalent G D E) (r : Nat) : profile G E r = profile G D r := by
  obtain ⟨g, φ, hg, hφ, hDE⟩ := h
  -- `χ(d) = g φ(d)` is injective on `G`, and `χ(x) ∈ E` exactly when `x ∈ D`
  have hinj : ∀ x y, G.Elem x → G.Elem y → G.mul g (φ x) = G.mul g (φ y) → x = y :=
    fun x y hx hy e => hφ.inj x y hx hy (mul_left_cancel hG hg (hφ.elem x hx) (hφ.elem y hy) e)
  have hmem : ∀ x, G.Elem x → (G.mul g (φ x) ∈ E ↔ x ∈ D) := by
    intro x hx
    rw [hDE _ (mul_elem hG _ _)]
    constructor
    · rintro ⟨d, hd, e⟩
      rwa [← hinj d x (hD d hd) hx e]
    · intro h
      exact ⟨x, h, rfl⟩
  have hperm : E.Perm (D.map fun d => G.mul g (φ d)) := by
    rw [List.perm_ext_iff_of_nodup hEn
      (nodup_map hDn fun x hx y hy => hinj x y (hD x hx) (hD y hy))]
    intro x
    rw [List.mem_map]
    constructor
    · intro hx
      exact (hDE x (hE x hx)).mp hx
    · rintro ⟨d, hd, rfl⟩
      exact (hDE _ (mul_elem hG _ _)).mpr ⟨d, hd, rfl⟩
  -- `ψ(b) = g φ(b) g⁻¹` satisfies `ψ(b) χ(x) = χ(b x)`
  have hψ : ∀ b x, G.Elem b → G.Elem x →
      G.mul (G.mul (G.mul g (φ b)) (G.inv g)) (G.mul g (φ x)) = G.mul g (φ (G.mul b x)) := by
    intro b x hb hx
    rw [hφ.map_mul b x hb hx, mul_assoc hG, ← mul_assoc hG (G.inv g), inv_mul hG hg,
      one_mul (hφ.elem x hx), mul_assoc hG]
  have htri : ∀ b, G.Elem b → tri G E (G.mul (G.mul g (φ b)) (G.inv g)) = tri G D b := by
    intro b hb
    unfold tri
    rw [hperm.countP_eq, List.countP_map]
    apply List.countP_congr
    intro d hd
    have h1 := mul_elem hG b d
    simp only [Function.comp, hψ b d hb (hD d hd), hψ b _ hb h1, hmem _ h1,
      hmem _ (mul_elem hG b _)]
  -- `ψ` permutes `G`
  have hpermG : G.elems.Perm (G.elems.map fun b => G.mul (G.mul g (φ b)) (G.inv g)) := by
    refine (List.perm_ext_iff_of_nodup nodup_elems (nodup_map nodup_elems ?_)).mpr ?_
    · intro x hx y hy e
      have hx' := mem_elems.mp hx
      have hy' := mem_elems.mp hy
      exact hinj x y hx' hy' (mul_right_cancel hG (inv_elem hG g) (mul_elem hG _ _)
        (mul_elem hG _ _) e)
    · intro x
      rw [List.mem_map, mem_elems]
      constructor
      · intro hx
        obtain ⟨b, hb, e⟩ := hφ.surj _ (mul_elem hG (G.mul (G.inv g) x) g)
        refine ⟨b, mem_elems.mpr hb, ?_⟩
        rw [e, ← mul_assoc hG, ← mul_assoc hG, mul_inv hG hg, one_mul hx, mul_assoc hG,
          mul_inv hG hg, mul_one hx]
      · rintro ⟨b, -, rfl⟩
        exact mul_elem hG _ _
  unfold profile
  rw [(hpermG.map (tri G E)).count_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  exact htri b (mem_elems.mp hb)

/-- Sets with different profiles are inequivalent. -/
theorem not_equivalent {G : Semidirect} (hG : G.IsGroup) {D E : List Triple}
    (hD : ∀ x ∈ D, G.Elem x) (hDn : D.Nodup) (hE : ∀ x ∈ E, G.Elem x) (hEn : E.Nodup) {r : Nat}
    (h : profile G E r ≠ profile G D r) : ¬ Equivalent G D E :=
  fun he => h (profile_eq hG hD hDn hE hEn he r)

/-! ## Computing a profile -/

/-- Adds one to entry `t` of a list of counts, extending the list with zeros if needed. -/
def bump : List Nat → Nat → List Nat
  | [], 0 => [1]
  | [], t + 1 => 0 :: bump [] t
  | c :: l, 0 => (c + 1) :: l
  | c :: l, t + 1 => c :: bump l t

theorem getD_bump (l : List Nat) (t r : Nat) :
    (bump l t).getD r 0 = l.getD r 0 + if t = r then 1 else 0 := by
  induction l generalizing t r with
  | nil =>
    induction t generalizing r with
    | zero => cases r <;> simp [bump]
    | succ t ih =>
      cases r
      · simp [bump]
      · simp only [bump, List.getD_cons_succ, List.getD_nil, ih]; simp
  | cons c l ih =>
    cases t <;> cases r
    · simp [bump]
    · simp [bump]
    · simp [bump]
    · simp only [bump, List.getD_cons_succ, ih]; simp

/-- The list of counts of a list of numbers: entry `r` is the number of times `r` occurs. -/
def hist (L : List Nat) : List Nat := L.foldl bump []

theorem getD_hist (L : List Nat) (r : Nat) : (hist L).getD r 0 = L.count r := by
  suffices h : ∀ acc : List Nat, (L.foldl bump acc).getD r 0 = acc.getD r 0 + L.count r by
    unfold hist; rw [h []]; simp
  induction L with
  | nil => simp
  | cons t L ih =>
    intro acc
    rw [List.foldl_cons, ih, getD_bump, List.count_cons]
    by_cases h : t = r <;> simp [h] <;> omega

/-- `t_D(a)`, with membership in `D` read from the bit mask `s`. -/
def triB (G : Semidirect) (s : Nat) (D : List Triple) (a : Triple) : Nat :=
  D.countP fun d => s.testBit (G.idx (G.mul a d)) && s.testBit (G.idx (G.mul a (G.mul a d)))

/-- The profile of `D` is the list `p`. -/
def profileB (G : Semidirect) (D : List Triple) (p : List Nat) : Bool :=
  decide (hist (G.elems.map (triB G (mask (D.map G.idx)) D)) = p)

theorem profile_of {G : Semidirect} (hG : G.IsGroup) {D : List Triple} (hD : ∀ x ∈ D, G.Elem x)
    {p : List Nat} (h : profileB G D p = true) (r : Nat) : profile G D r = p.getD r 0 := by
  have e : G.elems.map (tri G D) = G.elems.map (triB G (mask (D.map G.idx)) D) := by
    apply List.map_congr_left
    intro a _
    unfold tri triB
    apply List.countP_congr
    intro d _
    rw [testBit_mem hD (mul_elem hG a d), testBit_mem hD (mul_elem hG a _)]
  simp only [profileB, decide_eq_true_eq] at h
  rw [profile, e, ← getD_hist, h]

end DifferenceSets

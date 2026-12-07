import DifferenceSets.Basic

/-!
# A certificate for a difference set

`dsB` is a Boolean test that the kernel evaluates, and `isDS_of` proves that it implies `IsDS`.
Membership in `D` is read from a bit mask indexed by `a + n (b + n c)`. The coefficient of `g` in
`D D⁻¹` is computed as the number of `y ∈ D` with `g y ∈ D`, which takes `k` products for each `g`
instead of `k²`.
-/

namespace DifferenceSets

open Semidirect

/-! ## Bounded quantifiers and lists -/

/-- `allFrom k i p` is `true` when `p j` holds for `i ≤ j < i + k`. -/
def allFrom : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, i, p => p i && allFrom k (i + 1) p

/-- `allBelow n p` is `true` when `p i` holds for every `i < n`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := allFrom n 0 p

theorem of_allFrom {k i : Nat} {p : Nat → Bool} (h : allFrom k i p = true) :
    ∀ j, i ≤ j → j < i + k → p j = true := by
  induction k generalizing i with
  | zero => intro j _ _; omega
  | succ k ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih h.2 j (by omega) (by omega)

theorem of_allBelow {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true :=
  fun i hi => of_allFrom h i (Nat.zero_le _) (by omega)

theorem sum_map_congr {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {β : Type} (L : List β) : (L.map fun _ => (0 : Nat)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons _ L ih => simpa using ih

/-- Exchange of the order of summation. -/
theorem sum_comm {α β : Type} (L : List α) (L' : List β) (F : α → β → Nat) :
    (L.map fun x => (L'.map fun y => F x y).sum).sum =
      (L'.map fun y => (L.map fun x => F x y).sum).sum := by
  induction L with
  | nil => exact (sum_map_zero L').symm
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, ← sum_map_add]

theorem length_filter {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map fun y => if p y then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons y L ih => by_cases h : p y <;> simp [h, ih] <;> omega

/-- In a list without repetitions, `a` occurs once if it occurs at all. -/
theorem sum_eq_indicator {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) (a : α) :
    (L.map fun x => if x = a then 1 else 0).sum = if a ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons, ih hL.2, List.mem_cons]
    by_cases h : x = a
    · subst h; simp [hL.1]
    · by_cases h' : a ∈ L <;> simp [h, h', Ne.symm h]

/-- A map that is injective on the members of a list keeps the list free of repetitions. -/
theorem nodup_map {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, ih hl.2 fun a ha b hb => hf a (by simp [ha]) b (by simp [hb])⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    exact hl.1 (hf y (by simp [hy]) x (by simp) e ▸ hy)

/-- If `l.map f` has no repetitions, then `f` is injective on the members of `l`. -/
theorem inj_of_nodup_map {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (List.mem_map.mpr ⟨y, h2, e.symm⟩) h.1
    · subst h2; exact absurd (List.mem_map.mpr ⟨x, h1, e⟩) h.1
    · exact ih h.2 h1 h2

/-! ## Bit masks -/

/-- The bit mask of a list of numbers. -/
def mask (l : List Nat) : Nat := l.foldl (fun acc i => acc ||| 1 <<< i) 0

theorem testBit_foldl (l : List Nat) (acc i : Nat) :
    (l.foldl (fun acc j => acc ||| 1 <<< j) acc).testBit i = (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

theorem testBit_mask (l : List Nat) (i : Nat) : (mask l).testBit i = decide (i ∈ l) := by
  rw [mask, testBit_foldl]; simp

/-! ## Indices of elements -/

namespace Semidirect

variable (G : Semidirect)

/-- The index `a + n (b + n c)` of `(a, b, c)`; the indices of the elements are
`0, …, n² m - 1`. -/
def idx (x : Triple) : Nat := x.1 + G.n * (x.2.1 + G.n * x.2.2)

/-- The element of index `i`. -/
def elt (i : Nat) : Triple := (i % G.n, i / G.n % G.n, i / G.n / G.n)

/-- The elements of `G`, in the order of their indices. -/
def elems : List Triple := (List.range (G.n * G.n * G.m)).map G.elt

variable {G}

theorem add_mul_lt {a k n m : Nat} (ha : a < n) (hk : k < m) : a + n * k < n * m := by
  have : n * k + n ≤ n * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
  omega

theorem elt_idx {x : Triple} (hx : G.Elem x) : G.elt (G.idx x) = x := by
  have hn : 0 < G.n := by have := hx.1; omega
  have e : ∀ a k, a < G.n → (a + G.n * k) % G.n = a ∧ (a + G.n * k) / G.n = k := fun a k ha =>
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
      by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]⟩
  obtain ⟨h1, h2⟩ := e x.1 (x.2.1 + G.n * x.2.2) hx.1
  obtain ⟨h3, h4⟩ := e x.2.1 x.2.2 hx.2.1
  simp only [elt, idx, h1, h2, h3, h4]

theorem idx_lt {x : Triple} (hx : G.Elem x) : G.idx x < G.n * G.n * G.m := by
  rw [Nat.mul_assoc]
  exact add_mul_lt hx.1 (add_mul_lt hx.2.1 hx.2.2)

theorem elt_elem {i : Nat} (hi : i < G.n * G.n * G.m) : G.Elem (G.elt i) := by
  have hn : 0 < G.n := Nat.pos_of_ne_zero (fun h => by simp [h] at hi)
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_⟩
  show i / G.n / G.n < G.m
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn), Nat.mul_comm]
  exact hi

theorem idx_elt (i : Nat) : G.idx (G.elt i) = i := by
  unfold elt idx
  rw [Nat.mod_add_div (i / G.n) G.n, Nat.mod_add_div]

theorem idx_inj {x y : Triple} (hx : G.Elem x) (hy : G.Elem y) (h : G.idx x = G.idx y) : x = y := by
  rw [← elt_idx hx, h, elt_idx hy]

theorem mem_elems {x : Triple} : x ∈ G.elems ↔ G.Elem x := by
  unfold elems
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact elt_elem (List.mem_range.mp hi)
  · intro hx
    exact ⟨G.idx x, List.mem_range.mpr (idx_lt hx), elt_idx hx⟩

theorem nodup_elems : G.elems.Nodup :=
  nodup_map List.nodup_range fun i _ j _ e => by rw [← idx_elt (G := G) i, e, idx_elt]

end Semidirect

/-- Membership in `D`, read from the mask of the indices of `D`. -/
theorem testBit_mem {G : Semidirect} {D : List Triple} (hD : ∀ y ∈ D, G.Elem y) {x : Triple}
    (hx : G.Elem x) : (mask (D.map G.idx)).testBit (G.idx x) = decide (x ∈ D) := by
  rw [testBit_mask]
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    rwa [← idx_inj (hD y hy) hx e]
  · intro h; exact List.mem_map.mpr ⟨x, h, rfl⟩

/-! ## The test -/

/-- `l` has no repeated element. -/
def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: l => !l.any (fun y => decide (x = y)) && nodupB l

theorem nodup_of {α : Type} [DecidableEq α] {l : List α} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, ih h.2⟩

/-- The coefficient of `g` in `D D⁻¹` is the number of `y ∈ D` with `g y ∈ D`. -/
theorem diffCount_eq {G : Semidirect} (hG : G.IsGroup) {D : List Triple}
    (hD : ∀ y ∈ D, G.Elem y) (hnd : D.Nodup) {g : Triple} (hg : G.Elem g) :
    diffCount G D g = (D.filter fun y => decide (G.mul g y ∈ D)).length := by
  unfold diffCount
  simp only [length_filter]
  rw [sum_comm]
  apply sum_map_congr
  intro y hy
  have e : ∀ x ∈ D, (if decide (G.mul x (G.inv y) = g) = true then 1 else 0) =
      if x = G.mul g y then 1 else 0 := by
    intro x hx
    simp only [decide_eq_true_eq, mul_inv_eq_iff hG (hD x hx) (hD y hy) hg]
  rw [sum_map_congr e, sum_eq_indicator hnd]
  simp

/-- `D` is a `(v, k, λ)` difference set in `G`. Checked: `D ⊆ G` without repetitions, `|D| = k`,
and for every `g ≠ e` the number of `y ∈ D` with `g y ∈ D`. -/
def dsB (G : Semidirect) (v k l : Nat) (D : List Triple) : Bool :=
  G.n * G.n * G.m == v && D.all (fun x => decide (G.Elem x)) && nodupB D && D.length == k &&
    allBelow v fun i => decide (G.elt i = one) ||
      (D.filter fun y => (mask (D.map G.idx)).testBit (G.idx (G.mul (G.elt i) y))).length == l

theorem isDS_of {G : Semidirect} (hG : G.IsGroup) {v k l : Nat} {D : List Triple}
    (h : dsB G v k l D = true) : IsDS G v k l D := by
  simp only [dsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv, hsub⟩, hnd⟩, hk⟩, hdiff⟩ := h
  have hnd' := nodup_of hnd
  refine ⟨hv, hsub, hnd', hk, fun g hg hne => ?_⟩
  have hi := of_allBelow hdiff (G.idx g) (hv ▸ idx_lt hg)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, elt_idx hg] at hi
  rcases hi with hi | hi
  · exact absurd hi hne
  · have e : (D.filter fun y => decide (G.mul g y ∈ D)) =
        D.filter fun y => (mask (D.map G.idx)).testBit (G.idx (G.mul g y)) := by
      apply List.filter_congr
      intro y _
      rw [testBit_mem hsub (mul_elem hG g y)]
    rw [diffCount_eq hG hsub hnd' hg, e, hi]

end DifferenceSets

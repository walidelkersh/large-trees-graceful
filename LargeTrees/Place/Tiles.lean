import LargeTrees.Place.Bulk

/-!
# Ends: tiles in cells

A cell `c` is a copy `e c` of a finite set `V` of slots. A tile `τ` places the slots `A τ` at depths
`p τ v + s τ v * k + st τ * j` (`k`: time, `j < w`: offset), on the left or on the right side. The weight of the time `k`
is `g τ k`, divided by the number of cells. Both kinds of ends of the plan are of this form.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

structure Tiles (m : ℕ) (Cx Tx V : Type) where
  e : Cx → V → Fin (m+1)
  Ed : Finset (V × V)
  A : Tx → Finset V
  lf : Tx → V → Bool
  p : Tx → V → ℕ
  s : Tx → V → ℕ
  st : Tx → ℕ
  g : Tx → ℕ → ℝ

variable {m n H w : ℕ} {Cx Tx V : Type}

/-- Depth of a slot with first depth `P` and offset `j`. -/
def dp (w : ℕ) (o : Bool) (st P j : ℕ) : ℕ := P + st*(if o then j else w-1-j)

/-- Label at a depth. -/
def atd (m : ℕ) (o : Bool) (x : ℕ) : ℕ := if o then x else m - x

theorem dp_le (o : Bool) (st P : ℕ) {j : ℕ} (hj : j < w) : P ≤ dp w o st P j ∧ dp w o st P j + st ≤ P + st*w := by
  unfold dp
  have h1 : st*((if o then j else w-1-j) + 1) ≤ st*w := Nat.mul_le_mul_left _ (by split <;> omega)
  rw [Nat.mul_add, Nat.mul_one] at h1
  constructor <;> omega

namespace Tiles
variable (R : Tiles m Cx Tx V)

/-- First depth at the time `k`. -/
def at' (τ : Tx) (v : V) (k : ℕ) : ℕ := R.p τ v + R.s τ v*k

def part [Fintype Cx] (n w : ℕ) : Part m n (Cx × Tx) Cx where
  Z z := (R.A z.2).image (R.e z.1)
  P z U u := ∑ v ∈ (R.A z.2).filter (fun v => R.e z.1 v = u),
    if R.lf z.2 v then R.at' z.2 v U else m - R.st z.2*(w-1) - R.at' z.2 v U
  φ z U := R.g z.2 U/Fintype.card Cx
  κ := Prod.fst
  step z := R.st z.2

/-- Structural conditions. -/
structure Good (E : Env m H) (w L r A₀ J₀ s₀ hm : ℕ) : Prop where
  hw : 0 < w
  inj : ∀ c, Injective (R.e c)
  sub : ∀ c v, R.e c v ∈ E.Λᶜ ∧ R.e c v ∉ E.Y₀ ∧ R.e c v ∉ E.PI
  sep : ∀ c c', c ≠ c' → ∀ v v', R.e c v ≠ R.e c' v' ∧ ¬ E.G.Adj (R.e c v) (R.e c' v')
  adj : ∀ c v v', E.G.Adj (R.e c v) (R.e c v') ↔ (v, v') ∈ R.Ed ∨ (v', v) ∈ R.Ed
  asym : ∀ v v', (v, v') ∈ R.Ed → (v', v) ∉ R.Ed
  opp : ∀ τ, ∀ f ∈ R.Ed, f.1 ∈ R.A τ → f.2 ∈ R.A τ → R.lf τ f.1 ≠ R.lf τ f.2
  size : ∀ τ, (R.A τ).card ≤ L
  hL : (L+1)^2 ≤ r
  hst : ∀ τ, 1 ≤ R.st τ ∧ R.st τ ≤ r
  hs : ∀ τ, ∀ v ∈ R.A τ, 1 ≤ R.s τ v
  one : ∀ c v, ∀ y ∈ E.Y₀, ∀ y' ∈ E.Y₀, E.G.Adj (R.e c v) y → E.G.Adj (R.e c v) y' → y = y'
  ct : ∀ c τ, ∀ v ∈ R.A τ, ∀ y ∈ E.Y₀, E.G.Adj (R.e c v) y →
    (E.f₀ y).val ≤ A₀ ∧ R.lf τ v = false ∧ J₀ ≤ R.p τ v + (E.f₀ y).val
  gap : ∀ c v, ∀ y ∈ E.Y₀, E.G.Adj (R.e c v) y → ¬ E.cov (R.e c v) y → E.C.B ≤ (E.f₀ y).val
  di : ∀ τ, ∀ f ∈ R.Ed, f.1 ∈ R.A τ → f.2 ∈ R.A τ → J₀ ≤ R.p τ f.1 + R.p τ f.2
  pr : ∀ τ, ∀ v ∈ R.A τ, R.lf τ v = false → R.st τ ≤ R.p τ v
  rng : ∀ τ k, R.g τ k ≠ 0 → ∀ v ∈ R.A τ, R.at' τ v k + R.st τ*w ≤ hm
  hm : 2*hm + A₀ + s₀ < m
  fl : ∀ τ k, R.g τ k ≠ 0 → ∀ v ∈ R.A τ, ∀ j < w, ∀ y ∈ E.Y₀,
    (E.f₀ y).val ≠ atd m (R.lf τ v) (R.at' τ v k + R.st τ*j)
  g0 : ∀ τ k, 0 ≤ R.g τ k

variable {R} [Fintype Cx] [DecidableEq Cx] {E : Env m H} {L r A₀ J₀ s₀ hm : ℕ}

omit [DecidableEq Cx] in
theorem g_ne {z : Cx × Tx} {U : Fin n} (hφ : (R.part n w).φ z U ≠ 0) : R.g z.2 U ≠ 0 := fun h => hφ (by
  show R.g z.2 U/_ = 0
  rw [h, zero_div])

omit [DecidableEq Cx] in
/-- Label of a slot. -/
theorem Good.lb (h : R.Good E w L r A₀ J₀ s₀ hm) {z : Cx × Tx} {U : Fin n} (hg : R.g z.2 U ≠ 0)
    (X : Fin (m+1) → Fin w) {v : V} (hv : v ∈ R.A z.2) :
    ((E.fam w (R.part n w)).lb z U X (R.e z.1 v)).val =
      atd m (R.lf z.2 v) (dp w (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) (X (R.e z.1 v))) := by
  have h1 : (R.part n w).P z U (R.e z.1 v) =
      if R.lf z.2 v then R.at' z.2 v U else m - R.st z.2*(w-1) - R.at' z.2 v U := by
    show ∑ v' ∈ (R.A z.2).filter (fun v' => R.e z.1 v' = R.e z.1 v), _ = _
    rw [show (R.A z.2).filter (fun v' => R.e z.1 v' = R.e z.1 v) = {v} by
      ext v'
      rw [mem_filter, mem_singleton]
      exact ⟨fun h2 => h.inj _ h2.2, fun h2 => by rw [h2]; exact ⟨hv, rfl⟩⟩, sum_singleton]
  have h2 := h.rng _ _ hg v hv
  have h3 := h.hm
  have hx := (X (R.e z.1 v)).isLt
  have h4 := h.hst z.2
  show ((R.part n w).P z U (R.e z.1 v) + R.st z.2*(X (R.e z.1 v)).val) % (m+1) = _
  rw [h1]
  obtain ⟨x, hx'⟩ : ∃ x, x = (X (R.e z.1 v)).val := ⟨_, rfl⟩
  rw [← hx'] at hx ⊢
  obtain ⟨y, rfl⟩ : ∃ y, w = x + 1 + y := ⟨w - (x+1), by omega⟩
  have e1 : R.st z.2*(x+1+y) = R.st z.2*x + R.st z.2 + R.st z.2*y := by ring
  have e2 : R.st z.2*(x+1+y-1) = R.st z.2*x + R.st z.2*y := by
    rw [show x + 1 + y - 1 = x + y by omega]; ring
  have e3 : x+1+y-1-x = y := by omega
  rw [e1] at h2
  unfold atd dp
  rw [e2, e3]
  cases hl : R.lf z.2 v
  · have h5 := h.pr _ v hv hl
    have h6 : R.p z.2 v ≤ R.at' z.2 v U := Nat.le_add_right _ _
    simp only [Bool.false_eq_true, if_false]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [if_true]
    rw [Nat.mod_eq_of_lt (by omega)]

omit [Fintype Cx] [DecidableEq Cx] in
theorem Good.dle (h : R.Good E w L r A₀ J₀ s₀ hm) {z : Cx × Tx} {U : ℕ} (hg : R.g z.2 U ≠ 0) {v : V}
    (hv : v ∈ R.A z.2) {j : ℕ} (hj : j < w) : R.p z.2 v ≤ dp w (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) j ∧
      dp w (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) j ≤ hm := by
  have h1 := h.rng _ _ hg v hv
  have h2 := dp_le (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) hj
  have h6 : R.p z.2 v ≤ R.at' z.2 v U := Nat.le_add_right _ _
  constructor <;> omega

omit [DecidableEq Cx] in
theorem Good.disj (h : R.Good E w L r A₀ J₀ s₀ hm) (z : Cx × Tx) : Disjoint ((R.part n w).Z z) E.Y₀ :=
  disjoint_left.2 fun u hu hy => by
    obtain ⟨v, _, rfl⟩ := mem_image.1 hu
    exact (h.sub z.1 v).2.1 hy

omit [DecidableEq Cx] in
/-- Length of an inner edge. -/
theorem Good.len_in (h : R.Good E w L r A₀ J₀ s₀ hm) {z : Cx × Tx} {U : Fin n} (hg : R.g z.2 U ≠ 0)
    (X : Fin (m+1) → Fin w) {f : V × V} (hf : f ∈ R.Ed) (h1 : f.1 ∈ R.A z.2) (h2 : f.2 ∈ R.A z.2) :
    (E.fam w (R.part n w)).len z U X s(R.e z.1 f.1, R.e z.1 f.2) +
      (dp w (R.lf z.2 f.1) (R.st z.2) (R.at' z.2 f.1 U) (X (R.e z.1 f.1)) +
        dp w (R.lf z.2 f.2) (R.st z.2) (R.at' z.2 f.2 U) (X (R.e z.1 f.2))) = m := by
  have e1 := h.lb hg X h1
  have e2 := h.lb hg X h2
  have d1 := (h.dle hg h1 (X (R.e z.1 f.1)).isLt).2
  have d2 := (h.dle hg h2 (X (R.e z.1 f.2)).isLt).2
  have h3 := h.hm
  have h4 := h.opp z.2 f hf h1 h2
  show distLabel (over E.f₀ ((R.part n w).Z z) ((E.fam w (R.part n w)).lb z U X) (R.e z.1 f.1))
    (over E.f₀ ((R.part n w).Z z) ((E.fam w (R.part n w)).lb z U X) (R.e z.1 f.2)) + _ = _
  unfold over
  rw [if_pos (show R.e z.1 f.1 ∈ (R.part n w).Z z from mem_image_of_mem _ h1),
    if_pos (show R.e z.1 f.2 ∈ (R.part n w).Z z from mem_image_of_mem _ h2)]
  unfold distLabel
  rw [e1, e2]
  unfold atd
  cases c1 : R.lf z.2 f.1 <;> cases c2 : R.lf z.2 f.2 <;> rw [c1, c2] at h4 <;> rw [c1] at d1 <;> rw [c2] at d2 <;>
    simp only [if_true, Bool.false_eq_true, if_false]
  · exact (h4 rfl).elim
  · omega
  · omega
  · exact (h4 rfl).elim

omit [DecidableEq Cx] in
/-- Length of a contact. -/
theorem Good.len_ct (h : R.Good E w L r A₀ J₀ s₀ hm) {z : Cx × Tx} {U : Fin n} (hg : R.g z.2 U ≠ 0)
    (X : Fin (m+1) → Fin w) {v : V} (hv : v ∈ R.A z.2) {y : Fin (m+1)} (hy : y ∈ E.Y₀) (ha : E.G.Adj (R.e z.1 v) y) :
    (E.fam w (R.part n w)).len z U X s(R.e z.1 v, y) +
      (dp w (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) (X (R.e z.1 v)) + (E.f₀ y).val) = m := by
  have e1 := h.lb hg X hv
  have d1 := (h.dle hg hv (X (R.e z.1 v)).isLt).2
  have h3 := h.hm
  obtain ⟨h4, h5, _⟩ := h.ct z.1 z.2 v hv y hy ha
  have h1 : y ∉ (R.part n w).Z z := fun h1 => disjoint_left.1 (h.disj (n:=n) z) h1 hy
  show distLabel (over E.f₀ ((R.part n w).Z z) ((E.fam w (R.part n w)).lb z U X) (R.e z.1 v))
    (over E.f₀ ((R.part n w).Z z) ((E.fam w (R.part n w)).lb z U X) y) + _ = _
  unfold over
  rw [if_pos (show R.e z.1 v ∈ (R.part n w).Z z from mem_image_of_mem _ hv), if_neg h1]
  unfold distLabel
  rw [e1]
  unfold atd
  rw [h5] at d1 ⊢
  simp only [Bool.false_eq_true, if_false]
  omega

omit [DecidableEq Cx] in
/-- Inner edges of a tile. -/
theorem Good.internal_eq (h : R.Good E w L r A₀ J₀ s₀ hm) (z : Cx × Tx) : internal E.G ((R.part n w).Z z) =
    (R.Ed.filter fun f => f.1 ∈ R.A z.2 ∧ f.2 ∈ R.A z.2).image fun f => s(R.e z.1 f.1, R.e z.1 f.2) := by
  ext a
  constructor
  · intro ha
    induction a using Sym2.inductionOn with
    | _ u u' =>
      obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 ha
      obtain ⟨v, hv, rfl⟩ := mem_image.1 h2
      obtain ⟨v', hv', rfl⟩ := mem_image.1 h3
      rcases (h.adj _ _ _).1 h1 with h4 | h4
      · exact mem_image.2 ⟨_, mem_filter.2 ⟨h4, hv, hv'⟩, rfl⟩
      · exact mem_image.2 ⟨_, mem_filter.2 ⟨h4, hv', hv⟩, Sym2.eq_swap⟩
  · intro ha
    obtain ⟨f, hf, rfl⟩ := mem_image.1 ha
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
    exact Fam.mem_internal.2 ⟨(h.adj _ _ _).2 (Or.inl h1), mem_image_of_mem _ h2, mem_image_of_mem _ h3⟩

omit [Fintype Cx] [DecidableEq Cx] in
theorem Good.edge_inj (h : R.Good E w L r A₀ J₀ s₀ hm) (c : Cx) {f f' : V × V} (hf : f ∈ R.Ed) (hf' : f' ∈ R.Ed)
    (he : s(R.e c f.1, R.e c f.2) = s(R.e c f'.1, R.e c f'.2)) : f = f' := by
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (h.inj _ h1) (h.inj _ h2)
  · refine (h.asym _ _ hf ?_).elim
    rw [h.inj _ h1, h.inj _ h2]; exact hf'

/-- **Tiles satisfy the structural conditions.** -/
theorem Good.fit (h : R.Good E w L r A₀ J₀ s₀ hm) (hE : E.Good J₀ s₀) : (E.fam w (R.part n w)).Fit r where
  base := hE.base
  sub₀ := hE.sub₀
  zero := hE.zero
  par₀ := hE.par₀
  sub z u hu := by
    obtain ⟨v, _, rfl⟩ := mem_image.1 hu
    exact (h.sub z.1 v).1
  out := h.disj (n:=n)
  rk z := by
    have h1 : ((R.part n w).Z z).card ≤ L := card_image_le.trans (h.size z.2)
    have h2 : ((E.fam w (R.part n w)).new z).card ≤ L*L + L := by
      have h3 := sum_new (F:=E.fam w (R.part n w)) (i:=z) (h.disj (n:=n) z) (fun _ => 1)
      rw [← card_eq_sum_ones, ← card_eq_sum_ones] at h3
      rw [h3]
      refine Nat.add_le_add ?_ ?_
      · show (internal E.G ((R.part n w).Z z)).card ≤ _
        rw [h.internal_eq z]
        refine card_image_le.trans ((card_le_card (t:=R.A z.2 ×ˢ R.A z.2) fun f hf => ?_).trans ?_)
        · exact mem_product.2 (mem_filter.1 hf).2
        · rw [card_product]; exact Nat.mul_le_mul (h.size _) (h.size _)
      · refine (sum_le_card_nsmul _ _ 1 fun u hu => ?_).trans (by rw [smul_eq_mul, mul_one]; exact h1)
        rw [← card_eq_sum_ones]
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
        refine card_le_one.2 fun y hy y' hy' => ?_
        have h5 := mem_filter.1 hy
        have h6 := mem_filter.1 hy'
        exact h.one z.1 v y h5.1 y' h6.1 h5.2 h6.2
    unfold Fam.atoms
    rw [card_disjSum]
    have h3 : ((E.fam w (R.part n w)).free z).card ≤ _ := card_le_card (filter_subset _ _)
    have h4 : (L+1)^2 = L*L + 2*L + 1 := by ring
    have h1 : ((E.fam w (R.part n w)).Z z).card ≤ L := h1
    have h5 := h.hL
    omega
  stp z := h.hst z.2
  one z u hu y hy y' hy' := by
    obtain ⟨v, _, rfl⟩ := mem_image.1 hu
    exact h.one z.1 v y hy y' hy'
  fit z U hφ u hu := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    have hg := g_ne (w:=w) hφ
    have h1 : (R.part n w).P z U (R.e z.1 v) =
        if R.lf z.2 v then R.at' z.2 v U else m - R.st z.2*(w-1) - R.at' z.2 v U := by
      show ∑ v' ∈ (R.A z.2).filter (fun v' => R.e z.1 v' = R.e z.1 v), _ = _
      rw [show (R.A z.2).filter (fun v' => R.e z.1 v' = R.e z.1 v) = {v} by
        ext v'
        rw [mem_filter, mem_singleton]
        exact ⟨fun h2 => h.inj _ h2.2, fun h2 => by rw [h2]; exact ⟨hv, rfl⟩⟩, sum_singleton]
    have h2 := h.rng _ _ hg v hv
    have h3 := h.hm
    have h7 : R.st z.2*w = R.st z.2*(w-1) + R.st z.2 := by
      obtain ⟨y, hy⟩ : ∃ y, w = y + 1 := ⟨w-1, by have := h.hw; omega⟩
      rw [hy, Nat.add_sub_cancel]; ring
    show (R.part n w).P z U (R.e z.1 v) + R.st z.2*w ≤ m + 1
    rw [h1]
    cases hl : R.lf z.2 v
    · have h5 := h.pr _ v hv hl
      have h6 : R.p z.2 v ≤ R.at' z.2 v U := Nat.le_add_right _ _
      simp only [Bool.false_eq_true, if_false]; omega
    · simp only [if_true]; omega
  awayL z U hφ X u hu hy := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨y, hy, h1⟩ := mem_image.1 hy
    have hg := g_ne (w:=w) hφ
    have h3 : (E.f₀ y).val = ((E.fam w (R.part n w)).lb z U X (R.e z.1 v)).val := congrArg Fin.val h1
    rw [h.lb hg X hv] at h3
    exact h.fl _ _ hg v hv _ (by have := (X (R.e z.1 v)).isLt; split <;> omega) y hy h3
  awayD z U hφ X a ha hl := by
    have hg := g_ne (w:=w) hφ
    have h3 := h.hm
    have h7 := hE.len _ hl
    obtain ⟨u, hu, u', rfl, hadj, hu'⟩ := Fam.new_ends ha
    rcases hu' with hu' | hu'
    · have h1 : s(u, u') ∈ internal E.G ((R.part n w).Z z) := Fam.mem_internal.2 ⟨hadj, hu, hu'⟩
      rw [h.internal_eq z] at h1
      obtain ⟨f, hf, h2⟩ := mem_image.1 h1
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 hf
      rw [← h2] at h7
      have h8 := h.len_in hg X h4 h5 h6
      have h9 := h.di _ f h4 h5 h6
      have d1 := h.dle hg h5 (X (R.e z.1 f.1)).isLt
      have d2 := h.dle hg h6 (X (R.e z.1 f.2)).isLt
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      have h8 := h.len_ct hg X hv hu' hadj
      have h9 := h.ct z.1 z.2 v hv u' hu' hadj
      have d1 := h.dle hg hv (X (R.e z.1 v)).isLt
      omega
  gap z U hφ X u hu y hy ha := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    have hg := g_ne (w:=w) hφ
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    have hadj := (Fam.mem_internal.1 (mem_sdiff.1 h1).1).1
    have h3 := h.gap z.1 v y hy hadj fun h3 => h2 ⟨_, mem_image_of_mem _ hv, y, rfl, h3⟩
    have h4 := h.ct z.1 z.2 v hv y hy hadj
    have h8 := h.len_ct hg X hv hy hadj
    have h9 := h.lb hg X hv
    have d1 := h.dle hg hv (X (R.e z.1 v)).isLt
    have hm := h.hm
    intro h5
    have h6 : (E.fam w (R.part n w)).len z U X s(R.e z.1 v, y) + E.C.B ≤
        ((E.fam w (R.part n w)).lb z U X (R.e z.1 v)).val := by
      rw [h9]
      unfold atd
      rw [h4.2.1] at h8 d1 ⊢
      simp only [Bool.false_eq_true, if_false]
      omega
    have h7 := Nat.div_le_div_right (c:=E.C.B) h6
    rw [Nat.add_div_right _ E.C.B0] at h7
    have h5 : ((E.fam w (R.part n w)).lb z U X (R.e z.1 v)).val / E.C.B =
      (E.fam w (R.part n w)).len z U X s(R.e z.1 v, y) / E.C.B := h5
    omega
  sep z z' hne := by
    refine ⟨disjoint_left.2 fun u hu hu' => ?_, fun u hu u' hu' => ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_image.1 hu
      obtain ⟨v', _, h1⟩ := mem_image.1 hu'
      exact (h.sep _ _ hne v v').1 h1.symm
    · obtain ⟨v, _, rfl⟩ := mem_image.1 hu
      obtain ⟨v', _, rfl⟩ := mem_image.1 hu'
      exact (h.sep _ _ hne v v').2
  nn z U := div_nonneg (h.g0 _ _) (Nat.cast_nonneg _)

end Tiles
end LargeTrees.Place

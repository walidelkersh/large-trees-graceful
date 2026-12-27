import LargeTrees.Place.Assemble

/-!
# Families of translated placements

A family has pieces `i`, times `U` and offsets `X`: the vertex `v` of the piece `Z i` gets the label
`P i U v + step i * X v`. `Fam.pieces` turns the collision-free placements into `Pieces`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- Data of a family of placements over a fixed start. -/
structure Fam (m H n w : ℕ) (I ι : Type) where
  C : Colours m H
  G : SimpleGraph (Fin (m+1))
  Λ : Finset (Fin (m+1))
  par : Fin (m+1) → Fin (m+1)
  Y₀ : Finset (Fin (m+1))
  f₀ : Fin (m+1) → Fin (m+1)
  Z : I → Finset (Fin (m+1))
  P : I → Fin n → Fin (m+1) → ℕ
  φ : I → Fin n → ℝ
  κ : I → ι
  step : I → ℕ
  ct : Fin (m+1) → Option (Fin H)

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] (F : Fam m H n w I ι)

/-- Label of `v`. -/
def lb (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) (v : Fin (m+1)) : Fin (m+1) :=
  ⟨(F.P i U v + F.step i*(X v).val) % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- New edges of a piece. -/
def new (i : I) : Finset (Sym2 (Fin (m+1))) := internal F.G (F.Y₀ ∪ F.Z i) \ internal F.G F.Y₀

/-- The length of the edge from `v` to `y` is paid by the token of `v`. -/
def cov (v y : Fin (m+1)) : Prop := y ∈ F.Y₀ ∧
  ((v ∈ F.Λ.image F.par ∧ F.C.dep = true ∧ (F.f₀ y).val = 0) ∨
    (v ∉ F.Λ.image F.par ∧ ∃ j, F.ct v = some j ∧ (F.f₀ y).val = F.C.a j))

def free (i : I) : Finset (Sym2 (Fin (m+1))) :=
  (F.new i).filter fun a => ¬ ∃ v ∈ F.Z i, ∃ y, a = s(v, y) ∧ F.cov v y

def len (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) (a : Sym2 (Fin (m+1))) : ℕ :=
  partialLength (over F.f₀ (F.Z i) (F.lb i U X)) a

/-- Labels and lengths that need tokens. -/
def atoms (i : I) : Finset (Fin (m+1) ⊕ Sym2 (Fin (m+1))) := (F.Z i).disjSum (F.free i)

def num (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) : Fin (m+1) ⊕ Sym2 (Fin (m+1)) → ℕ :=
  Sum.elim (fun v => (F.lb i U X v).val) (F.len i U X)

/-- Token of the label `x` of `v`. -/
def tv (v x : Fin (m+1)) : Tok m H ι :=
  if v ∈ F.Λ.image F.par then .A x else (F.ct v).elim (.O x) fun j => .Q j x

def tk (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) : Fin (m+1) ⊕ Sym2 (Fin (m+1)) → Tok m H ι :=
  Sum.elim (fun v => F.tv v (F.lb i U X v)) fun a => .D (ob 2 (F.len i U X a) : Nm m).2

/-- Tokens of a placement. -/
def toks (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) : Finset (Tok m H ι) :=
  insert (.I (F.κ i)) ((F.atoms i).image (F.tk i U X))

/-- No collisions. -/
def Ok (i : I) (U : Fin n) (X : Fin (m+1) → Fin w) : Prop :=
  (∀ a ∈ F.atoms i, ∀ a' ∈ F.atoms i, a ≠ a' → F.num i U X a / F.C.B ≠ F.num i U X a' / F.C.B) ∧
  ∀ v ∈ F.Z i, v ∉ F.Λ.image F.par → ∀ j, F.ct v = some j → F.C.a j < (F.lb i U X v).val % F.C.B

/-- Structural conditions. -/
structure Fit (r : ℕ) : Prop where
  base : Valid F.G F.Y₀ F.f₀
  sub₀ : F.Y₀ ⊆ F.Λᶜ
  zero : ∃ v ∈ F.Y₀, (F.f₀ v).val = 0
  par₀ : ∀ v ∈ F.Λ, F.par v ∉ F.Y₀
  sub : ∀ i, F.Z i ⊆ F.Λᶜ
  out : ∀ i, Disjoint (F.Z i) F.Y₀
  rk : ∀ i, (F.atoms i).card + 1 ≤ r
  stp : ∀ i, 1 ≤ F.step i ∧ F.step i ≤ r
  one : ∀ i, ∀ v ∈ F.Z i, ∀ y ∈ F.Y₀, ∀ y' ∈ F.Y₀, F.G.Adj v y → F.G.Adj v y' → y = y'
  fit : ∀ i U, F.φ i U ≠ 0 → ∀ v ∈ F.Z i, F.P i U v + F.step i*w ≤ m+1
  awayL : ∀ i U, F.φ i U ≠ 0 → ∀ X, ∀ v ∈ F.Z i, F.lb i U X v ∉ F.Y₀.image F.f₀
  awayD : ∀ i U, F.φ i U ≠ 0 → ∀ X, ∀ a ∈ F.new i, F.len i U X a ∉ lengths F.G F.Y₀ F.f₀
  gap : ∀ i U, F.φ i U ≠ 0 → ∀ X, ∀ v ∈ F.Z i, ∀ y ∈ F.Y₀, s(v, y) ∈ F.free i →
    (F.lb i U X v).val / F.C.B ≠ F.len i U X s(v, y) / F.C.B
  sep : ∀ i i', F.κ i ≠ F.κ i' →
    Disjoint (F.Z i) (F.Z i') ∧ ∀ u ∈ F.Z i, ∀ v ∈ F.Z i', ¬ F.G.Adj u v
  nn : ∀ i U, 0 ≤ F.φ i U

variable {F} {i : I} {U : Fin n} {X : Fin (m+1) → Fin w} {r : ℕ}

theorem mem_internal {G : SimpleGraph (Fin (m+1))} {A : Finset (Fin (m+1))} {u v : Fin (m+1)} :
    s(u, v) ∈ internal G A ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp only [internal, mem_inter, mk_mem_sym2_iff, mem_edgeFinset, mem_edgeSet]

omit [Fintype ι] [DecidableEq ι] in
/-- A new edge has an end in the piece. -/
theorem new_ends {a : Sym2 (Fin (m+1))} (ha : a ∈ F.new i) :
    ∃ v ∈ F.Z i, ∃ u, a = s(v, u) ∧ F.G.Adj v u ∧ (u ∈ F.Z i ∨ u ∈ F.Y₀) := by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
  induction a using Sym2.inductionOn with
  | _ u v =>
    rw [mem_internal] at h1 h2
    obtain ⟨h3, h4, h5⟩ := h1
    rw [mem_union] at h4 h5
    by_cases h6 : u ∈ F.Z i
    · exact ⟨u, h6, v, rfl, h3, h5.symm⟩
    · have h7 : v ∈ F.Z i := h5.resolve_left fun h => h2 ⟨h3, h4.resolve_right h6, h⟩
      exact ⟨v, h7, u, Sym2.eq_swap, h3.symm, Or.inr (h4.resolve_right h6)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem over_in {v : Fin (m+1)} (hv : v ∈ F.Z i) :
    over F.f₀ (F.Z i) (F.lb i U X) v = F.lb i U X v := if_pos hv

omit [Fintype ι] [DecidableEq ι] in
theorem over_out (h : F.Fit r) {v : Fin (m+1)} (hv : v ∈ F.Y₀) :
    over F.f₀ (F.Z i) (F.lb i U X) v = F.f₀ v := if_neg fun h1 => disjoint_left.1 (h.out i) h1 hv

omit [Fintype ι] [DecidableEq ι] in
/-- A paid length lies in the block of the label. -/
theorem cov_len (h : F.Fit r) (hO : F.Ok i U X) {v y : Fin (m+1)} (hv : v ∈ F.Z i) (hc : F.cov v y) :
    F.len i U X s(v, y) / F.C.B = (F.lb i U X v).val / F.C.B ∧
      (ob 2 (F.len i U X s(v, y)) : Nm m) ∈ F.C.own (F.tv v (F.lb i U X v) : Tok m H ι) := by
  obtain ⟨hy, hc⟩ := hc
  have e1 : F.len i U X s(v, y) = distLabel (F.lb i U X v) (F.f₀ y) := by
    show distLabel (over F.f₀ (F.Z i) (F.lb i U X) v) (over F.f₀ (F.Z i) (F.lb i U X) y) = _
    rw [over_in hv, over_out h hy]
  have hm := (F.lb i U X v).isLt
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, j, h2, h3⟩
  · have e2 : F.len i U X s(v, y) = (F.lb i U X v).val := by
      rw [e1]; unfold distLabel; rw [h3]; omega
    rw [e2]
    refine ⟨rfl, ?_⟩
    simp only [tv, if_pos h1, Colours.own, if_pos h2]
    rw [ob_fin]
    exact mem_insert_of_mem (mem_singleton_self _)
  · have h4 := hO.2 v hv h1 j h2
    have h5 : F.C.elig j (F.lb i U X v) := h4
    have h6 := Nat.mod_le (F.lb i U X v).val F.C.B
    have e2 : F.len i U X s(v, y) = (F.C.low j (F.lb i U X v)).val := by
      rw [e1]
      show _ = (F.lb i U X v).val - F.C.a j
      unfold distLabel; rw [h3]; omega
    rw [e2]
    refine ⟨h5.low_val.1, ?_⟩
    simp only [tv, if_neg h1, h2, Option.elim, Colours.own]
    rw [ob_fin]
    exact mem_insert_of_mem (mem_singleton_self _)

omit [Fintype ι] [DecidableEq ι] in
/-- Every new edge has an atom in the block of its length. -/
theorem witness (h : F.Fit r) (hO : F.Ok i U X) {a : Sym2 (Fin (m+1))} (ha : a ∈ F.new i) :
    (Sum.inr a ∈ F.atoms i ∧ F.len i U X a = F.num i U X (.inr a)) ∨
      ∃ v ∈ F.Z i, ∃ y, a = s(v, y) ∧ F.cov v y ∧ Sum.inl v ∈ F.atoms i ∧
        F.len i U X a / F.C.B = F.num i U X (.inl v) / F.C.B := by
  by_cases hf : a ∈ F.free i
  · exact Or.inl ⟨inr_mem_disjSum.2 hf, rfl⟩
  · have h1 : ∃ v ∈ F.Z i, ∃ y, a = s(v, y) ∧ F.cov v y := by
      by_contra h2
      exact hf (mem_filter.2 ⟨ha, h2⟩)
    obtain ⟨v, hv, y, rfl, hc⟩ := h1
    exact Or.inr ⟨v, hv, y, rfl, hc, inl_mem_disjSum.2 hv, (cov_len h hO hv hc).1⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Distinct new edges have distinct lengths. -/
theorem len_inj (h : F.Fit r) (hO : F.Ok i U X) {a b : Sym2 (Fin (m+1))} (ha : a ∈ F.new i)
    (hb : b ∈ F.new i) (he : F.len i U X a = F.len i U X b) : a = b := by
  have adj {v y} (hv : s(v, y) ∈ F.new i) : F.G.Adj v y := (mem_internal.1 (mem_sdiff.1 hv).1).1
  rcases witness h hO ha with ⟨h1, h2⟩ | ⟨v, hv, y, rfl, hc, h1, h2⟩ <;>
    rcases witness h hO hb with ⟨h3, h4⟩ | ⟨v', hv', y', rfl, hc', h3, h4⟩
  · by_contra hne
    exact hO.1 _ h1 _ h3 (fun h5 => hne (Sum.inr.inj h5)) (by rw [← h2, ← h4, he])
  · exact absurd (by rw [← h2, ← h4, he]) (hO.1 _ h1 _ h3 Sum.inr_ne_inl)
  · exact absurd (by rw [← h2, ← h4, he]) (hO.1 _ h1 _ h3 Sum.inl_ne_inr)
  · have h5 : v = v' := by
      by_contra hne
      exact hO.1 _ h1 _ h3 (fun h5 => hne (Sum.inl.inj h5)) (by rw [← h2, ← h4, he])
    subst h5
    rw [h.one i v hv y hc.1 y' hc'.1 (adj ha) (adj hb)]

omit [Fintype ι] [DecidableEq ι] in
theorem valid (h : F.Fit r) (hφ : F.φ i U ≠ 0) (hO : F.Ok i U X) :
    Valid F.G (F.Y₀ ∪ F.Z i) (over F.f₀ (F.Z i) (F.lb i U X)) where
  inj u hu v hv he := by
    have out {u v} (hu : u ∈ F.Y₀) (hv : v ∈ F.Z i) (he : over F.f₀ (F.Z i) (F.lb i U X) u =
        over F.f₀ (F.Z i) (F.lb i U X) v) : False := by
      rw [over_out h hu, over_in hv] at he
      exact h.awayL i U hφ X v hv (mem_image.2 ⟨u, hu, he⟩)
    rcases mem_union.1 (mem_coe.1 hu) with hu | hu <;> rcases mem_union.1 (mem_coe.1 hv) with hv | hv
    · rw [over_out h hu, over_out h hv] at he
      exact h.base.inj (mem_coe.2 hu) (mem_coe.2 hv) he
    · exact (out hu hv he).elim
    · exact (out hv hu he.symm).elim
    · rw [over_in hu, over_in hv] at he
      by_contra hne
      refine hO.1 _ (inl_mem_disjSum.2 hu) _ (inl_mem_disjSum.2 hv) (fun h5 => hne (Sum.inl.inj h5)) ?_
      show (F.lb i U X u).val / _ = (F.lb i U X v).val / _
      rw [he]
  diff a ha b hb he := by
    have hold {a} (ha : a ∈ internal F.G F.Y₀) : partialLength (over F.f₀ (F.Z i) (F.lb i U X)) a =
        partialLength F.f₀ a := same_length F.G (fun v hv => over_out h (mem_coe.1 hv)) ha
    by_cases h1 : a ∈ internal F.G F.Y₀ <;> by_cases h2 : b ∈ internal F.G F.Y₀
    · rw [hold h1, hold h2] at he
      exact h.base.diff (mem_coe.2 h1) (mem_coe.2 h2) he
    · refine (h.awayD i U hφ X b (mem_sdiff.2 ⟨mem_coe.1 hb, h2⟩) ?_).elim
      show partialLength _ b ∈ _
      rw [← he, hold h1]; exact mem_image_of_mem _ h1
    · refine (h.awayD i U hφ X a (mem_sdiff.2 ⟨mem_coe.1 ha, h1⟩) ?_).elim
      show partialLength _ a ∈ _
      rw [he, hold h2]; exact mem_image_of_mem _ h2
    · exact len_inj h hO (mem_sdiff.2 ⟨mem_coe.1 ha, h1⟩) (mem_sdiff.2 ⟨mem_coe.1 hb, h2⟩) he

/-- Collision-free placements with positive weight. -/
abbrev E (F : Fam m H n w I ι) : Type :=
  {e : I × Fin n × (Fin (m+1) → Fin w) // F.φ e.1 e.2.1 ≠ 0 ∧ F.Ok e.1 e.2.1 e.2.2}

def s (F : Fam m H n w I ι) (e : F.E) : Finset (Tok m H ι) := F.toks e.1.1 e.1.2.1 e.1.2.2
def z (F : Fam m H n w I ι) (e : F.E) : Finset (Fin (m+1)) := F.Z e.1.1
def g (F : Fam m H n w I ι) (e : F.E) : Fin (m+1) → Fin (m+1) := F.lb e.1.1 e.1.2.1 e.1.2.2

omit [Fintype ι] [DecidableEq ι] in
theorem tv_own (v x : Fin (m+1)) : ((1, x) : Nm m) ∈ F.C.own (F.tv v x : Tok m H ι) := by
  unfold tv
  split
  · simp only [Colours.own]; split
    · exact mem_insert_self _ _
    · exact mem_singleton_self _
  · cases F.ct v with
    | none => exact mem_singleton_self _
    | some j => exact mem_insert_self _ _

omit [Fintype ι] in
theorem pieces (h : F.Fit r) : Pieces F.C F.G F.Λ F.par F.Y₀ F.f₀ F.s F.z F.g where
  base := h.base
  sub₀ := h.sub₀
  zero := h.zero
  par₀ := h.par₀
  sub e := h.sub _
  out e := h.out _
  ok e := valid h e.2.1 e.2.2
  lab e v hv := ⟨_, mem_insert_of_mem (mem_image_of_mem _ (inl_mem_disjSum.2 hv)), tv_own _ _⟩
  len e d hd := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
    by_cases hf : a ∈ F.free e.1.1
    · exact ⟨_, mem_insert_of_mem (mem_image_of_mem _ (inr_mem_disjSum.2 hf)), mem_singleton_self _⟩
    · have h1 : ∃ v ∈ F.Z e.1.1, ∃ y, a = s(v, y) ∧ F.cov v y := by
        by_contra h2
        exact hf (mem_filter.2 ⟨ha, h2⟩)
      obtain ⟨v, hv, y, rfl, hc⟩ := h1
      exact ⟨_, mem_insert_of_mem (mem_image_of_mem _ (inl_mem_disjSum.2 hv)),
        (cov_len h e.2.2 hv hc).2⟩
  par e v hv hp := by
    refine mem_insert_of_mem (mem_image.2 ⟨.inl (F.par v), inl_mem_disjSum.2 hp, ?_⟩)
    exact if_pos (mem_image_of_mem _ hv)
  sep e e' hd := h.sep _ _ fun he => disjoint_left.1 hd (mem_insert_self _ _)
    (by unfold s toks; rw [he]; exact mem_insert_self _ _)

end Fam
end LargeTrees.Place

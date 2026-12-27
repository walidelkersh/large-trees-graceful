import LargeTrees.Place.FamilyNumbers

/-!
# Joining two families over the same start

`Env`: tree, removed leaves, start and colours. `Part`: pieces with positions and weights. The conditions and the loads
of `S.join S'` follow from those of the two parts.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- Tree, removed leaves and start. -/
structure Env (m H : ℕ) where
  C : Colours m H
  G : SimpleGraph (Fin (m+1))
  Λ : Finset (Fin (m+1))
  par : Fin (m+1) → Fin (m+1)
  Y₀ : Finset (Fin (m+1))
  f₀ : Fin (m+1) → Fin (m+1)
  ct : Fin (m+1) → Option (Fin H)

/-- Pieces with positions and weights. -/
structure Part (m n : ℕ) (I ι : Type) where
  Z : I → Finset (Fin (m+1))
  P : I → Fin n → Fin (m+1) → ℕ
  φ : I → Fin n → ℝ
  κ : I → ι
  step : I → ℕ

variable {m H n w : ℕ} {I I' ι ι' : Type}

/-- Distinguished parents. -/
def Env.PI (E : Env m H) : Finset (Fin (m+1)) := E.Λ.image E.par

def Env.fam (E : Env m H) (w : ℕ) (S : Part m n I ι) : Fam m H n w I ι where
  C := E.C
  G := E.G
  Λ := E.Λ
  par := E.par
  Y₀ := E.Y₀
  f₀ := E.f₀
  Z := S.Z
  P := S.P
  φ := S.φ
  κ := S.κ
  step := S.step
  ct := E.ct

def Part.join (S : Part m n I ι) (S' : Part m n I' ι') : Part m n (I ⊕ I') (ι ⊕ ι') where
  Z := Sum.elim S.Z S'.Z
  P := Sum.elim S.P S'.P
  φ := Sum.elim S.φ S'.φ
  κ := Sum.map S.κ S'.κ
  step := Sum.elim S.step S'.step

variable {E : Env m H} {S : Part m n I ι} {S' : Part m n I' ι'} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype I] [Fintype I']

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem join_LV (T : Fin (m+1) → Prop) (x : ℕ) :
    (E.fam w (S.join S')).LV T x = (E.fam w S).LV T x + (E.fam w S').LV T x := by
  unfold Fam.LV
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem join_LD (hw : 0 < w) (d : ℕ) :
    (E.fam w (S.join S')).LD hw (E.fam w (S.join S')).new d =
      (E.fam w S).LD hw (E.fam w S).new d + (E.fam w S').LD hw (E.fam w S').new d := by
  unfold Fam.LD
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
theorem join_sum (g : I ⊕ I' → ℝ) : ∑ i, ∑ U, (S.join S').φ i U * g i =
    ∑ i, ∑ U, S.φ i U * g (.inl i) + ∑ i, ∑ U, S'.φ i U * g (.inr i) := Fintype.sum_sum_type _

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype I] [Fintype I'] in
theorem join_fit {r : ℕ} (h : (E.fam w S).Fit r) (h' : (E.fam w S').Fit r)
    (hs : ∀ i i', Disjoint (S.Z i) (S'.Z i') ∧ ∀ u ∈ S.Z i, ∀ v ∈ S'.Z i', ¬ E.G.Adj u v) :
    (E.fam w (S.join S')).Fit r where
  base := h.base
  sub₀ := h.sub₀
  zero := h.zero
  par₀ := h.par₀
  sub i := by rcases i with i | i; exacts [h.sub i, h'.sub i]
  out i := by rcases i with i | i; exacts [h.out i, h'.out i]
  rk i := by rcases i with i | i; exacts [h.rk i, h'.rk i]
  stp i := by rcases i with i | i; exacts [h.stp i, h'.stp i]
  one i := by rcases i with i | i; exacts [h.one i, h'.one i]
  fit i := by rcases i with i | i; exacts [h.fit i, h'.fit i]
  awayL i := by rcases i with i | i; exacts [h.awayL i, h'.awayL i]
  awayD i := by rcases i with i | i; exacts [h.awayD i, h'.awayD i]
  gap i := by rcases i with i | i; exacts [h.gap i, h'.gap i]
  sep i i' hne := by
    rcases i with i | i <;> rcases i' with i' | i'
    · exact h.sep i i' fun he => hne (congrArg Sum.inl he)
    · exact hs i i'
    · exact ⟨(hs i' i).1.symm, fun u hu v hv ha => (hs i' i).2 v hv u hu ha.symm⟩
    · exact h'.sep i i' fun he => hne (congrArg Sum.inr he)
  nn i := by rcases i with i | i; exacts [h.nn i, h'.nn i]

omit [Fintype ι] [Fintype ι'] in
theorem join_spread {K₀ K₁ K₁' K₂ K ν ν' : ℝ} (h : (E.fam w S).Spread K₀ K₁ K₂ K ν)
    (h' : (E.fam w S').Spread K₀ K₁' K₂ K ν') : (E.fam w (S.join S')).Spread K₀ (K₁+K₁') K₂ K (ν+ν') where
  phi i := by rcases i with i | i; exacts [h.phi i, h'.phi i]
  card := by
    rw [Fintype.card_sum]; push_cast
    linarith only [h.card, h'.card]
  dup k := by
    rcases k with k | k
    · refine le_trans (Nat.cast_le.2 ?_) (h.dup k)
      rw [← card_map ⟨Sum.inl, Sum.inl_injective⟩ (β:=I ⊕ I')]
      refine card_le_card fun i hi => ?_
      have hi := (mem_filter.1 hi).2
      rcases i with i | i
      · exact mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ _, Sum.inl.inj hi⟩, rfl⟩
      · exact absurd hi Sum.inr_ne_inl
    · refine le_trans (Nat.cast_le.2 ?_) (h'.dup k)
      rw [← card_map ⟨Sum.inr, Sum.inr_injective⟩ (β:=I ⊕ I')]
      refine card_le_card fun i hi => ?_
      have hi := (mem_filter.1 hi).2
      rcases i with i | i
      · exact absurd hi Sum.inl_ne_inr
      · exact mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ _, Sum.inr.inj hi⟩, rfl⟩
  win i := by rcases i with i | i; exacts [h.win i, h'.win i]
  con y hy := by
    have h1 : (univ.filter fun z : (I ⊕ I') × Fin (m+1) => z.2 ∈ (E.fam w (S.join S')).Z z.1 ∧
        s(z.2, y) ∈ (E.fam w (S.join S')).free z.1) ⊆
        ((univ.filter fun z : I × Fin (m+1) => z.2 ∈ (E.fam w S).Z z.1 ∧ s(z.2, y) ∈ (E.fam w S).free z.1).image
          fun z => ((.inl z.1, z.2) : (I ⊕ I') × Fin (m+1))) ∪
        ((univ.filter fun z : I' × Fin (m+1) => z.2 ∈ (E.fam w S').Z z.1 ∧ s(z.2, y) ∈ (E.fam w S').free z.1).image
          fun z => ((.inr z.1, z.2) : (I ⊕ I') × Fin (m+1))) := by
      rintro ⟨i, v⟩ hz
      have hz := (mem_filter.1 hz).2
      rcases i with i | i
      · exact mem_union_left _ (mem_image.2 ⟨(i, v), mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(i, v), mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    have h3 := (Nat.cast_le (α:=ℝ)).2 h2
    push_cast at h3
    have h4 := h.con y hy
    have h5 := h'.con y hy
    refine h3.trans ?_
    rw [add_mul]
    exact add_le_add h4 h5

omit [Fintype ι] in
theorem Fam.Spread.up {F : Fam m H n w I ι} {K₀ K₁ K₂ K ν K₀' K₁' K₂' K' ν' : ℝ} (h : F.Spread K₀ K₁ K₂ K ν)
    (h0 : K₀ ≤ K₀') (h1 : K₁ ≤ K₁') (h2 : K₂ ≤ K₂') (h3 : K ≤ K') (h4 : ν ≤ ν') : F.Spread K₀' K₁' K₂' K' ν' where
  phi i U := (h.phi i U).trans (div_le_div_of_nonneg_right h0 (Nat.cast_nonneg _))
  card := h.card.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  dup k := (h.dup k).trans h2
  win i a ha d := (h.win i a ha d).trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  con y hy := (h.con y hy).trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))

end LargeTrees.Place

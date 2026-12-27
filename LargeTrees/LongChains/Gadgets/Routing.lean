import LargeTrees.LongChains.Flow.FromCuts
import LargeTrees.LongChains.Start.LiftQuotient
import LargeTrees.LongChains.Start.NearHighDegree

/-!
# Classes 3/4: gadgets and routing before the labelling

`V` packets with units `own`, `Γ` gadgets with centre `ctr` and sides `sd`. A placement `pos` is *neat* if the sides of every gadget stand next to its centre.
**`dem_le`**: the demand of a unit is the one computed from the gadgets, up to `2e` (the shift `b` cancels between the two sides of a gadget, which lie in one unit).
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {H : ℕ} {V Γ ι κ : Type} [Fintype V] [Fintype Γ] [Fintype ι] [Fintype κ]

/-- Gadgets: pairwise disjoint triples. -/
structure Gads (ctr : Γ → V) (sd : Γ → Bool → V) : Prop where
  inj : Function.Injective ctr
  sinj : ∀ γ σ γ' σ', sd γ σ = sd γ' σ' → γ = γ' ∧ σ = σ'
  cs : ∀ γ γ' σ, ctr γ ≠ sd γ' σ

/-- The sides of every gadget stand next to its centre. -/
structure Neat (H : ℕ) (ctr : Γ → V) (sd : Γ → Bool → V) (pos : V → ℕ) : Prop where
  inj : Function.Injective pos
  lt : ∀ v, pos v < H
  sur : ∀ j < H, ∃ v, pos v = j
  nx : ∀ γ, ∃ σ, pos (sd γ σ) + 1 = pos (ctr γ) ∧ pos (sd γ !σ) = pos (ctr γ) + 1

/-- Units in the order of the depths. -/
def Ord (own : V → ι) (pos : V → ℕ) (u : ℕ → ι) : Prop := ∀ v, u (pos v) = own v

/-- Boundary between the centre of `γ` and its side `σ`. -/
def bd (ctr : Γ → V) (sd : Γ → Bool → V) (pos : V → ℕ) (γ : Γ) (σ : Bool) : ℕ := max (pos (ctr γ)) (pos (sd γ σ))

noncomputable def bds (ctr : Γ → V) (sd : Γ → Bool → V) (pos : V → ℕ) (Λ : Finset Γ) : Finset ℕ := (Λ ×ˢ univ).image fun x => bd ctr sd pos x.1 x.2

variable {own : V → ι} {sh : ι → Prop} {cl : ι → κ} {ctr : Γ → V} {sd : Γ → Bool → V} {pos : V → ℕ} {u : ℕ → ι} {Λ : Finset Γ} {lam B : ℕ}

omit [Fintype V] [Fintype Γ] in
theorem Neat.bd_spec (hn : Neat H ctr sd pos) (γ : Γ) (σ : Bool) :
    0 < bd ctr sd pos γ σ ∧ bd ctr sd pos γ σ < H ∧ ((pos (ctr γ) = bd ctr sd pos γ σ ∧ pos (sd γ σ) + 1 = bd ctr sd pos γ σ) ∨ (pos (ctr γ) + 1 = bd ctr sd pos γ σ ∧ pos (sd γ σ) = bd ctr sd pos γ σ)) := by
  obtain ⟨τ, h1, h2⟩ := hn.nx γ
  have h3 := hn.lt (ctr γ); have h4 := hn.lt (sd γ σ)
  unfold bd
  by_cases h : σ = τ
  · subst h; omega
  · have : σ = !τ := by revert h; cases σ <;> cases τ <;> simp
    subst this; omega

omit [Fintype V] [Fintype Γ] in
theorem Neat.bd_inj (hg : Gads ctr sd) (hn : Neat H ctr sd pos) {γ γ' : Γ} {σ σ' : Bool} (h : bd ctr sd pos γ σ = bd ctr sd pos γ' σ') : γ = γ' ∧ σ = σ' := by
  have a := (hn.bd_spec γ σ).2.2; have a' := (hn.bd_spec γ' σ').2.2
  rw [h] at a
  rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases a' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hg.sinj _ _ _ _ (hn.inj (by omega))
  · exact absurd (hn.inj (a1.trans b2.symm)) (hg.cs _ _ _)
  · exact absurd (hn.inj (b1.trans a2.symm)) (hg.cs _ _ _)
  · exact hg.sinj _ _ _ _ (hn.inj (by omega))

omit [Fintype V] [Fintype Γ] in
omit [Fintype ι] in
/-- A property of the two units at a boundary, read off the gadget. -/
theorem Neat.bd_units (hn : Neat H ctr sd pos) (hu : Ord own pos u) (γ : Γ) (σ : Bool) :
    (u (bd ctr sd pos γ σ) = own (ctr γ) ∧ u (bd ctr sd pos γ σ - 1) = own (sd γ σ)) ∨ (u (bd ctr sd pos γ σ - 1) = own (ctr γ) ∧ u (bd ctr sd pos γ σ) = own (sd γ σ)) := by
  rcases (hn.bd_spec γ σ).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by rw [← h1]; exact hu _, by rw [show bd ctr sd pos γ σ - 1 = pos (sd γ σ) by omega]; exact hu _⟩
  · right; exact ⟨by rw [show bd ctr sd pos γ σ - 1 = pos (ctr γ) by omega]; exact hu _, by rw [← h2]; exact hu _⟩

omit [Fintype V] [Fintype Γ] in
/-- Counting gadgets by boundaries. -/
theorem Neat.card_bds (hg : Gads ctr sd) (hn : Neat H ctr sd pos) {Q : Γ → Prop} [DecidablePred Q] {R : ℕ → Prop} [DecidablePred R] (h : ∀ γ ∈ Λ, Q γ → ∃ σ, R (bd ctr sd pos γ σ)) :
    (Λ.filter Q).card ≤ ((bds ctr sd pos Λ).filter R).card := by
  have h' : ∀ γ : Γ, ∃ σ, γ ∈ Λ → Q γ → R (bd ctr sd pos γ σ) := fun γ => by
    by_cases h1 : γ ∈ Λ ∧ Q γ
    · obtain ⟨σ, hσ⟩ := h γ h1.1 h1.2; exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨true, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose σ hσ using h'
  refine card_le_card_of_injOn (fun γ => bd ctr sd pos γ (σ γ)) (fun γ hγ => ?_) fun γ _ γ' _ e => (hn.bd_inj hg e).1
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hγ)
  exact mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨(γ, σ γ), mem_product.2 ⟨h1, mem_univ _⟩, rfl⟩, hσ γ h1 h2⟩)

omit [Fintype V] [Fintype Γ] in
theorem Neat.disj_bds (hg : Gads ctr sd) (hn : Neat H ctr sd pos) {Λ' : Finset Γ} (h : Disjoint Λ Λ') : Disjoint (bds ctr sd pos Λ) (bds ctr sd pos Λ') := by
  refine disjoint_left.2 fun j h1 h2 => ?_
  obtain ⟨⟨γ, σ⟩, h3, e⟩ := mem_image.1 h1
  obtain ⟨⟨γ', σ'⟩, h4, e'⟩ := mem_image.1 h2
  exact disjoint_left.1 h (mem_product.1 h3).1 ((hn.bd_inj hg (e.trans e'.symm)).1 ▸ (mem_product.1 h4).1)

/-! ### Demands -/

/-- Extra size of the packet `v`: `W - d` if it is a side of the gadget of a short packet. -/
noncomputable def extra (W : ℤ) (own : V → ι) (sh : ι → Prop) (d : ι → ℤ) (ctr : Γ → V) (sd : Γ → Bool → V) (v : V) : ℤ :=
  ∑ x ∈ (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))), (W - d (own (ctr x.1)))

/-- Demand computed before the placement. -/
noncomputable def need (W : ℤ) (own : V → ι) (S : ι → ℤ) (sh : ι → Prop) (d : ι → ℤ) (ctr : Γ → V) (sd : Γ → Bool → V) (i : ι) : ℤ :=
  S i - ∑ v ∈ univ.filter (own · = i), (2*W + 1 + extra W own sh d ctr sd v)

variable {W e b : ℤ} {S : ι → ℤ} {d : ι → ℤ}

/-- Effect of the shift `b` on the side `σ` of a gadget with short centre; the two sides cancel. -/
noncomputable def bsg (b : ℤ) (ctr : Γ → V) (sd : Γ → Bool → V) (pos : V → ℕ) (x : Γ × Bool) : ℤ := if pos (sd x.1 x.2) < pos (ctr x.1) then (-1)^(pos (ctr x.1))*(2*b) else -((-1)^(pos (ctr x.1))*(2*b))

omit [Fintype V] [Fintype Γ] in
theorem Neat.bsg_add (hn : Neat H ctr sd pos) (b : ℤ) (γ : Γ) : bsg b ctr sd pos (γ, true) + bsg b ctr sd pos (γ, false) = 0 := by
  obtain ⟨τ, h1, h2⟩ := hn.nx γ
  unfold bsg
  cases τ
  · have h2 : pos (sd γ true) = pos (ctr γ) + 1 := h2
    show (if pos (sd γ true) < pos (ctr γ) then _ else _) + (if pos (sd γ false) < pos (ctr γ) then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega)]; ring
  · have h2 : pos (sd γ false) = pos (ctr γ) + 1 := h2
    show (if pos (sd γ true) < pos (ctr γ) then _ else _) + (if pos (sd γ false) < pos (ctr γ) then _ else _) = _
    rw [if_pos (by omega), if_neg (by omega)]; ring

omit [Fintype V] in
omit [Fintype ι] in
/-- Size of an ordinary packet. -/
theorem Neat.base_eq (hg : Gads ctr sd) (hn : Neat H ctr sd pos) (hu : Ord own pos u) (hc : ∀ v, sh (own v) → ∃ γ, ctr γ = v) (v : V) :
    base H W e b (fun j => sh (u j)) (fun j => d (u j)) (pos v) = 2*W + 1 + extra W own sh d ctr sd v + (if pos v = 0 then 2*e else 0) +
      ∑ x ∈ (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))), bsg b ctr sd pos x := by
  have hw : 2*wdt W e (pos v) + 1 = 2*W + 1 + if pos v = 0 then 2*e else 0 := by unfold wdt; split_ifs <;> ring
  have hs : ∀ j < H, sh (u j) → (j + 1 = pos v ∨ pos v + 1 = j) → ∃ γ σ, sd γ σ = v ∧ sh (own (ctr γ)) ∧ pos (ctr γ) = j := fun j hj h1 h2 => by
    obtain ⟨w, rfl⟩ := hn.sur j hj
    rw [hu w] at h1
    obtain ⟨γ, rfl⟩ := hc w h1
    obtain ⟨τ, h3, h4⟩ := hn.nx γ
    rcases h2 with h2 | h2
    · exact ⟨γ, !τ, hn.inj (by omega), h1, rfl⟩
    · exact ⟨γ, τ, hn.inj (by omega), h1, rfl⟩
  unfold base
  rw [hw]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = if pos v = 0 then 2*e else 0 := ⟨_, rfl⟩
  rw [← hz]
  by_cases h : ∃ γ σ, sd γ σ = v ∧ sh (own (ctr γ))
  · obtain ⟨γ, σ, h1, h2⟩ := h
    have h0 : (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))) = {(γ, σ)} := by
      ext ⟨γ', σ'⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => hg.sinj _ _ _ _ (h.1.trans h1.symm), fun h => by rw [h.1, h.2]; exact ⟨h1, h2⟩⟩
    have h3 : extra W own sh d ctr sd v = W - d (own (ctr γ)) := by unfold extra; rw [h0, sum_singleton]
    have h4 : ∀ j < H, sh (u j) → (j + 1 = pos v ∨ pos v + 1 = j) → j = pos (ctr γ) := fun j hj k1 k2 => by
      obtain ⟨γ', σ', k3, -, k4⟩ := hs j hj k1 k2
      rw [← k4, (hg.sinj _ _ _ _ (k3.trans h1.symm)).1]
    have h5 := hn.lt (ctr γ)
    have h6 : sh (u (pos (ctr γ))) := by rw [hu]; exact h2
    have e9 : (fun j => d (u j)) (pos (ctr γ)) = d (own (ctr γ)) := by show d (u _) = _; rw [hu]
    rw [h3, h0, sum_singleton]
    unfold bsg
    show _ = _ + (if pos (sd γ σ) < pos (ctr γ) then (-1)^(pos (ctr γ))*(2*b) else -((-1)^(pos (ctr γ))*(2*b)))
    rcases (hn.bd_spec γ σ).2.2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [h1] at k2
      have k3 : pos v + 1 = pos (ctr γ) := k2.trans k1.symm
      rw [if_neg (fun h => by have := h4 _ (by omega) h.2 (Or.inl (by omega)); omega), if_pos ⟨by omega, by rw [k3]; exact h6⟩, k3, e9, h1, if_pos (by omega), ← k3, pow_succ]
      ring
    · rw [h1] at k2
      have k3 : pos (ctr γ) + 1 = pos v := k1.trans k2.symm
      have k4 : pos v - 1 = pos (ctr γ) := by omega
      rw [if_pos ⟨by omega, by rw [k4]; exact h6⟩, if_neg (fun h => by have := h4 _ h.1 h.2 (Or.inr rfl); omega), k4, e9, h1, if_neg (by omega), ← k3, pow_succ]
      ring
  · have h0 : (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))) = ∅ := filter_eq_empty_iff.2 fun x _ hx => h ⟨x.1, x.2, hx⟩
    have h3 : extra W own sh d ctr sd v = 0 := by unfold extra; rw [h0, sum_empty]
    have hv := hn.lt v
    rw [h3, h0, sum_empty, if_neg (fun k => ?_), if_neg (fun k => ?_)]
    · ring
    · obtain ⟨γ, σ, k1, k2, -⟩ := hs _ k.1 k.2 (Or.inr rfl); exact h ⟨γ, σ, k1, k2⟩
    · obtain ⟨γ, σ, k1, k2, -⟩ := hs _ (by omega) k.2 (Or.inl (by omega)); exact h ⟨γ, σ, k1, k2⟩
omit [Fintype ι] in
theorem Neat.dem_le (hg : Gads ctr sd) (hn : Neat H ctr sd pos) (hu : Ord own pos u) (he : 0 ≤ e) (hc : ∀ v, sh (own v) → ∃ γ, ctr γ = v) (ht : ∀ γ, sh (own (ctr γ)) → own (sd γ true) = own (sd γ false)) (i : ι) :
    |dem H W e b u S sh d i - need W own S sh d ctr sd i| ≤ 2*e ∧ ((range H).filter (u · = i)).card = (univ.filter (own · = i)).card := by
  have h1 : (range H).filter (u · = i) = (univ.filter (own · = i)).image pos := by
    ext j; simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; obtain ⟨v, rfl⟩ := hn.sur j h1; exact ⟨v, (hu v).symm.trans h2, rfl⟩
    · rintro ⟨v, h1, rfl⟩; exact ⟨hn.lt v, (hu v).trans h1⟩
  have h2 : ((range H).filter (u · = i)).card = (univ.filter (own · = i)).card := by rw [h1]; exact card_image_of_injective _ hn.inj
  refine ⟨?_, h2⟩
  have h3 : dem H W e b u S sh d i = need W own S sh d ctr sd i - ∑ v ∈ univ.filter (own · = i), (base H W e b (fun j => sh (u j)) (fun j => d (u j)) (pos v) - (2*W + 1 + extra W own sh d ctr sd v)) := by
    unfold dem need
    rw [h1, sum_image fun a _ a' _ h => hn.inj h, sum_sub_distrib]; ring
  have h4 : ∑ v ∈ univ.filter (own · = i), ∑ x ∈ (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))), bsg b ctr sd pos x = 0 := by
    have h5 : ∀ v, ∑ x ∈ (univ : Finset (Γ × Bool)).filter (fun x => sd x.1 x.2 = v ∧ sh (own (ctr x.1))), bsg b ctr sd pos x = ∑ x : Γ × Bool, if sd x.1 x.2 = v ∧ sh (own (ctr x.1)) then bsg b ctr sd pos x else 0 := fun v => sum_filter _ _
    rw [sum_congr rfl fun v _ => h5 v, sum_comm, Fintype.sum_prod_type]
    refine sum_eq_zero fun γ _ => ?_
    have h6 (σ : Bool) : ∑ v ∈ univ.filter (own · = i), (if sd γ σ = v ∧ sh (own (ctr γ)) then bsg b ctr sd pos (γ, σ) else 0) = if own (sd γ σ) = i ∧ sh (own (ctr γ)) then bsg b ctr sd pos (γ, σ) else 0 := by
      by_cases k : own (sd γ σ) = i ∧ sh (own (ctr γ))
      · rw [if_pos k, sum_eq_single (sd γ σ) (fun v _ hv => if_neg fun h => hv h.1.symm) fun h => absurd (mem_filter.2 ⟨mem_univ _, k.1⟩ : sd γ σ ∈ univ.filter (own · = i)) h, if_pos ⟨rfl, k.2⟩]
      · rw [if_neg k]; exact sum_eq_zero fun v hv => if_neg fun h => k ⟨by rw [h.1]; exact (mem_filter.1 hv).2, h.2⟩
    rw [Fintype.sum_bool]
    refine (congrArg₂ (· + ·) (h6 true) (h6 false)).trans ?_
    by_cases k : sh (own (ctr γ))
    · rw [ht γ k]
      by_cases k' : own (sd γ false) = i
      · rw [if_pos ⟨k', k⟩, if_pos ⟨k', k⟩]; exact hn.bsg_add b γ
      · rw [if_neg fun h => k' h.1, if_neg fun h => k' h.1, add_zero]
    · rw [if_neg fun h => k h.2, if_neg fun h => k h.2, add_zero]
  have h7 : ∑ v ∈ univ.filter (own · = i), (base H W e b (fun j => sh (u j)) (fun j => d (u j)) (pos v) - (2*W + 1 + extra W own sh d ctr sd v)) = ∑ v ∈ univ.filter (own · = i), if pos v = 0 then 2*e else 0 := by
    refine Eq.trans ?_ ((congrArg (∑ v ∈ univ.filter (own · = i), (if pos v = 0 then 2*e else 0) + ·) h4).trans (add_zero _))
    beta_reduce
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [hn.base_eq hg hu hc v]; ring
  rw [h3, h7, sub_sub_cancel_left, abs_neg, ← sum_filter, sum_const, nsmul_eq_mul, abs_of_nonneg (by positivity)]
  have h8 : ((univ.filter (own · = i)).filter fun v => pos v = 0).card ≤ 1 := card_le_one.2 fun v hv w hw => hn.inj ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm)
  have h9 : (((univ.filter (own · = i)).filter fun v => pos v = 0).card : ℤ) ≤ 1 := by exact_mod_cast h8
  calc _ ≤ 1*(2*e) := mul_le_mul_of_nonneg_right h9 (by linarith)
    _ = _ := one_mul _
/-! ### Routing: the cut condition for the gadgets -/

/-- Link gadgets of `Λ` that cross the set `T` of units. -/
noncomputable def crG (own : V → ι) (ctr : Γ → V) (sd : Γ → Bool → V) (Λ : Finset Γ) (T : Finset ι) : ℕ := (Λ.filter fun γ => ∃ σ, ¬ (own (ctr γ) ∈ T ↔ own (sd γ σ) ∈ T)).card

/-- The gadgets of `Λ` lie in long units and connect all of them. -/
structure Wide (own : V → ι) (sh : ι → Prop) (ctr : Γ → V) (sd : Γ → Bool → V) (Λ : Finset Γ) : Prop where
  ord : ∀ γ ∈ Λ, ¬ sh (own (ctr γ)) ∧ ∀ σ, ¬ sh (own (sd γ σ))
  con : ∀ T : Finset ι, (∀ i ∈ T, ¬ sh i) → T.Nonempty → (∃ i, ¬ sh i ∧ i ∉ T) → 0 < crG own ctr sd Λ T

omit [Fintype V] [Fintype Γ] in
omit [Fintype ι] in
theorem Wide.sub (h : Wide own sh ctr sd Λ) (hn : Neat H ctr sd pos) (hu : Ord own pos u) : bds ctr sd pos Λ ⊆ bdry H u sh := fun j hj => by
  obtain ⟨⟨γ, σ⟩, h1, rfl⟩ := mem_image.1 hj
  have h2 := h.ord γ (mem_product.1 h1).1
  have h3 := hn.bd_spec γ σ
  refine mem_filter.2 ⟨mem_range.2 h3.2.1, h3.1, ?_⟩
  rcases hn.bd_units hu γ σ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨by rw [e2]; exact h2.2 σ, by rw [e1]; exact h2.1⟩
  · exact ⟨by rw [e1]; exact h2.1, by rw [e2]; exact h2.2 σ⟩

omit [Fintype V] [Fintype Γ] in
omit [Fintype ι] in
theorem Neat.crG_le (hg : Gads ctr sd) (hn : Neat H ctr sd pos) (hu : Ord own pos u) (T : Finset ι) : crG own ctr sd Λ T ≤ ((bds ctr sd pos Λ).filter (Cross u T)).card := by
  refine hn.card_bds hg ?_
  rintro γ - ⟨σ, a3⟩
  refine ⟨σ, ?_⟩
  unfold Cross
  rcases hn.bd_units hu γ σ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; tauto
  · rw [e1, e2]; tauto

omit [Fintype V] [Fintype Γ] [Fintype ι] in
theorem Wide.joins (h : Wide own sh ctr sd Λ) (hg : Gads ctr sd) (hn : Neat H ctr sd pos) (hu : Ord own pos u) : Joins u sh (bds ctr sd pos Λ) := fun T h1 h2 h3 => by
  obtain ⟨j, hj⟩ := card_pos.1 ((h.con T h1 h2 h3).trans_le (hn.crG_le hg hu T))
  exact ⟨j, (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩

/-! ### Plans -/

/-- Everything that is fixed before the placement: start `A, g, EA`, units with chains `C` and packets `K`, links `X`, `Y`, the cut tip, gadgets and routing. -/
structure Plan {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ) (W e b l : ℤ) (own : V → ι) (K : ι → List V) (C : ι → List (Fin n)) (x : ι → Bool → Fin n) (y : ι → Bool → V) (sh : ι → Prop) (d : ι → ℤ)
    (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (X : Multiset ((ι × Bool) × (ι × Bool))) (Y : Multiset ((Fin n × ℤ) × (ι × Bool)))
    (a₀ : Fin n) (z₀ : ι × Bool) (j₀ : ℕ) (ctr : Γ → V) (sd : Γ → Bool → V) (Λ₁ Λ₂ : Finset Γ) (cap : ℕ) : Prop where
  shift : Shifts W e b
  H1 : 1 ≤ H
  -- packets
  mem : ∀ v, v ∈ K (own v)
  own' : ∀ i, ∀ v ∈ K i, own v = i
  nodup : ∀ i, (K i).Nodup
  short : ∀ i, sh i → (d i = 0 ∧ (K i).length = 1 ∧ ((C i).length : ℤ) = 1) ∨ (12 ≤ d i ∧ 64*d i ≤ W ∧ d i % 8 = 4 ∧ (K i).length = 2 ∧ ((C i).length : ℤ) = 2*(2*d i+1))
  group : ∀ i, ¬ sh i → 2 ≤ (K i).length ∧ (((C i).length : ℤ) - (K i).length) % 2 = 0
  total : ∑ i, ((C i).length : ℤ) = H*(2*W+1) + 2*e
  -- gadgets
  gads : Gads ctr sd
  ctrs : ∀ v, sh (own v) → ∃ γ, ctr γ = v
  sides : ∀ γ, sh (own (ctr γ)) → ∀ σ, ¬ sh (own (sd γ σ))
  twin : ∀ γ, sh (own (ctr γ)) → own (sd γ true) = own (sd γ false)
  -- the tree
  path : ∀ i, (C i).Chain' G.Adj
  xf : ∀ i, ∃ m, C i = x i false :: m
  xl : ∀ i, ∃ m, C i = m ++ [x i true]
  yf : ∀ i, ∃ m, K i = y i false :: m
  yl : ∀ i, ∃ m, K i = m ++ [y i true]
  verts : ∑ i, (C i : Multiset (Fin n)) + A.val = univ.val
  l0 : 0 ≤ l
  l1 : l + (H*(2*W+1) + 2*e) ≤ n
  lab : A.val.map g = (Ico 0 l).val + (Ico (l + (H*(2*W+1) + 2*e)) (n:ℤ)).val
  start : ∀ y ∈ EA, y.1 ∈ A ∧ y.2 ∈ A ∧ G.Adj y.1 y.2
  startL : EA.map (fun y => |g y.1 - g y.2|) = (Ico (H*(2*W+1) + 2*e + 1) (n:ℤ)).val
  linkX : ∀ y ∈ X, G.Adj (x y.1.1 y.1.2) (x y.2.1 y.2.2)
  linkY : ∀ y ∈ Y, y.1.1 ∈ A ∧ G.Adj y.1.1 (x y.2.1 y.2.2) ∧ g y.1.1 = l + ((2*W+1)*y.1.2 + e + W/2 + b)
  tip : a₀ ∈ A ∧ G.Adj a₀ (x z₀.1 z₀.2) ∧ |g a₀ - (l + port H W e j₀ b)| = H*(2*W+1) + 2*e
  -- routing
  wd₁ : Wide own sh ctr sd Λ₁
  wd₂ : Wide own sh ctr sd Λ₂
  lkd : Disjoint Λ₁ Λ₂
  cut : ∀ T : Finset ι, (∀ i ∈ T, ¬ sh i) → ∑ i ∈ T, (need W own (fun i => ((C i).length : ℤ)) sh d ctr sd i + (2*e + 8*((univ.filter (own · = i)).card : ℤ))) ≤ 2*cap*crG own ctr sd Λ₁ T ∨
    ∑ i ∈ univ.filter (fun i => ¬ sh i ∧ i ∉ T), (-need W own (fun i => ((C i).length : ℤ)) sh d ctr sd i + (2*e + 8*((univ.filter (own · = i)).card : ℤ))) ≤ 2*cap*crG own ctr sd Λ₁ T
  cap : 100*((cap:ℤ) + 8*(4*(e+12+2*b)+8)) ≤ W

/-- Lengths used by a placement of the packets. -/
def Lens (H : ℕ) {n : ℕ} (K : ι → List V) (y : ι → Bool → V) (X : Multiset ((ι × Bool) × (ι × Bool))) (Y : Multiset ((Fin n × ℤ) × (ι × Bool))) (pos : V → ℕ) : Prop :=
  ∑ i, dl ((K i).map fun v => (rk H (pos v) : ℤ)) + X.map (fun q => |(rk H (pos (y q.1.1 q.1.2)) : ℤ) - rk H (pos (y q.2.1 q.2.2))|) +
    Y.map (fun q : (Fin n × ℤ) × (ι × Bool) => |q.1.2 - (rk H (pos (y q.2.1 q.2.2)) : ℤ)|) = (Ico (1:ℤ) H).val

/-- **A plan with a good placement gives a graceful tree.** -/
theorem Plan.graceful {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {l : ℤ} {K : ι → List V} {C : ι → List (Fin n)} {x : ι → Bool → Fin n} {y : ι → Bool → V}
    {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {X : Multiset ((ι × Bool) × (ι × Bool))} {Y : Multiset ((Fin n × ℤ) × (ι × Bool))}
    {a₀ : Fin n} {z₀ : ι × Bool} {j₀ : ℕ} {Λ₁ Λ₂ : Finset Γ} {cap : ℕ} (h : Plan G H W e b l own K C x y sh d A g EA X Y a₀ z₀ j₀ ctr sd Λ₁ Λ₂ cap)
    (hn : Neat H ctr sd pos) (hz : pos (y z₀.1 z₀.2) = j₀) (hq : Lens H K y X Y pos) : Graceful G := by
  obtain ⟨v₀, -⟩ := hn.sur 0 h.H1
  haveI : Nonempty V := ⟨v₀⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι, Ord own pos u := ⟨fun j => own (Function.invFun pos j), fun v => by show own _ = _; rw [Function.leftInverse_invFun hn.inj v]⟩
  have sh' := h.shift
  have hiso : ∀ v, sh (own v) → ∃ γ σ, ctr γ = v ∧ pos (sd γ σ) + 1 = pos v ∧ pos (sd γ !σ) = pos v + 1 := fun v hv => by
    obtain ⟨γ, rfl⟩ := h.ctrs v hv; obtain ⟨σ, h1, h2⟩ := hn.nx γ; exact ⟨γ, σ, rfl, h1, h2⟩
  have hU : Units H W e b (fun i => (K i).map pos) u (fun i => ((C i).length : ℤ)) sh d :=
    { hW := sh'.hW, h8 := sh'.h8, he := sh'.he, he' := sh'.he', he4 := sh'.he4, hb := sh'.hb, hb4 := sh'.hb4, hb' := sh'.hb', H1 := h.H1
      mem := fun j hj => by obtain ⟨v, rfl⟩ := hn.sur j hj; rw [hu]; exact List.mem_map_of_mem (h.mem v)
      own := fun i j hj => by obtain ⟨v, h1, rfl⟩ := List.mem_map.1 hj; exact ⟨hn.lt v, (hu v).trans (h.own' i v h1)⟩
      nodup := fun i => (h.nodup i).map hn.inj
      short := fun i hi => by simpa only [List.length_map] using h.short i hi
      group := fun i hi => by simpa only [List.length_map] using h.group i hi
      first := fun h1 => by
        obtain ⟨v, hv⟩ := hn.sur 0 h.H1
        rw [← hv, hu] at h1; obtain ⟨γ, σ, -, h2, -⟩ := hiso v h1; omega
      last := fun h1 => by
        obtain ⟨v, hv⟩ := hn.sur (H-1) (by have := h.H1; omega)
        rw [← hv, hu] at h1; obtain ⟨γ, σ, -, -, h2⟩ := hiso v h1; have := hn.lt (sd γ !σ); omega
      iso := fun j hj h1 h2 => by
        obtain ⟨v, rfl⟩ := hn.sur j (by omega)
        rw [hu] at h1; obtain ⟨γ, σ, rfl, -, h3⟩ := hiso v h1
        rw [← h3, hu] at h2; exact h.sides γ h1 _ h2
      total := h.total }
  have e0 : 0 ≤ e := by have := sh'.he; linarith
  have b0 := sh'.hb
  have hR : Routes H W e b u (fun i => ((C i).length : ℤ)) sh d := by
    refine Routes.of_cut (by linarith) h.cap (h.wd₁.sub hn hu) (h.wd₂.sub hn hu) (hn.disj_bds h.gads h.lkd) (h.wd₁.joins h.gads hn hu) (h.wd₂.joins h.gads hn hu) fun T hT => ?_
    have c1 : (crG own ctr sd Λ₁ T : ℤ) ≤ ((bdry H u sh).filter (Cross u T)).card := by
      exact_mod_cast (hn.crG_le h.gads hu T).trans (card_le_card (filter_subset_filter _ (h.wd₁.sub hn hu)))
    have c2 : 2*(cap:ℤ)*crG own ctr sd Λ₁ T ≤ 2*cap*((bdry H u sh).filter (Cross u T)).card := mul_le_mul_of_nonneg_left c1 (by positivity)
    have c3 (i : ι) := hn.dem_le (W := W) (b := b) (S := fun i => ((C i).length : ℤ)) (d := d) h.gads hu e0 h.ctrs h.twin i
    refine (h.cut T hT).imp (fun h1 => (sum_le_sum fun i _ => ?_).trans (h1.trans c2)) fun h1 => (sum_le_sum fun i _ => ?_).trans (h1.trans c2)
    · rw [(c3 i).2]; linarith [(abs_le.1 (c3 i).1).2]
    · rw [(c3 i).2]; linarith [(abs_le.1 (c3 i).1).1]
  refine Lift.graceful hG (x := x) (r := fun i s => pos (y i s)) (A := A) (g := g) (EA := EA) (X := X) (Y := Y) (a₀ := a₀) (z₀ := z₀) (l := l) ?_ hU hR
  exact
    { path := h.path, xf := h.xf, xl := h.xl
      rf := fun i => by obtain ⟨m, hm⟩ := h.yf i; exact ⟨m.map pos, by rw [hm]; rfl⟩
      rl := fun i => by obtain ⟨m, hm⟩ := h.yl i; exact ⟨m.map pos, by rw [hm, List.map_append]; rfl⟩
      verts := h.verts, l0 := h.l0, l1 := h.l1, lab := h.lab, start := h.start, startL := h.startL, linkX := h.linkX, linkY := h.linkY
      tip := ⟨h.tip.1, h.tip.2.1, by rw [hz]; exact h.tip.2.2⟩
      quot := by unfold Lens at hq; rw [← hq]; simp only [List.map_map]; rfl }

/-! ### Placements by ranks -/

/-- Depth of a rank. -/
def ldep (H x : ℕ) : ℕ := if 2*x < H then 2*x else 2*(H-1-x)+1

theorem dep_lt {x : ℕ} (h : x < H) : ldep H x < H := by unfold ldep; split <;> omega
theorem rk_dep {x : ℕ} (h : x < H) : rk H (ldep H x) = x := by unfold ldep rk; split <;> split <;> omega

/-- A labelling of the packets by `0, …, H-1`: the sides of a gadget with centre `x` have the labels `H-x` and `H-1-x`; edges and contacts have the lengths `1, …, H-1`, each once. -/
structure Good (H : ℕ) (ctr : Γ → V) (sd : Γ → Bool → V) (E : Multiset (V × V)) (Y : Multiset (ℤ × V)) (q : V → ℕ) : Prop where
  inj : Function.Injective q
  lt : ∀ v, q v < H
  card : Fintype.card V = H
  mir : ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H
  len : E.map (fun e => |(q e.1 : ℤ) - q e.2|) + Y.map (fun c => |c.1 - (q c.2 : ℤ)|) = (Ico (1:ℤ) H).val

/-- Consecutive packets of a list. -/
def cons2 : List V → Multiset (V × V)
  | a :: b :: L => {(a, b)} + cons2 (b :: L)
  | _ => 0

omit [Fintype V] in
theorem dl_cons2 (f : V → ℤ) : ∀ L : List V, dl (L.map f) = (cons2 L).map fun e => |f e.1 - f e.2|
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have h := dl_cons2 f (b :: L)
    show {|f a - f b|} + dl ((b :: L).map f) = _
    rw [h, cons2, Multiset.map_add, Multiset.map_singleton]

/-- Edges between packets. -/
def packE (K : ι → List V) (y : ι → Bool → V) (X : Multiset ((ι × Bool) × (ι × Bool))) : Multiset (V × V) := ∑ i, cons2 (K i) + X.map fun p => (y p.1.1 p.1.2, y p.2.1 p.2.2)
/-- Contacts of the packets with the start. -/
def packY {n : ℕ} (y : ι → Bool → V) (Y : Multiset ((Fin n × ℤ) × (ι × Bool))) : Multiset (ℤ × V) := Y.map fun p => (p.1.2, y p.2.1 p.2.2)

/-- **A plan and a good labelling of its packets give a graceful tree.** -/
theorem Plan.of_good {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {l : ℤ} {K : ι → List V} {C : ι → List (Fin n)} {x : ι → Bool → Fin n} {y : ι → Bool → V}
    {A : Finset (Fin n)} {g : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {X : Multiset ((ι × Bool) × (ι × Bool))} {Y : Multiset ((Fin n × ℤ) × (ι × Bool))}
    {a₀ : Fin n} {z₀ : ι × Bool} {j₀ : ℕ} {Λ₁ Λ₂ : Finset Γ} {cap : ℕ} (h : Plan G H W e b l own K C x y sh d A g EA X Y a₀ z₀ j₀ ctr sd Λ₁ Λ₂ cap)
    {q : V → ℕ} (hq : Good H ctr sd (packE K y X) (packY y Y) q) (hj : j₀ < H) (hz : q (y z₀.1 z₀.2) = rk H j₀) : Graceful G := by
  have hrk (v) : rk H (ldep H (q v)) = q v := rk_dep (hq.lt v)
  have hinj : Function.Injective fun v => ldep H (q v) := fun v w e => hq.inj (by have := congrArg (rk H) e; simpa only [hrk] using this)
  have hn : Neat H ctr sd fun v => ldep H (q v) :=
    { inj := hinj, lt := fun v => dep_lt (hq.lt v)
      sur := fun j hj => by
        have h1 : (univ.image fun v => ldep H (q v)) = range H := eq_of_subset_of_card_le (fun j hj => by obtain ⟨v, -, rfl⟩ := mem_image.1 hj; exact mem_range.2 (dep_lt (hq.lt v)))
          (by rw [card_range, card_image_of_injective _ hinj, card_univ, hq.card])
        obtain ⟨v, -, e⟩ := mem_image.1 (h1 ▸ mem_range.2 hj); exact ⟨v, e⟩
      nx := fun γ => by
        obtain ⟨σ, h1, h2⟩ := hq.mir γ
        have a1 := hq.lt (ctr γ); have a2 := hq.lt (sd γ σ); have a3 := hq.lt (sd γ !σ)
        have a4 : q (sd γ σ) ≠ q (ctr γ) := fun h3 => h.gads.cs γ γ σ (hq.inj h3).symm
        have a5 : q (sd γ !σ) ≠ q (ctr γ) := fun h3 => h.gads.cs γ γ _ (hq.inj h3).symm
        by_cases h3 : 2*q (ctr γ) < H
        · refine ⟨σ, ?_, ?_⟩ <;> · unfold ldep; split_ifs <;> omega
        · refine ⟨!σ, ?_, ?_⟩
          · unfold ldep; split_ifs <;> omega
          · rw [Bool.not_not]; unfold ldep; split_ifs <;> omega }
  refine h.graceful hG hn ?_ ?_
  · show ldep H (q _) = j₀
    rw [hz]; unfold ldep rk; split_ifs <;> omega
  · unfold Lens
    rw [← hq.len, packE, packY, Multiset.map_add, Multiset.map_map, Multiset.map_map, show (∑ i, cons2 (K i)).map (fun e : V × V => |(q e.1 : ℤ) - q e.2|) = ∑ i, (cons2 (K i)).map (fun e : V × V => |(q e.1 : ℤ) - q e.2|) from
      map_sum (Multiset.mapAddMonoidHom fun e : V × V => |(q e.1 : ℤ) - q e.2|) _ _]
    simp only [hrk]
    congr 2
    exact sum_congr rfl fun i _ => dl_cons2 (fun v => (q v : ℤ)) (K i)

end LargeTrees.LongChains

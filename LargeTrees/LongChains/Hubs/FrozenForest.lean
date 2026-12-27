import Mathlib

/-!
# Class 4: labels for the levels of the forest of frozen units

All differences along the links have to be different, and a unit may have any number of neighbours. Even levels are sorted by parent (`sort_lab`), odd levels are placed in order of decreasing block size (`blk_greedy`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Enough room behind `f` for `n` numbers outside `Bad`. -/
theorem next_good (Bad : Finset ℕ) (f n : ℕ) : ∃ f', f ≤ f' ∧ ((Ico f f').filter fun x => x ∉ Bad).card = n := by
  induction n with
  | zero => exact ⟨f, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, hc⟩ := ih
    have ex : ∃ m, g ≤ m ∧ m ∉ Bad := by
      obtain ⟨m, hm⟩ := (Bad ∪ range g).exists_nat_subset_range
      exact ⟨m + g, by omega, fun h => by have := mem_range.1 (hm (mem_union_left _ h)); omega⟩
    have h1 := Nat.find_spec ex
    refine ⟨Nat.find ex + 1, by omega, ?_⟩
    have e : ((Ico f (Nat.find ex + 1)).filter fun x => x ∉ Bad) = insert (Nat.find ex) ((Ico f g).filter fun x => x ∉ Bad) := by
      ext x
      simp only [mem_insert, mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        by_cases h5 : x < g
        · exact .inr ⟨⟨h2, h5⟩, h4⟩
        · exact .inl (le_antisymm (by omega) (Nat.find_min' ex ⟨by omega, h4⟩))
      · rintro (rfl | ⟨⟨h2, h3⟩, h4⟩)
        · exact ⟨⟨by omega, by omega⟩, h1.2⟩
        · exact ⟨⟨h2, by omega⟩, h4⟩
    rw [e, card_insert_of_not_mem (by simp only [mem_filter, mem_Ico]; omega), hc]

/-- **Labels sorted by a key** `g`: every class lies in an interval, and the intervals are short in total. -/
theorem sort_lab {E κ : Type} [Fintype E] [Fintype κ] (g : E → κ) (Bad : Finset ℕ) (F : ℕ) :
    ∃ (k : E → ℕ) (lo ℓ : κ → ℕ), Function.Injective k ∧ (∀ e, (F ≤ k e ∧ k e < F + (Fintype.card E + Bad.card)) ∧ k e ∉ Bad) ∧ (∀ e, lo (g e) ≤ k e ∧ k e < lo (g e) + ℓ (g e)) ∧ ∑ c, ℓ c ≤ Fintype.card E + Bad.card := by
  suffices h : ∀ s : Finset κ, ∃ (k : E → ℕ) (lo ℓ : κ → ℕ) (f : ℕ), F ≤ f ∧ f - F = (univ.filter fun e => g e ∈ s).card + ((Ico F f).filter fun x => x ∈ Bad).card ∧
      (∀ e e', g e ∈ s → g e' ∈ s → k e = k e' → e = e') ∧ (∀ e, g e ∈ s → (F ≤ k e ∧ k e < f) ∧ k e ∉ Bad) ∧ (∀ e, g e ∈ s → lo (g e) ≤ k e ∧ k e < lo (g e) + ℓ (g e)) ∧ ∑ c ∈ s, ℓ c = f - F by
    obtain ⟨k, lo, ℓ, f, h0, h1, h2, h3, h4, h5⟩ := h univ
    have b1 : ((Ico F f).filter fun x => x ∈ Bad).card ≤ Bad.card := card_le_card fun x hx => (mem_filter.1 hx).2
    have b2 : (univ.filter fun e => g e ∈ (univ : Finset κ)).card = Fintype.card E := by simp
    rw [b2] at h1
    refine ⟨k, lo, ℓ, fun e e' h => h2 e e' (mem_univ _) (mem_univ _) h, fun e => ?_, fun e => h4 e (mem_univ _), by omega⟩
    have := h3 e (mem_univ _)
    exact ⟨⟨this.1.1, by have := this.1.2; omega⟩, this.2⟩
  intro s
  refine Finset.induction_on s ⟨fun _ => 0, fun _ => 0, fun _ => 0, F, le_rfl, by simp, by simp, by simp, by simp, by simp⟩ ?_
  · intro a s ha ih
    obtain ⟨k, lo, ℓ, f, h0, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨f', f1, f2⟩ := next_good Bad f (univ.filter fun e => g e = a).card
    let φ := Finset.equivOfCardEq f2.symm
    have ne : ∀ {c}, c ∈ s → c ≠ a := fun h e => ha (e ▸ h)
    obtain ⟨k', hk'⟩ : ∃ k' : E → ℕ, k' = fun e => if h : g e = a then (φ ⟨e, mem_filter.2 ⟨mem_univ _, h⟩⟩).1 else k e := ⟨_, rfl⟩
    have ka : ∀ e (h : g e = a), k' e = (φ ⟨e, mem_filter.2 ⟨mem_univ _, h⟩⟩).1 := fun e h => by rw [hk']; exact dif_pos h
    have ks : ∀ e, g e ∈ s → k' e = k e := fun e h => by rw [hk']; exact dif_neg (ne h)
    have kr : ∀ e, g e = a → (f ≤ k' e ∧ k' e < f') ∧ k' e ∉ Bad := fun e h => by
      rw [ka e h]
      have := mem_filter.1 (φ ⟨e, mem_filter.2 ⟨mem_univ _, h⟩⟩).2
      exact ⟨mem_Ico.1 this.1, this.2⟩
    refine ⟨k', Function.update lo a f, Function.update ℓ a (f' - f), f', h0.trans f1, ?_, fun e e' h h' hh => ?_, fun e h => ?_, fun e h => ?_, ?_⟩
    · have c1 : (univ.filter fun e => g e ∈ insert a s).card = (univ.filter fun e => g e = a).card + (univ.filter fun e => g e ∈ s).card := by
        rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ h h' => ha (by rwa [h] at h')), ← filter_or]
        congr 1; ext e; simp
      have c2 : ((Ico F f').filter fun x => x ∈ Bad).card = ((Ico F f).filter fun x => x ∈ Bad).card + ((Ico f f').filter fun x => x ∈ Bad).card := by
        rw [← card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by
          have := (mem_Ico.1 (mem_filter.1 hx).1).2; have := (mem_Ico.1 (mem_filter.1 hx').1).1; omega), ← filter_union, Ico_union_Ico_eq_Ico h0 f1]
      have c3 := filter_card_add_filter_neg_card_eq_card (s := Ico f f') (fun x => x ∈ Bad)
      rw [Nat.card_Ico] at c3
      rw [c1, c2]; omega
    · rcases mem_insert.1 h with h | h <;> rcases mem_insert.1 h' with h' | h'
      · rw [ka e h, ka e' h'] at hh
        have := φ.injective (Subtype.ext hh); exact congrArg Subtype.val this
      · have := (kr e h).1; have := (h3 e' h').1; rw [ks e' h'] at hh; omega
      · have := (kr e' h').1; have := (h3 e h).1; rw [ks e h] at hh; omega
      · rw [ks e h, ks e' h'] at hh; exact h2 e e' h h' hh
    · rcases mem_insert.1 h with h | h
      · have := kr e h; exact ⟨⟨h0.trans this.1.1, this.1.2⟩, this.2⟩
      · rw [ks e h]; have := h3 e h; exact ⟨⟨this.1.1, this.1.2.trans_le f1⟩, this.2⟩
    · rcases mem_insert.1 h with h | h
      · rw [h, Function.update_self, Function.update_self]; have := (kr e h).1; omega
      · rw [Function.update_of_ne (ne h), Function.update_of_ne (ne h), ks e h]; exact h4 e h
    · rw [sum_insert ha, Function.update_self, sum_congr rfl fun c hc => Function.update_of_ne (ne hc) (f' - f) ℓ, h5]; omega

/-- **Greedy step with blocks.** The neighbours `e` of `u` have labels in few intervals of length `ℓ u`. Units with long intervals come first. -/
theorem blk_greedy {O E ι : Type} [Fintype O] [Fintype ι] (x : E → ℕ) (nb : O → E → Prop) (lo : O → ι → ℕ) (ℓ : O → ℕ) (h1 : ∀ u, 1 ≤ ℓ u)
    (h : ∀ u e, nb u e → ∃ i, lo u i ≤ x e ∧ x e < lo u i + ℓ u) (Bad : Finset ℕ) {F M : ℕ} (hM : Bad.card + (2*Fintype.card ι^2 + 1)*∑ u, ℓ u < M) :
    ∃ p : O → ℕ, (∀ u, (F ≤ p u ∧ p u < F + M) ∧ p u ∉ Bad) ∧ Function.Injective p ∧ ∀ u u' e e', nb u e → nb u' e' → p u + x e' = p u' + x e → u = u' := by
  suffices hs : ∀ s : Finset O, ∃ p : O → ℕ, (∀ u ∈ s, (F ≤ p u ∧ p u < F + M) ∧ p u ∉ Bad) ∧ (∀ u ∈ s, ∀ u' ∈ s, p u = p u' → u = u') ∧ ∀ u ∈ s, ∀ u' ∈ s, ∀ e e', nb u e → nb u' e' → p u + x e' = p u' + x e → u = u' by
    obtain ⟨p, a, b, c⟩ := hs univ
    exact ⟨p, fun u => a u (mem_univ _), fun u u' => b u (mem_univ _) u' (mem_univ _), fun u u' => c u (mem_univ _) u' (mem_univ _)⟩
  intro s
  refine induction_on_min_value ℓ s ⟨fun _ => 0, by simp, by simp, by simp⟩ fun u s hu hmin ⟨p, a, b, c⟩ => ?_
  obtain ⟨X, hX⟩ : ∃ X : O → ι × ι → Finset ℕ, X = fun u' i => Ico (p u' + lo u i.1 + 1 - (lo u' i.2 + ℓ u')) (p u' + lo u i.1 + ℓ u - lo u' i.2) := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset ℕ, Bd = Bad ∪ s.biUnion fun u' => insert (p u') (univ.biUnion (X u')) := ⟨_, rfl⟩
  have k1 : Bd.card < (Ico F (F+M)).card := by
    have k2 : (s.biUnion fun u' => insert (p u') (univ.biUnion (X u'))).card ≤ ∑ u' ∈ s, (2*Fintype.card ι^2 + 1)*ℓ u' := by
      refine card_biUnion_le.trans (sum_le_sum fun u' hu' => (card_insert_le _ _).trans ?_)
      have k3 : (univ.biUnion (X u')).card ≤ Fintype.card (ι × ι) * (2*ℓ u') := card_biUnion_le_card_mul _ _ _ fun i _ => by
        have := hmin u' hu'; rw [hX]; dsimp only; rw [Nat.card_Ico]; omega
      rw [Fintype.card_prod] at k3
      have := h1 u'
      calc _ ≤ Fintype.card ι * Fintype.card ι * (2*ℓ u') + ℓ u' := Nat.add_le_add k3 this
        _ = _ := by ring
    have k4 : ∑ u' ∈ s, (2*Fintype.card ι^2 + 1)*ℓ u' ≤ (2*Fintype.card ι^2 + 1)*∑ u, ℓ u := by
      rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    rw [hBd, Nat.card_Ico]
    exact ((card_union_le _ _).trans (Nat.add_le_add_left (k2.trans k4) _)).trans_lt (by omega)
  obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_card_lt_card k1
  rw [mem_Ico] at hv
  rw [hBd, mem_union, not_or] at hv'
  have hv2 : ∀ u' ∈ s, v ≠ p u' ∧ ∀ i, v ∉ X u' i := fun u' hu' => by
    have k2 : v ∉ insert (p u') (univ.biUnion (X u')) := fun k => hv'.2 (mem_biUnion.2 ⟨u', hu', k⟩)
    rw [mem_insert, not_or] at k2
    exact ⟨k2.1, fun i k => k2.2 (mem_biUnion.2 ⟨i, mem_univ _, k⟩)⟩
  have pu : Function.update p u v u = v := Function.update_self ..
  have ps : ∀ u' ∈ s, Function.update p u v u' = p u' := fun u' hu' => Function.update_of_ne (by rintro rfl; exact hu hu') ..
  have new : ∀ u' ∈ s, ∀ e e', nb u e → nb u' e' → v + x e' ≠ p u' + x e := fun u' hu' e e' he he' hh => by
    obtain ⟨i, i1, i2⟩ := h u e he; obtain ⟨i', i3, i4⟩ := h u' e' he'
    refine (hv2 u' hu').2 (i, i') ?_
    rw [hX]; dsimp only; rw [mem_Ico]; omega
  refine ⟨Function.update p u v, fun w hw => ?_, fun w hw w' hw' hh => ?_, fun w hw w' hw' e e' he he' hh => ?_⟩
  · rcases mem_insert.1 hw with rfl | hw
    · rw [pu]; exact ⟨hv, hv'.1⟩
    · rw [ps w hw]; exact a w hw
  · rcases mem_insert.1 hw with g | g <;> rcases mem_insert.1 hw' with g' | g'
    · rw [g, g']
    · rw [g, pu, ps w' g'] at hh; exact absurd hh (hv2 w' g').1
    · rw [g', pu, ps w g] at hh; exact absurd hh.symm (hv2 w g).1
    · rw [ps w g, ps w' g'] at hh; exact b w g w' g' hh
  · rcases mem_insert.1 hw with g | g <;> rcases mem_insert.1 hw' with g' | g'
    · rw [g, g']
    · rw [g, pu, ps w' g'] at hh; exact absurd hh (new w' g' e e' (g ▸ he) he')
    · rw [g', pu, ps w g] at hh; exact absurd hh.symm (new w g e' e (g' ▸ he') he)
    · rw [ps w g, ps w' g'] at hh; exact c w g w' g' e e' he he' hh

end LargeTrees.LongChains

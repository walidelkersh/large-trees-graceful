import LargeTrees.Place.Medium.Tree

/-!
# The start in a given tree

`start_parts`: from a class `A` of rich leaf parents (one colour, one parity of degree) a sealed start. Leaf parents outside `A` that are swallowed by the start get a label in the
bulk window of their side. If all vertices of even degree lie in the start, then the sum of their labels is even.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function RandomTree RandomTree.Prune LargeTrees.Rows
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))}

/-- Label `e` and parity `θ` of the closing windows. -/
theorem par_choice {m a b N : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hN : a + b ≤ N) (hNm : N % 2 = (m+1) % 2) : ∃ e θ, 1 ≤ e ∧ e ≤ 2 ∧ θ < 2 ∧ (a * m + b * e + θ * (N - a - b)) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · refine ⟨2, 0, by omega, le_rfl, by omega, ?_⟩
    interval_cases a <;> interval_cases b <;> omega
  · interval_cases a <;> interval_cases b
    · exact ⟨1, 0, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨2, 0, by omega, le_rfl, by omega, by omega⟩
    · exact ⟨1, 1, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨1, 0, le_rfl, by omega, by omega, by omega⟩

theorem sum_mod {α : Type} (S : Finset α) (f : α → ℕ) {w x : α} (hwx : w ≠ x) {θ : ℕ} (h : ∀ y ∈ S, y ≠ w → y ≠ x → f y % 2 = θ % 2) :
    (∑ y ∈ S, f y) % 2 = ((if w ∈ S then 1 else 0) * f w + (if x ∈ S then 1 else 0) * f x + θ * (S.card - (if w ∈ S then 1 else 0) - (if x ∈ S then 1 else 0))) % 2 := by
  have key (S' : Finset α) (h' : ∀ y ∈ S', f y % 2 = θ % 2) : (∑ y ∈ S', f y) % 2 = (θ * S'.card) % 2 := by
    rw [sum_nat_mod, sum_congr rfl h', ← sum_nat_mod, sum_const, smul_eq_mul, mul_comm]
  have e1 : ∑ y ∈ S, f y = (if w ∈ S then 1 else 0) * f w + ∑ y ∈ S.erase w, f y := by
    split
    · next h1 => rw [one_mul, add_sum_erase _ _ h1]
    · next h1 => rw [zero_mul, zero_add, erase_eq_of_not_mem h1]
  have e2 : ∑ y ∈ S.erase w, f y = (if x ∈ S then 1 else 0) * f x + ∑ y ∈ (S.erase w).erase x, f y := by
    split
    · next h1 => rw [one_mul, add_sum_erase _ _ (mem_erase.2 ⟨hwx.symm, h1⟩)]
    · next h1 => rw [zero_mul, zero_add, erase_eq_of_not_mem fun h2 => h1 (mem_erase.1 h2).2]
  have e3 : ((S.erase w).erase x).card = S.card - (if w ∈ S then 1 else 0) - (if x ∈ S then 1 else 0) := by
    have c1 : (S.erase w).card = S.card - (if w ∈ S then 1 else 0) := by
      split
      · next h1 => exact card_erase_of_mem h1
      · next h1 => rw [erase_eq_of_not_mem h1, Nat.sub_zero]
    rw [← c1]
    split
    · next h1 => exact card_erase_of_mem (mem_erase.2 ⟨hwx.symm, h1⟩)
    · next h1 => rw [erase_eq_of_not_mem fun h2 => h1 (mem_erase.1 h2).2, Nat.sub_zero]
  have e4 := key ((S.erase w).erase x) fun y hy => h y (mem_erase.1 (mem_erase.1 hy).2).2 (mem_erase.1 (mem_erase.1 hy).2).1 (mem_erase.1 hy).1
  rw [← e3, e1, e2, ← add_assoc, Nat.add_mod, e4, ← Nat.add_mod]

theorem even_count : (univ.filter fun y => Even (G.degree y)).card % 2 = (m+1) % 2 := by
  have h1 := G.even_card_odd_degree_vertices
  have h2 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin (m+1)))) fun y => Even (G.degree y)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : (univ.filter fun y => ¬ Even (G.degree y)) = univ.filter fun y => Odd (G.degree y) := filter_congr fun y _ => Nat.not_even_iff_odd
  rw [h3] at h2
  obtain ⟨k, hk⟩ := h1
  omega

/-- Bulk windows with a prescribed parity. -/
theorem Wkp_card {i E k θ : ℕ} (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) (hθ : θ < 2) (hk : k = 3 ∨ k = 4) : 64 * 2^i ≤ ((Wk m i E k 0).filter fun x => x.val % 2 = θ).card := by
  have h0 : 2^i ≤ 2^E := Nat.pow_le_pow_right (by norm_num) hi
  have lab {y : ℕ} (hy : y ≤ m) : (Fin.ofNat' (m+1) y).val = y := Nat.mod_eq_of_lt (by omega)
  rcases hk with rfl | rfl
  · refine le_trans (le_of_eq ?_) (card_le_card_of_injOn (s:=Ico (640*2^i) (704*2^i)) (fun y => Fin.ofNat' (m+1) (2*y+θ)) (fun y hy => ?_) fun y hy y' hy' h => ?_)
    · rw [Nat.card_Ico]; omega
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := lab (y:=2*y+θ) (by omega)
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, by rw [h3]; omega, by rw [h3]; omega⟩⟩, by rw [h3]; omega⟩)
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := mem_Ico.1 (mem_coe.1 hy')
      have h4 := congrArg Fin.val h
      dsimp only at h4
      rw [lab (by omega), lab (by omega)] at h4; omega
  · refine le_trans (le_of_eq ?_) (card_le_card_of_injOn (s:=Ico (768*2^i) (832*2^i)) (fun y => Fin.ofNat' (m+1) (m - (2*y+(m+θ)%2))) (fun y hy => ?_) fun y hy y' hy' h => ?_)
    · rw [Nat.card_Ico]; omega
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := lab (y:=m - (2*y+(m+θ)%2)) (by omega)
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, .inr (.inl ⟨rfl, by rw [h3]; omega, by rw [h3]; omega⟩)⟩, by rw [h3]; omega⟩)
    · have h2 := mem_Ico.1 (mem_coe.1 hy)
      have h3 := mem_Ico.1 (mem_coe.1 hy')
      have h4 := congrArg Fin.val h
      dsimp only at h4
      rw [lab (by omega), lab (by omega)] at h4; omega

theorem Ow_fine {E h : ℕ} (hh : h < 2*E) (hm : 4 * (65536 * 2^E) ≤ m) {x : Fin (m+1)} (hx : x ∈ Ow m h) : Fine E x := by
  have h1 : ro h ≤ 128 * 2^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 := (mem_filter.1 hx).2
  have := x.2
  split at h2
  · exact ⟨fun _ => low_avoid h2.1 h2.2, fun h => by omega⟩
  · exact ⟨fun h => by omega, fun _ => high_avoid h2.1 h2.2⟩

theorem start_parts (ht : G.IsTree) {A : Finset (Fin (m+1))} {u w x v : Fin (m+1)} (hP : Pth G A u w x v)
    (hAp : ∀ a ∈ A, ∀ b ∈ A, (Even (G.degree a) ↔ Even (G.degree b))) {Pm E s i : ℕ} (hs : 1 ≤ s) (hπ : ∀ v ∈ A, 65536 * s ≤ (lat G v).card ∧ (lat G v).card ≤ Pm) 
    (hAd : ∀ v ∈ A, 2 ≤ G.degree v) (hi : i ≤ E) (hm : 4 * (65536 * 2^E) ≤ m) (hg : 10 * (gmx s (2*E) + 1) + 1 ≤ 64 * 2^i) (hA : 2 * (3*Pm + (65536 * 2^E + 2*E * Pm)) < ∑ v ∈ A, (lat G v).card) (sd : Fin (m+1) → ℕ) :
    ∃ (X₀ : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (e₀ : ℕ) (B₀ : ℕ → Finset (Fin (m+1))), Sealed G X₀ ∧ Valid G X₀ f₀ ∧ X₀.card ≤ 2 * gmx s (2*E) ∧
      ∑ v ∈ A ∩ X₀, (lat G v).card ≤ 2 * (3*Pm + (65536 * 2^E + 2*E * Pm)) ∧ Strt₀ G X₀ f₀ E e₀ u w x v B₀ ∧ u ∈ A ∧ v ∈ A ∧ (∀ h < 2*E, B₀ h ⊆ A) ∧ (∀ y ∈ X₀, 2 ≤ G.degree y) ∧
      (∀ y ∈ X₀, y ∉ A → y ≠ w → y ≠ x → sd y = 3 ∨ sd y = 4 → f₀ y ∈ Wk m i E (sd y) 0) ∧
      ((∀ y, Even (G.degree y) → y ∈ X₀) → (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (f₀ y).val) % 2 = 0) := by
  obtain ⟨hu, hv, uw, wx, hux, hvu, -, hvx, -, hxA⟩ := id hP
  have hwx : w ≠ x := wx.ne
  have huw : u ≠ w := uw.ne
  let Ev := univ.filter fun y => Even (G.degree y)
  have hab : (if w ∈ Ev then 1 else 0) + (if x ∈ Ev then 1 else 0) ≤ Ev.card := by
    have h1 : ({w, x} : Finset (Fin (m+1))) ∩ Ev ⊆ Ev := inter_subset_right
    have h2 : (if w ∈ Ev then 1 else 0) + (if x ∈ Ev then 1 else 0) = (({w, x} : Finset (Fin (m+1))) ∩ Ev).card := by
      rw [← filter_mem_eq_inter, card_filter, sum_pair hwx]
    rw [h2]; exact card_le_card h1
  obtain ⟨e, θ, he1, he2, hθ, hpar⟩ := par_choice (m:=m) (by split <;> omega) (by split <;> omega) hab even_count
  let Md (y : Fin (m+1)) : Finset (Fin (m+1)) := if 2 ≤ G.degree y then (if y ∉ A ∧ (sd y = 3 ∨ sd y = 4) then (Wk m i E (sd y) 0).filter fun z => z.val % 2 = θ else Wk m i E 0 θ) else ∅
  have hMd (y) (hy : 2 ≤ G.degree y) : 10 * (gmx s (2*E) + 1) + 1 ≤ (Md y).card := by
    show _ ≤ (if _ then _ else _ : Finset _).card
    rw [if_pos hy]
    split
    · next h => exact hg.trans (Wkp_card hi hm hθ h.2)
    · have h1 := Wk_card (k:=0) hi hm hθ
      rw [if_neg (by norm_num)] at h1; omega
  have hMd' {y z} (hz : z ∈ Md y) : 2 ≤ G.degree y ∧ Fine E z ∧ z.val % 2 = θ ∧ (y ∉ A → sd y = 3 ∨ sd y = 4 → z ∈ Wk m i E (sd y) 0) := by
    change z ∈ (if _ then _ else _ : Finset _) at hz
    split at hz
    · next h =>
      split at hz
      · obtain ⟨h1, h2⟩ := mem_filter.1 hz
        exact ⟨h, Wk_fine hi hm h1, h2, fun _ _ => h1⟩
      · next h' =>
        refine ⟨h, Wk_fine hi hm hz, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h'⟩
        rcases (mem_filter.1 hz).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩
        · omega
        · omega
        · omega
        · exact h1
    · exact absurd hz (not_mem_empty _)
  obtain ⟨X, f, B, hX, hf, c1, c2, mu, mv, mw, mx, fu, fw, fx, fv, hB, hBd, hr⟩ := start_sites ht hs hπ hP he1 he2 (by omega) hMd hA
  refine ⟨X, f, e, B, hX, hf, c1, c2, ?_, hu, hv, fun h hh => (hB h hh).1.trans inter_subset_left, fun y hy => ?_, fun y hy h1 h2 h3 h4 => ?_, fun hall => ?_⟩
  · exact {
      e1 := he1, e2 := he2, mu := mu, mw := mw, mx := mx, mv := mv, uw := uw, wx := wx, fu := fu, fw := fw, fx := fx, fv := fv, huv := hvu.symm
      Lu := (Nat.le_mul_of_pos_right _ hs).trans (hπ u hu).1
      Lv := (Nat.le_mul_of_pos_right _ hs).trans (hπ v hv).1
      hB := fun h hh => ⟨(hB h hh).2.1, (hB h hh).2.2.1, (hB h hh).2.2.2.1, (hB h hh).2.2.2.2.2.2⟩
      hBd := hBd
      hBC := fun h hh => (hB h hh).1.trans inter_subset_right
      av := fun y hy h1 h2 h3 h4 => by
        by_cases h5 : ∃ h < 2*E, y ∈ B h
        · obtain ⟨h, hh, h5⟩ := h5
          exact Ow_fine hh hm ((hB h hh).2.2.1 y h5)
        · push_neg at h5
          exact (hMd' (hr y hy h1 h2 h3 h4 h5)).2.1 }
  · by_cases h1 : y = u
    · exact h1 ▸ hAd u hu
    by_cases h2 : y = w
    · rw [h2, ← card_neighborFinset_eq_degree]
      exact one_lt_card.2 ⟨u, (G.mem_neighborFinset _ _).2 uw.symm, x, (G.mem_neighborFinset _ _).2 wx, hux⟩
    by_cases h3 : y = x
    · rw [h3]; exact hxA.elim (hAd x) id
    by_cases h4 : y = v
    · exact h4 ▸ hAd v hv
    by_cases h5 : ∃ h < 2*E, y ∈ B h
    · obtain ⟨h, hh, h5⟩ := h5
      exact hAd y (mem_inter.1 ((hB h hh).1 h5)).1
    · push_neg at h5
      exact (hMd' (hr y hy h1 h2 h3 h4 h5)).1
  · refine (hMd' (hr y hy (fun h => h1 (h ▸ hu)) h2 h3 (fun h => h1 (h ▸ hv)) fun h hh h5 => h1 (mem_inter.1 ((hB h hh).1 h5)).1)).2.2.2 h1 h4
  · -- `A` is odd, since it does not lie in the start
    have hAodd : ∀ a ∈ A, ¬ Even (G.degree a) := fun a ha h => by
      have h1 : A ⊆ X := fun b hb => hall b ((hAp a ha b hb).1 h)
      rw [inter_eq_left.2 h1] at c2
      omega
    have h1 := sum_mod Ev (fun y => (f y).val) hwx (θ:=θ) fun y hy h2 h3 => by
      have h4 := (mem_filter.1 hy).2
      have h5 : y ∉ A := fun h => hAodd y h h4
      rw [Nat.mod_eq_of_lt hθ]
      exact (hMd' (hr y (hall y h4) (fun h => h5 (h ▸ hu)) h2 h3 (fun h => h5 (h ▸ hv)) fun h hh h6 => h5 (mem_inter.1 ((hB h hh).1 h6)).1)).2.2.1
    dsimp only at h1
    rw [fw, fx] at h1
    refine h1.trans ?_
    convert hpar

end LargeTrees.Place

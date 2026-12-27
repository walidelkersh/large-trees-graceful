import Mathlib

/-!
# Class 2, large sites: residue shifts for the refill gadget

**`exists_shifts`**: for a symmetric set `D` of at most `L / 400` residues, `L` prime to `30`, every `ρ ∈ D` gets a
shift `τ ρ = τ (-ρ)` such that the residues `ρ + j τ ρ`, `|j| ≤ 3`, are all different, and outside `D` for `j ≠ 0`.
`coprime_mersenne`: `2 ^ m - 1` is prime to `30` for odd `m`.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem coprime_mersenne {m : ℕ} (hm : Odd m) : Nat.Coprime (2 ^ m - 1) 30 := by
  obtain ⟨k, rfl⟩ := hm
  have h0 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num [mul_comm]
  have h2 : 4 ^ k % 15 = 1 ∨ 4 ^ k % 15 = 4 := by
    induction k with
    | zero => left; rfl
    | succ k ih => rw [pow_succ]; have := ih (Nat.one_le_pow _ _ (by norm_num)) (by rw [pow_succ, pow_mul]; norm_num [mul_comm]); omega
  rw [h1, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  have h3 : (2 * 4 ^ k - 1) % 30 = 1 ∨ (2 * 4 ^ k - 1) % 30 = 7 := by omega
  rcases h3 with h | h <;> rw [h] <;> norm_num

theorem isUnit_small {L : ℕ} (hL : Nat.Coprime L 30) {k : ℤ} (hk : k ≠ 0) (hk6 : |k| ≤ 6) : IsUnit (k : ZMod L) := by
  have h1 : ∀ n : ℕ, 0 < n → n ≤ 6 → IsUnit (n : ZMod L) := fun n h3 h2 => by
    rw [ZMod.isUnit_iff_coprime]
    have c2 : Nat.Coprime 2 L := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 30) hL).symm
    have c3 : Nat.Coprime 3 L := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 30) hL).symm
    have c5 : Nat.Coprime 5 L := (Nat.Coprime.coprime_dvd_right (by norm_num : 5 ∣ 30) hL).symm
    interval_cases n
    · exact Nat.coprime_one_left L
    · exact c2
    · exact c3
    · exact Nat.Coprime.mul c2 c2
    · exact c5
    · exact Nat.Coprime.mul c2 c3
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.cast_natCast]; exact h1 n (by omega) (by rw [abs_le] at hk6; omega)
  · rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]; exact h1 n (by omega) (by rw [abs_le] at hk6; omega)

theorem exists_shifts {L : ℕ} [NeZero L] (hL : Nat.Coprime L 30) (D : Finset (ZMod L)) (hneg : ∀ x ∈ D, -x ∈ D)
    (hc : 400 * D.card ≤ L) : ∃ τ : ZMod L → ZMod L, (∀ ρ, τ (-ρ) = τ ρ) ∧
      (∀ ρ ∈ D, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → ρ + j * τ ρ ∉ D) ∧
      ∀ ρ ∈ D, ∀ ρ' ∈ D, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → ρ + j * τ ρ = ρ' + j' * τ ρ' → ρ = ρ' ∧ j = j' := by
  have main : ∀ n : ℕ, ∀ S ⊆ D, (∀ x ∈ S, -x ∈ S) → S.card ≤ n → ∃ τ : ZMod L → ZMod L, (∀ ρ, τ (-ρ) = τ ρ) ∧
      (∀ ρ ∈ S, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → ρ + j * τ ρ ∉ D) ∧
      ∀ ρ ∈ S, ∀ ρ' ∈ S, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → ρ + j * τ ρ = ρ' + j' * τ ρ' → ρ = ρ' ∧ j = j' := by
    intro n
    induction n with
    | zero =>
      intro S _ _ hS
      rw [Nat.le_zero, card_eq_zero] at hS
      subst hS
      exact ⟨fun _ => 0, fun _ => rfl, by simp, by simp⟩
    | succ n ih =>
      intro S hSD hSn hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · exact ⟨fun _ => 0, fun _ => rfl, by simp, by simp⟩
      let P : Finset (ZMod L) := {e, -e}
      have hP : ∀ {x}, x ∈ P ↔ x = e ∨ x = -e := by simp [P]
      have hPn : ∀ x, -x ∈ P ↔ x ∈ P := fun x => by
        rw [hP, hP]
        constructor
        · rintro (h | h)
          · right; rw [← h, neg_neg]
          · left; exact neg_injective h
        · rintro (h | h)
          · right; rw [h]
          · left; rw [h, neg_neg]
      have hPS : P ⊆ S := fun x hx => by rcases hP.1 hx with rfl | rfl; exacts [he, hSn _ he]
      obtain ⟨τ, t1, t2, t3⟩ := ih (S \ P) (sdiff_subset.trans hSD)
        (fun x hx => mem_sdiff.2 ⟨hSn x (mem_sdiff.1 hx).1, fun h => (mem_sdiff.1 hx).2 ((hPn x).1 h)⟩) (by
          have h1 : (S \ P).card < S.card := card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h he)).2 (hP.2 (Or.inl rfl))⟩
          omega)
      let J : Finset ℤ := Icc (-3) 3
      have hJ : ∀ {j : ℤ}, j ∈ J ↔ |j| ≤ 3 := by simp [J, abs_le]
      let T : Finset (ZMod L) := D ∪ ((S \ P) ×ˢ J).image fun q => q.1 + q.2 * τ q.1
      let B₁ : Finset (ZMod L) := (T ×ˢ P ×ˢ J).image fun q => (q.2.2 : ZMod L)⁻¹ * (q.1 - q.2.1)
      let B₂ : Finset (ZMod L) := (P ×ˢ P ×ˢ Icc (-6 : ℤ) 6).image fun q => (q.2.2 : ZMod L)⁻¹ * (q.2.1 - q.1)
      have cP : P.card ≤ 2 := card_le_two
      have cD : 0 < D.card := card_pos.2 ⟨e, hSD he⟩
      have cT : T.card ≤ 8 * D.card := by
        refine (card_union_le _ _).trans ?_
        have h1 : (((S \ P) ×ˢ J).image fun q => q.1 + q.2 * τ q.1).card ≤ D.card * 7 :=
          card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (card_le_card (sdiff_subset.trans hSD)) (by simp [J]))
        omega
      have cB : (B₁ ∪ B₂).card < (univ : Finset (ZMod L)).card := by
        rw [card_univ, ZMod.card]
        have h1 : B₁.card ≤ 8 * D.card * (2 * 7) := card_image_le.trans (by
          rw [card_product, card_product]; exact Nat.mul_le_mul cT (Nat.mul_le_mul cP (by simp [J])))
        have h2 : B₂.card ≤ 2 * (2 * 13) := card_image_le.trans (by
          rw [card_product, card_product]; exact Nat.mul_le_mul cP (Nat.mul_le_mul cP (by simp)))
        have := card_union_le B₁ B₂
        omega
      obtain ⟨t, -, ht⟩ := exists_mem_not_mem_of_card_lt_card cB
      rw [mem_union, not_or] at ht
      have inv : ∀ {k : ℤ} {c : ZMod L}, k ≠ 0 → |k| ≤ 6 → (k : ZMod L) * t = c → t = (k : ZMod L)⁻¹ * c := by
        intro k c hk hk6 h
        rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_small hL hk hk6), one_mul]
      have a1 : ∀ z ∈ P, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → z + j * t ∉ T := fun z hz j hj hj0 h => ht.1 (mem_image.2
        ⟨(z + j * t, z, j), mem_product.2 ⟨h, mem_product.2 ⟨hz, hJ.2 hj⟩⟩,
          (inv hj0 (hj.trans (by norm_num)) (by ring)).symm⟩)
      have a2 : ∀ z ∈ P, ∀ z' ∈ P, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → z + j * t = z' + j' * t → j = j' := by
        intro z hz z' hz' j j' hj hj' h
        by_contra hne
        have h6 : |j - j'| ≤ 6 := (abs_sub _ _).trans (by linarith)
        refine ht.2 (mem_image.2 ⟨(z, z', j - j'), mem_product.2 ⟨hz, mem_product.2 ⟨hz', ?_⟩⟩,
          (inv (sub_ne_zero.2 hne) h6 (by push_cast; linear_combination h)).symm⟩)
        rw [mem_Icc]; exact abs_le.1 h6
      refine ⟨fun x => if x ∈ P then t else τ x, fun ρ => ?_, fun ρ hρ j hj hj0 => ?_, fun ρ hρ ρ' hρ' j j' hj hj' h => ?_⟩
      · simp only [hPn, t1]
      · dsimp only
        split_ifs with h1
        · exact fun h => a1 ρ h1 j hj hj0 (mem_union_left _ h)
        · exact t2 ρ (mem_sdiff.2 ⟨hρ, h1⟩) j hj hj0
      · have mixed : ∀ z ∈ P, ∀ ρ' ∈ S \ P, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → z + j * t = ρ' + j' * τ ρ' → False := by
          intro z hz ρ' hρ' j j' hj hj' h
          by_cases hj0 : j = 0
          · subst hj0
            rw [Int.cast_zero, zero_mul, add_zero] at h
            by_cases hj0' : j' = 0
            · subst hj0'
              rw [Int.cast_zero, zero_mul, add_zero] at h
              exact (mem_sdiff.1 hρ').2 (h ▸ hz)
            · exact t2 ρ' hρ' j' hj' hj0' (h ▸ hSD (hPS hz))
          · exact a1 z hz j hj hj0 (mem_union_right _ (mem_image.2 ⟨(ρ', j'), mem_product.2 ⟨hρ', hJ.2 hj'⟩, h.symm⟩))
        dsimp only at h
        split_ifs at h with h1 h2 h2
        · have hjj := a2 ρ h1 ρ' h2 j j' hj hj' h
          subst hjj
          exact ⟨add_right_cancel h, rfl⟩
        · exact (mixed ρ h1 ρ' (mem_sdiff.2 ⟨hρ', h2⟩) j j' hj hj' h).elim
        · exact (mixed ρ' h2 ρ (mem_sdiff.2 ⟨hρ, h1⟩) j' j hj' hj h.symm).elim
        · exact t3 ρ (mem_sdiff.2 ⟨hρ, h1⟩) ρ' (mem_sdiff.2 ⟨hρ', h2⟩) j j' hj hj' h
  exact main D.card D Subset.rfl hneg le_rfl

end LargeTrees.ManyLeaves

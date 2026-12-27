import LargeTrees.Rows.Medium.Concentration

/-!
# Counts of copies

Lower bounds for the number of copies at positions of a set whose patterns are present, and upper bounds for functions of the position.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

/-- **Copies with a pattern.** -/
theorem copies_count {κ g₀ p₀ η ε₀ : ℝ} (D : ℕ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hg : 0 ≤ g₀) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (I : Type) [Fintype I] [DecidableEq I] (k : I → ℝ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) → ∑ i, k i ≤ ((m+1 : ℕ) : ℝ) → g₀ * ((m+1 : ℕ) : ℝ) ≤ ∑ i, k i →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 → ∀ (A : ι → Finset (Fin (m+1))) (S : ι → Fin (m+1) → Finset (Nm m)),
      (∀ i, ∀ a ∈ A i, Apart (S i a) ∧ (S i a).card ≤ 5 ∧ ∀ v ∈ S i a, p₀ ≤ pr P sel v) → (∀ i v, ((A i).filter fun a => v ∈ S i a).card ≤ D) →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ ∀ i, g₀ * p₀^5 * (A i).card - η * ((m+1 : ℕ) : ℝ) ≤
        ∑ a ∈ A i, if S i a ⊆ drawn sel z.2 then occ k z.1 a else 0) ≤ ε₀ := by
  obtain ⟨m₀, h₀⟩ := typical_med (κ:=κ) (D:=D+1) (Q:=1) (η:=η) (ε₀:=ε₀) hκ hκ1 (by positivity) one_pos hη hε
  refine ⟨m₀, fun m hm 𝒜 _ P sel I _ _ k hk hk1 hkN hkg ι _ hι A S hS hD => ?_⟩
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  set N : ℝ := ((m+1 : ℕ) : ℝ) with hNd
  have hi : (0:ℝ) ≤ 1 / N := by positivity
  let g (i : ι) (e : Fin (m+1)) : ℝ := if e ∈ A i then 1 / N else 0
  let S' (i : ι) (e : Fin (m+1)) : Finset (Nm m) := if e ∈ A i then S i e else ∅
  have hg0 (i e) : 0 ≤ g i e := by simp only [g]; split; exact hi; exact le_rfl
  refine (prob_sub _ fun z hz i => ?_).trans (h₀ m hm 𝒜 P sel I ι (Fin (m+1)) k hk hk1 (by rw [one_mul]; exact hkN) hι (fun _ e => e) S' g hg0
    (fun i e he => ?_) (fun i e => ?_) (fun i w => ?_) fun i v => ?_)
  · have h1 := (abs_le.1 (hz.2 i)).1
    have h2 : p₀^5 * ((A i).card / N) ≤ avg (S' i) (g i) (pr P sel) := by
      unfold avg
      calc p₀^5 * ((A i).card / N) = ∑ e ∈ A i, 1/N * p₀^5 := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ e ∈ A i, g i e * ∏ v ∈ S' i e, pr P sel v := sum_le_sum fun e he => by
            simp only [g, S', if_pos he]
            obtain ⟨-, h3, h4⟩ := hS i e he
            refine mul_le_mul_of_nonneg_left ?_ hi
            calc p₀^5 ≤ p₀^(S i e).card := pow_le_pow_of_le_one hp.le hp1 h3
              _ = ∏ v ∈ S i e, p₀ := by rw [prod_const]
              _ ≤ _ := prod_le_prod (fun _ _ => hp.le) h4
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => mul_nonneg (hg0 i e) (prod_nonneg fun v _ => (pr_mem P sel v).1)
    have h3 : g₀ ≤ (∑ j, k j) / N := by rw [le_div_iff₀ hN]; exact hkg
    have h4 : g₀ * (p₀^5 * ((A i).card / N)) ≤ (∑ j, k j) / N * avg (S' i) (g i) (pr P sel) :=
      mul_le_mul h3 h2 (by positivity) (hg.trans h3)
    have h5 : val (S' i) (fun e => occ k z.1 e * g i e) (drawn sel z.2) = (∑ a ∈ A i, if S i a ⊆ drawn sel z.2 then occ k z.1 a else 0) / N := by
      unfold val
      rw [sum_div, ← sum_subset (subset_univ (A i)) fun e _ he => by simp only [g, if_neg he, mul_zero, ite_self]]
      exact sum_congr rfl fun e he => by
        simp only [g, S', if_pos he]
        split
        · ring
        · rw [zero_div]
    rw [h5] at h1
    have h6 : g₀ * (p₀^5 * ((A i).card / N)) - η ≤ (∑ a ∈ A i, if S i a ⊆ drawn sel z.2 then occ k z.1 a else 0) / N := by linarith only [h1, h4]
    rw [le_div_iff₀ hN] at h6
    refine le_trans (le_of_eq ?_) h6
    field_simp
    ring
  · have h1 : e ∈ A i := Classical.byContradiction fun h => he (if_neg h)
    simp only [S', if_pos h1]
    exact (hS i e h1).1
  · simp only [S']
    split
    · next h1 => exact (hS i e h1).2.1
    · simp
  · rw [sum_ite_eq', if_pos (mem_univ _)]
    simp only [g]
    split
    · exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) D]) hN.le
    · positivity
  · unfold infl
    calc _ ≤ ∑ e ∈ (A i).filter fun a => v ∈ S i a, 1 / N := by
          rw [sum_filter, ← sum_subset (subset_univ (A i)) fun e _ he => by simp only [g, if_neg he, ite_self]]
          exact sum_le_sum fun e he => by simp only [g, S', if_pos he]; exact le_rfl
      _ ≤ D * (1/N) := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD i v)) hi
      _ ≤ (D+1) / N := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- **Functions of the position.** -/
theorem copies_upper {κ η ε₀ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (I : Type) [Fintype I] [DecidableEq I] (k : I → ℝ),
      (∀ i, 0 ≤ k i) → (∀ i, k i ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) → ∑ i, k i ≤ ((m+1 : ℕ) : ℝ) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ 100 * ((m+1 : ℕ) : ℝ)^4 → ∀ F : ι → Fin (m+1) → ℝ, (∀ i w, 0 ≤ F i w ∧ F i w ≤ 8) →
      prob (Place.both (product fun _ : I => unif m) (product P)) (fun z => ¬ ∀ i, ∑ w, occ k z.1 w * F i w ≤ ∑ w, F i w + η * ((m+1 : ℕ) : ℝ)) ≤ ε₀ := by
  obtain ⟨m₀, h₀⟩ := typical_med (κ:=κ) (D:=8) (Q:=1) (η:=η) (ε₀:=ε₀) hκ hκ1 (by positivity) one_pos hη hε
  refine ⟨m₀, fun m hm 𝒜 _ P I _ _ k hk hk1 hkN ι _ hι F hF => ?_⟩
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  set N : ℝ := ((m+1 : ℕ) : ℝ) with hNd
  refine (prob_sub _ fun z hz i => ?_).trans (h₀ m hm 𝒜 P (fun _ _ => True) I ι (Fin (m+1)) k hk hk1 (by rw [one_mul]; exact hkN) hι (fun _ e => e)
    (fun _ _ => ∅) (fun i e => F i e / N) (fun i e => div_nonneg (hF i e).1 hN.le)
    (fun i e _ => fun u hu => absurd hu (not_mem_empty u)) (fun i e => by simp) (fun i w => ?_) fun i v => ?_)
  · have h1 := (abs_le.1 (hz.2 i)).2
    unfold val avg at h1
    simp only [empty_subset, if_true, prod_empty, mul_one] at h1
    have h2 : (∑ j, k j) / N ≤ 1 := (div_le_one hN).2 hkN
    have h3 : 0 ≤ ∑ e, F i e / N := sum_nonneg fun e _ => div_nonneg (hF i e).1 hN.le
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : ∑ e, occ k z.1 e * (F i e / N) ≤ ∑ e, F i e / N + η := by linarith only [h1, h4]
    have h6 : ∑ e, occ k z.1 e * (F i e / N) = (∑ e, occ k z.1 e * F i e) / N := by rw [sum_div]; exact sum_congr rfl fun e _ => by ring
    rw [h6, ← sum_div, div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne'] at h5
    exact h5
  · rw [sum_ite_eq', if_pos (mem_univ _)]
    exact div_le_div_of_nonneg_right (hF i w).2 hN.le
  · unfold infl
    simp only [not_mem_empty, if_false, sum_const_zero]
    positivity

end LargeTrees.Rows

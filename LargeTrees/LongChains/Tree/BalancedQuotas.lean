import LargeTrees.LongChains.Rows.GroupQuotas

/-!
# Classes 3/4: numbers of packets that balance every row

**`quotas_two`**: integers `k i ≡ S i (mod 2)` with a prescribed sum, each within 7 of `S i / D`, and in every cluster (a row with its attached units) the errors add up to less than 3. `quotas` is applied to the clusters and then inside each cluster.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem quotas_two {ι κ : Type} [Fintype ι] [Fintype κ] (S : ι → ℤ) (cl : ι → κ) {D k₀ : ℤ} (hD : 0 < D) (hc : ∀ c, 7 ≤ (univ.filter fun i => cl i = c).card)
    (h0 : (k₀ : ℝ) ≤ ∑ i, (S i : ℝ) / D) (h1 : ∑ i, (S i : ℝ) / D - k₀ < Fintype.card κ) (hp : Even (k₀ - ∑ i, S i)) :
    ∃ k : ι → ℤ, ∑ i, k i = k₀ ∧ (∀ i, Even (k i - S i)) ∧ (∀ i, |(k i : ℝ) - S i / D| < 7) ∧ ∀ c, |∑ i ∈ univ.filter (fun i => cl i = c), ((k i : ℝ) - S i / D)| < 3 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have fib : ∀ {M : Type} [AddCommMonoid M] (f : ι → M), ∑ c, ∑ i ∈ univ.filter (fun i => cl i = c), f i = ∑ i, f i := fun f => sum_fiberwise _ _ _
  obtain ⟨kc, k1, k2, k3⟩ := quotas (fun c => ∑ i ∈ univ.filter (fun i => cl i = c), S i) (k₀ := k₀)
    (by push_cast; simp only [sum_div]; rw [fib]; exact h0) (by push_cast; simp only [sum_div]; rw [fib]; exact h1) (by rw [fib]; exact hp)
  have inner : ∀ c, ∃ k : {i // cl i = c} → ℤ, ∑ i, k i = kc c ∧ (∀ i, Even (k i - S i)) ∧ ∀ i, |(k i : ℝ) - S i / D| < 7 := fun c => by
    have n7 : 7 ≤ Fintype.card {i // cl i = c} := by rw [Fintype.card_subtype]; exact hc c
    obtain ⟨i₀⟩ : Nonempty {i // cl i = c} := Fintype.card_pos_iff.1 (by omega)
    have e1 : ∀ {M : Type} [AddCommMonoid M] (f : ι → M), ∑ i : {i // cl i = c}, f i = ∑ i ∈ univ.filter (fun i => cl i = c), f i := fun f => (sum_subtype _ (fun i => by simp) f).symm
    have e2 : ∑ i : {i // cl i = c}, ((S i + if i = i₀ then 4*D else 0 : ℤ) : ℝ) / D = ((∑ i ∈ univ.filter (fun i => cl i = c), S i : ℤ) : ℝ) / D + 4 := by
      push_cast
      simp only [add_div, sum_add_distrib]
      rw [e1 fun i => (S i : ℝ) / D, sum_div]
      congr 1
      rw [sum_eq_single i₀ (fun i _ h => by rw [if_neg h, zero_div]) fun h => absurd (mem_univ _) h, if_pos rfl]
      field_simp
    have h2 := abs_lt.1 (k3 c)
    obtain ⟨k, l1, l2, l3⟩ := quotas (fun i : {i // cl i = c} => S i + if i = i₀ then 4*D else 0) (k₀ := kc c) (by rw [e2]; linarith [h2.2])
      (by rw [e2]; have : (7:ℝ) ≤ Fintype.card {i // cl i = c} := by exact_mod_cast n7
          linarith [h2.1])
      (by have h3 := k2 c
          rw [sum_add_distrib, e1 S, sum_ite_eq' univ i₀, if_pos (mem_univ _), ← sub_sub]
          exact h3.sub ⟨2*D, by ring⟩)
    refine ⟨k, l1, fun i => ?_, fun i => ?_⟩
    · have h3 := l2 i
      by_cases h : i = i₀
      · rw [if_pos h] at h3
        have h4 : Even (4*D) := ⟨2*D, by ring⟩
        have h5 := h3.add h4
        rwa [show k i - (S i + 4*D) + 4*D = k i - S i by ring] at h5
      · rwa [if_neg h, add_zero] at h3
    · have h3 := abs_lt.1 (l3 i)
      have h4 : (0:ℝ) ≤ ((if i = i₀ then 4*D else 0 : ℤ) : ℝ) / D ∧ ((if i = i₀ then 4*D else 0 : ℤ) : ℝ) / D ≤ 4 := by
        split_ifs
        · rw [show ((4*D : ℤ) : ℝ) / D = 4 by push_cast; field_simp]; norm_num
        · norm_num
      push_cast [add_div] at h3 h4
      rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  choose k l1 l2 l3 using inner
  have e1 : ∀ c, ∑ i ∈ univ.filter (fun i => cl i = c), k (cl i) ⟨i, rfl⟩ = kc c := fun c => by
    rw [← l1 c, sum_subtype (univ.filter fun i => cl i = c) (p := fun i => cl i = c) (fun i => by simp)]
    exact sum_congr rfl fun ⟨i, h⟩ _ => by subst h; rfl
  refine ⟨fun i => k (cl i) ⟨i, rfl⟩, ?_, fun i => l2 _ _, fun i => l3 _ _, fun c => ?_⟩
  · rw [← fib, ← k1]; exact sum_congr rfl fun c _ => e1 c
  · have h2 := k3 c
    rw [sum_sub_distrib, ← sum_div]
    have h3 : ∑ i ∈ univ.filter (fun i => cl i = c), ((k (cl i) ⟨i, rfl⟩ : ℤ) : ℝ) = kc c := by exact_mod_cast e1 c
    rw [h3]; push_cast at h2; exact h2
end LargeTrees.LongChains

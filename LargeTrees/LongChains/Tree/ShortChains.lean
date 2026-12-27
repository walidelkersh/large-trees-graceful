import Mathlib

/-!
# Classes 3/4: short chains

A chain with at most `L₀ (2W+1)` vertices is cut into boundedly many units with `1` or `2 (2d+1)` vertices, `d % 8 = 4`, `12 ≤ d ≤ W/64`.
-/

namespace LargeTrees.LongChains

/-- Large valid unit size `m = 2*(2*d₁+1)` with `d₁ ≡ 4 (mod 8)` and `2*W+1 ≤ 200*m`. -/
private lemma big_unit {W : ℕ} (hW : 768 * 4 ≤ W) :
    ∃ d₁ m : ℕ, 12 ≤ d₁ ∧ 64 * d₁ ≤ W ∧ d₁ % 8 = 4 ∧ m = 2 * (2 * d₁ + 1) ∧ 50 ≤ m ∧
      2 * W + 1 ≤ 200 * m := by
  obtain ⟨q, hq⟩ : ∃ q, q = W / 64 := ⟨_, rfl⟩
  have hq48 : 48 ≤ q := by omega
  have hqW : 64 * q ≤ W ∧ W < 64 * q + 64 := by omega
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ = (q - 4) / 8 := ⟨_, rfl⟩
  have hj1 : 1 ≤ j₁ ∧ 8 * j₁ + 4 ≤ q ∧ q ≤ 8 * j₁ + 11 := by omega
  clear hq hj₁
  refine ⟨8 * j₁ + 4, 2 * (2 * (8 * j₁ + 4) + 1), by omega, by omega, by omega, rfl, by omega,
    by omega⟩

/-- Splitting a remainder `r < 2*(2*d₁+1)` into at most `49` valid parts. -/
private lemma rem_split {W d₁ r : ℕ} (hd1_le : 64 * d₁ ≤ W) (hr : r < 2 * (2 * d₁ + 1)) :
    ∃ T : List ℕ, T.length ≤ 49 ∧ T.sum = r ∧
      ∀ s ∈ T, s = 1 ∨ ∃ d, 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ s = 2 * (2 * d + 1) := by
  by_cases hr50 : r < 50
  · refine ⟨List.replicate r 1, ?_, ?_, ?_⟩
    · rw [List.length_replicate]
      omega
    · rw [List.sum_const_nat, mul_one]
    · intro s hs
      exact Or.inl (List.eq_of_mem_replicate hs)
  · obtain ⟨j, hj⟩ : ∃ j, j = (r - 18) / 32 := ⟨_, rfl⟩
    have hrj : 1 ≤ j ∧ 32 * j + 18 ≤ r ∧ r < 32 * j + 50 := by omega
    clear hj
    obtain ⟨d, hd⟩ : ∃ d, d = 8 * j + 4 := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = 2 * (2 * d + 1) := ⟨_, rfl⟩
    have hdp : 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ p ≤ r ∧ r - p < 32 := by
      refine ⟨by omega, ?_, by omega, by omega, by omega⟩
      have hd_le : d ≤ d₁ := by omega
      omega
    refine ⟨p :: List.replicate (r - p) 1, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_replicate]
      omega
    · rw [List.sum_cons, List.sum_const_nat, mul_one]
      omega
    · intro s hs
      rcases List.mem_cons.1 hs with hsp | hs_rep
      · exact Or.inr ⟨d, hdp.1, hdp.2.1, hdp.2.2.1, hsp.trans hp⟩
      · exact Or.inl (List.eq_of_mem_replicate hs_rep)

/-- **Short chains.** -/
theorem short_split (L₀ : ℕ) : ∃ C W₀ : ℕ, ∀ W ≥ W₀, ∀ ℓ ≤ L₀*(2*W+1), ∃ L : List ℕ, L.length ≤ C ∧ L.sum = ℓ ∧ ∀ s ∈ L, s = 1 ∨ ∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ s = 2*(2*d+1) := by
  refine ⟨200 * L₀ + 60, 768 * 4, fun W hW ℓ hℓ => ?_⟩
  obtain ⟨d₁, m, hd1_ge, hd1_le, hd1_mod, hm_eq, hm_ge, hm_W⟩ := big_unit hW
  have hℓm : ℓ ≤ m * (200 * L₀) := calc
    ℓ ≤ L₀ * (2 * W + 1) := hℓ
    _ ≤ L₀ * (200 * m) := Nat.mul_le_mul_left L₀ hm_W
    _ = m * (200 * L₀) := by ring
  have hq_le : ℓ / m ≤ 200 * L₀ := Nat.div_le_of_le_mul' hℓm
  have hdiv : ℓ / m * m + ℓ % m = ℓ := Nat.div_add_mod' ℓ m
  have hr_lt : ℓ % m < 2 * (2 * d₁ + 1) := by
    rw [← hm_eq]
    exact Nat.mod_lt ℓ (by omega)
  obtain ⟨T, hTlen, hTsum, hTmem⟩ := rem_split hd1_le hr_lt
  refine ⟨List.replicate (ℓ / m) m ++ T, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · rw [List.sum_append, List.sum_const_nat, hTsum, hdiv]
  · intro s hs
    rcases List.mem_append.1 hs with hs_rep | hs_T
    · exact Or.inr ⟨d₁, hd1_ge, hd1_le, hd1_mod, (List.eq_of_mem_replicate hs_rep).trans hm_eq⟩
    · exact hTmem s hs_T

end LargeTrees.LongChains

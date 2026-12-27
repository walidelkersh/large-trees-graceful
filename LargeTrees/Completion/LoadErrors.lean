import LargeTrees.Completion.Marginals
import LargeTrees.Completion.SliceErrors

/-! D.3 §2. A bound on every label and length load after the
per-pair errors, the two end errors and the volume error.
For the final use of the triangle inequality compare
Graceful/Correction.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {q ε : ℝ} {ω : Colouring n} {A : Finset (Pair n)}

theorem Kernels.label_bound (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (hbig : 128 ≤ ε*n) (h : Kernels q ε n ω) (a : Fin n) :
    |labelEnd q ω a - 2*(q*n)*boundaryMass a| ≤ 2*ε := by
  have ht := h (false,a)
  rw [score_label,abs_le] at ht
  have h₀ := forecast_label hn hq hq' a
  have hm : 0 ≤ boundaryMass a ∧ n * boundaryMass a ≤ 128 := prior_label_bounds hn 0 a
  have hu := uProb_bounds hn hq a
  have h₁ := mul_nonneg hm.1 hu.1
  have h₂ := mul_le_of_le_one_right hm.1 (show uProb q a ≤ 1 by linarith only [hu.2,hq'])
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₃ : boundaryMass a ≤ ε := by
    by_contra! hlt
    linarith only [hbig,hm.2,mul_lt_mul_of_pos_left hlt hn']
  rw [abs_le]
  constructor <;> linarith only [ht,h₀,h₁,h₂,h₃]

theorem Kernels.length_bound (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (he : 0 ≤ ε) (h : Kernels q ε n ω) {d : Fin n} (hd : d ∈ lengthSet n) :
    |lengthEnd q ω d - 2*(q*n)*endMarginal 0 d| ≤ 2*ε := by
  have ht := h (true,d)
  have hp := (mem_filter.mp hd).2.1
  rw [score_length _ _ hp,forecast_length hn hq hq' hp] at ht
  exact ht.trans (by linarith)

theorem pair_count_error (hc : CountOK q ε n (poolSlots ω A)) :
    |(A.card : ℝ) - q*n| ≤ ε*n := by
  unfold CountOK poolSlots at hc
  rwa [rows_resources] at hc

theorem scaled_error {f s k k₀ z : ℝ} (he : 0 ≤ ε) (hf : 0 ≤ f ∧ f ≤ cap q)
    (hs : 0 ≤ s ∧ n * s ≤ 640) (hu : f * (k₀ + (q*n)*s) = 1)
    (hk : |k - k₀| ≤ 2*ε) (ha : |(A.card : ℝ) - q*n| ≤ ε*n)
    (hz : |z - f * (k + A.card*s)| ≤ 9*ε) :
    |z - 1| ≤ (9 + 642*cap q)*ε := by
  have h₁ : |((A.card:ℝ) - q*n)*s| ≤ 640*ε := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right ha hs.1).trans
      (by rw [mul_assoc,mul_comm 640]; exact mul_le_mul_of_nonneg_left hs.2 he)
  have h₂ : |k - k₀ + ((A.card:ℝ) - q*n)*s| ≤ 642*ε :=
    (abs_add_le _ _).trans (by linarith only [hk,h₁])
  have h₃ : f * (k + A.card*s) - 1 =
      f * (k - k₀ + ((A.card:ℝ) - q*n)*s) := by rw [← hu]; ring
  apply (abs_sub_le _ (f * (k + A.card*s)) _).trans
  rw [h₃,abs_mul,abs_of_nonneg hf.1]
  have h₄ := mul_le_mul hf.2 h₂ (abs_nonneg _) (hf.1.trans hf.2)
  linarith only [hz,h₄]

theorem pos_error (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (he : 0 ≤ ε)
    (hbig : 128 ≤ ε*n) (ha : IsPairing (initE ω) A) (hc : CountOK q ε n (poolSlots ω A))
    (hs : Slices q ε n ω) (hk : Kernels q ε n ω) {a : Fin n} (h : a ∈ initP ω) :
    |totalLoad q ω A (pos a) - 1| ≤ (9 + 642*cap q)*ε := by
  have hu := label_unit hn hq h
  rw [pProb_split] at hu
  have hz := hs.total_label ha (by omega) he a
  rw [label_target_sum q ha] at hz
  exact scaled_error he (factor_bounds hn hq hq') (labelInterior_bounds hn a) hu
    (hk.label_bound hn hq hq' hbig a) (pair_count_error hc) hz

theorem diff_error (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (he : 0 ≤ ε)
    (ha : IsPairing (initE ω) A) (hc : CountOK q ε n (poolSlots ω A))
    (hs : Slices q ε n ω) (hk : Kernels q ε n ω) {d : Fin n} (h : d ∈ initD ω) :
    |totalLoad q ω A (diff d) - 1| ≤ (9 + 642*cap q)*ε := by
  have hd := (mem_filter.mp h).1
  have hu := length_unit hn hq h
  rw [dProb_split q hd] at hu
  have hz := hs.total_diff ha (by omega) he d
  rw [edge_target_sum q ha] at hz
  exact scaled_error he (factor_bounds hn hq hq') (diffInterior_bounds hn d) hu
    (hk.length_bound hn hq hq' he hd) (pair_count_error hc) hz

end LargeTrees.Completion

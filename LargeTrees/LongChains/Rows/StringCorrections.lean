import Mathlib

/-!
# Classes 3/4: corrections of the strings

`f` is the free capacity (availability minus the loads without corrections). `corr_lab`, `corr_len` give the corrections required by `exists_string`:
total `0`, small, and the corrected load stays below the capacity. Only the *total* capacity must be nonnegative (after cutting it off at `K`).
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Linear interpolation between the nodes `D*b`. -/
noncomputable def itp (b : ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ := (g (d/b) * ((b:ℝ) - (d%b : ℕ)) + g (d/b+1) * (d%b : ℕ)) / b

theorem itp_eq {b : ℕ} (g : ℕ → ℝ) {D r : ℕ} (hr : r < b) : itp b g (D*b+r) = (g D * ((b:ℝ) - r) + g (D+1) * r) / b := by
  have h1 : (D*b+r)/b = D := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have h2 : (D*b+r)%b = r := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold itp; rw [h1, h2]

theorem itp_abs {b : ℕ} (hb : 0 < b) {g : ℕ → ℝ} {K : ℝ} (hg : ∀ D, |g D| ≤ K) (d : ℕ) : |itp b g d| ≤ K := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : ((d%b : ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt d hb).le
  have h2 : (0:ℝ) ≤ (d%b : ℕ) := Nat.cast_nonneg _
  have h3 := abs_le.1 (hg (d/b)); have h4 := abs_le.1 (hg (d/b+1))
  unfold itp
  rw [abs_div, abs_of_pos b0, div_le_iff₀ b0, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h3.1 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_right h3.2 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_right h4.1 h2, mul_le_mul_of_nonneg_right h4.2 h2]

theorem min_abs {x K : ℝ} (h : -K ≤ x) (hK : 0 ≤ K) : |min x K| ≤ K := abs_le.2 ⟨le_min h (by linarith), min_le_right _ _⟩

/-- **Correction of the labels.** -/
theorem corr_lab {M : ℕ} (hM : 0 < M) {S K : ℝ} (hS : 0 < S) (hK : 0 ≤ K) {f : ℕ → ℝ} (hf : ∀ x < M, -K ≤ f x) (h0 : 0 ≤ ∑ x ∈ range M, min (f x) K) :
    ∃ (a : ℕ → ℝ) (s : ℝ), 0 ≤ s ∧ (∀ x, |a x| ≤ 2*K/S) ∧ ∑ x ∈ range M, a x = 0 ∧ ∀ x < M, S * a x ≤ f x - s := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨s, hs⟩ : ∃ s, s = (∑ x ∈ range M, min (f x) K) / M := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ div_nonneg h0 M0.le
  have s1 : s ≤ K := by
    rw [hs, div_le_iff₀ M0]
    exact (sum_le_sum fun x _ => min_le_right (f x) K).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul, mul_comm])
  refine ⟨fun x => if x < M then (min (f x) K - s)/S else 0, s, s0, fun x => ?_, ?_, fun x hx => ?_⟩
  · dsimp only; split_ifs with h
    · have h1 := abs_le.1 (min_abs (hf x h) hK)
      rw [abs_div, abs_of_pos hS]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) hS.le
    · rw [abs_zero]; positivity
  · rw [sum_congr rfl fun x hx => if_pos (mem_range.1 hx), ← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hs]
    field_simp
  · dsimp only; rw [if_pos hx, mul_div_cancel₀ _ hS.ne']; linarith [min_le_left (f x) K]

/-- **Correction of the lengths.** Below `16ub` as for the labels; above, prescribed by nodes `g` with `g (20u) = 0`. -/
theorem corr_len {u b : ℕ} (hu : 0 < u) (hb : 0 < b) {S K : ℝ} (hS : 0 < S) (hK : 0 ≤ K) {f g : ℕ → ℝ} (hf : ∀ d ≤ 16*(u*b), -K ≤ f d) (hg : ∀ D, |g D| ≤ K) (hN : g (20*u) = 0)
    (h0 : 0 ≤ ∑ d ∈ range (16*(u*b)+1), min (f d) K + ∑ d ∈ Ico (16*(u*b)+1) (20*(u*b)), itp b g d) :
    ∃ (t τ : ℕ → ℝ) (s : ℝ), 0 ≤ s ∧ (∀ d, |t d| ≤ 3*K/S) ∧ ∑ d ∈ range (20*(u*b)), t d = 0 ∧ (∀ D, |τ D| ≤ 3*K/S) ∧ τ (20*u) = 0 ∧
      (∀ D r, 16*(u*b) < D*b+r → D < 20*u → r < b → t (D*b+r) = (τ D * (b-r) + τ (D+1) * r) / b) ∧
      (∀ d ≤ 16*(u*b), S * t d ≤ f d - s) ∧ (∀ d, 16*(u*b) < d → S * t d = itp b g d) ∧ ∀ D, τ D = g D / S := by
  have m0 : 0 < u*b := Nat.mul_pos hu hb
  obtain ⟨m, hm⟩ : ∃ m, m = u*b := ⟨_, rfl⟩
  rw [← hm] at m0 hf h0 ⊢
  have M0 : (0:ℝ) < (16*m+1 : ℕ) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (∑ d ∈ range (16*m+1), min (f d) K + ∑ d ∈ Ico (16*m+1) (20*m), itp b g d) / (16*m+1 : ℕ) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ div_nonneg h0 M0.le
  have s1 : s ≤ 2*K := by
    rw [hs, div_le_iff₀ M0]
    have h1 : ∑ d ∈ range (16*m+1), min (f d) K ≤ (16*m+1 : ℕ) * K := (sum_le_sum fun x _ => min_le_right (f x) K).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have h2 : ∑ d ∈ Ico (16*m+1) (20*m), itp b g d ≤ (20*m-(16*m+1) : ℕ) * K := (sum_le_sum fun d _ => (abs_le.1 (itp_abs hb hg d)).2).trans_eq (by rw [sum_const, Nat.card_Ico, nsmul_eq_mul])
    have h3 : ((20*m-(16*m+1) : ℕ):ℝ) ≤ (16*m+1 : ℕ) := by exact_mod_cast (by omega : 20*m-(16*m+1) ≤ 16*m+1)
    nlinarith
  have k3 : K/S ≤ 3*K/S := div_le_div_of_nonneg_right (by linarith) hS.le
  refine ⟨fun d => if d ≤ 16*m then (min (f d) K - s)/S else itp b g d / S, fun D => g D / S, s, s0, fun d => ?_, ?_, fun D => ?_, by dsimp only; rw [hN, zero_div], fun D r h1 _ h3 => ?_, fun d hd => ?_, fun d hd => ?_, fun _ => rfl⟩
  · dsimp only; split_ifs with h
    · have h1 := abs_le.1 (min_abs (hf d h) hK)
      rw [abs_div, abs_of_pos hS]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) hS.le
    · rw [abs_div, abs_of_pos hS]
      exact (div_le_div_of_nonneg_right (itp_abs hb hg d) hS.le).trans k3
  · rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (16*m+1)) (by omega : 16*m+1 ≤ 20*m), ← range_eq_Ico,
      sum_congr rfl fun d hd => if_pos (show d ≤ 16*m by have := mem_range.1 hd; omega), sum_congr rfl fun d hd => if_neg (show ¬ d ≤ 16*m by have := (mem_Ico.1 hd).1; omega),
      ← sum_div, ← sum_div, ← add_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have : ((16*m+1 : ℕ):ℝ) * s = ∑ d ∈ range (16*m+1), min (f d) K + ∑ d ∈ Ico (16*m+1) (20*m), itp b g d := by rw [hs]; field_simp
    rw [this]; ring
  · rw [abs_div, abs_of_pos hS]; exact (div_le_div_of_nonneg_right (hg D) hS.le).trans k3
  · dsimp only; rw [if_neg (by omega), itp_eq g h3]; ring
  · dsimp only; rw [if_pos hd, mul_div_cancel₀ _ hS.ne']; linarith [min_le_left (f d) K]
  · dsimp only; rw [if_neg (by omega), mul_div_cancel₀ _ hS.ne']

end LargeTrees.LongChains

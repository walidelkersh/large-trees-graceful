import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Rates of the bulk for medium piles

`rmp`: density of chain vertices at a depth, a staircase that starts at depth `2 J₀`. `Tt`: rate of leaves at a site near one end, as a function of the
distance of the leaf label from that end. `sf`: the smallest rate in a window, so that a shift of the site label does no harm. The load identities:
`lab_load`, `len_load`.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset

/-- Chain density at depth `k`. -/
def rmp (c D : ℝ) (J₀ k : ℕ) : ℝ := c * min 1 (D * Nat.log 2 (k / J₀))

/-- Probability that the length `d` is not drawn. -/
def Pl (m J : ℕ) (q τ : ℝ) (d : ℕ) : ℝ := if d + J ≤ m then 1 - q * (1 + τ * (1 - 2 * d / m)) else 1

/-- Rate of leaves with the label at the other end, at depth `k`. -/
def far (m J J₀ : ℕ) (q τ c D : ℝ) (k : ℕ) : ℝ := (Pl m J q τ (m - k) - rmp c D J₀ (k/2)) / 2

/-- Rate of leaves with the label at the same end, at depth `k`. -/
def nea (m J J₀ : ℕ) (q τ c D : ℝ) (k : ℕ) : ℝ := 1 - q - rmp c D J₀ k - far m J J₀ q τ c D k

/-- Rate of leaves at distance `t`. -/
def rte (m J J₀ : ℕ) (q τ c D : ℝ) (t : ℕ) : ℝ :=
  if t < J₀ ∨ m < t + J₀ then 0 else if 2*t < m then nea m J J₀ q τ c D t else if m < 2*t then far m J J₀ q τ c D (m - t) else 0

/-- Smallest value in the window `[t-H, t]`. -/
def sf (H : ℕ) (T : ℕ → ℝ) (t : ℕ) : ℝ := (range (H+1)).inf' ⟨0, mem_range.2 (Nat.succ_pos H)⟩ fun h => T (t - h)

structure Rt (m J J₀ n : ℕ) (q τ c D : ℝ) : Prop where
  q0 : 0 < q
  q4 : q ≤ 1/4
  t0 : 0 ≤ τ
  t1 : τ ≤ 1
  c0 : 0 ≤ c
  D0 : 0 < D
  cD : c * (1 + D) ≤ 1 - 2*q
  J0 : 0 < J₀
  top : J₀ * 2^n ≤ J
  n1 : 1 ≤ D * n
  Jm : 4*J ≤ m

variable {m J J₀ n H : ℕ} {q τ c D : ℝ}

theorem sf_le {T : ℕ → ℝ} {t h : ℕ} (hh : h ≤ H) : sf H T (t + h) ≤ T t := by
  have h1 := inf'_le (s:=range (H+1)) (fun h' => T (t + h - h')) (mem_range.2 (Nat.lt_succ_of_le hh))
  rwa [Nat.add_sub_cancel] at h1

theorem sf_le' {T : ℕ → ℝ} (t : ℕ) : sf H T t ≤ T t := sf_le (h:=0) (Nat.zero_le _)

theorem sf_nonneg {T : ℕ → ℝ} (h : ∀ t, 0 ≤ T t) (t : ℕ) : 0 ≤ sf H T t := le_inf' _ _ fun _ _ => h _

theorem le_sf {T : ℕ → ℝ} {t : ℕ} {b : ℝ} (h : ∀ h' ≤ H, b ≤ T (t - h')) : b ≤ sf H T t :=
  le_inf' _ _ fun h' hh => h h' (Nat.lt_succ_iff.1 (mem_range.1 hh))

theorem rmp_nonneg (hc : 0 ≤ c) (hD : 0 ≤ D) (k : ℕ) : 0 ≤ rmp c D J₀ k := mul_nonneg hc (le_min zero_le_one (mul_nonneg hD (Nat.cast_nonneg _)))
theorem rmp_le (hc : 0 ≤ c) (k : ℕ) : rmp c D J₀ k ≤ c := mul_le_of_le_one_right hc (min_le_left _ _)
theorem rmp_mono (hc : 0 ≤ c) (hD : 0 ≤ D) {k k' : ℕ} (h : k ≤ k') : rmp c D J₀ k ≤ rmp c D J₀ k' :=
  mul_le_mul_of_nonneg_left (min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.log_mono_right (Nat.div_le_div_right h))) hD)) hc
theorem rmp_low {k : ℕ} (h : k < 2*J₀) : rmp c D J₀ k = 0 := by
  have h1 : k / J₀ < 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h)
  rw [rmp, Nat.log_eq_zero_iff.2 (.inl h1), Nat.cast_zero, mul_zero, min_eq_right zero_le_one, mul_zero]
theorem rmp_top (h : Rt m J J₀ n q τ c D) {k : ℕ} (hk : J ≤ k) : rmp c D J₀ k = c := by
  have h1 : 2^n ≤ k / J₀ := (Nat.le_div_iff_mul_le h.J0).2 (by rw [mul_comm]; exact h.top.trans hk)
  have h2 : n ≤ Nat.log 2 (k / J₀) := Nat.le_log_of_pow_le one_lt_two h1
  rw [rmp, min_eq_left (h.n1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) h.D0.le)), mul_one]
/-- The staircase climbs slowly. -/
theorem rmp_half (hc : 0 ≤ c) (hD : 0 ≤ D) (k : ℕ) : rmp c D J₀ k ≤ rmp c D J₀ (k/2) + c * D := by
  rw [rmp, rmp, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 : Nat.log 2 (k/2/J₀) = Nat.log 2 (k/J₀) - 1 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, Nat.log_div_base]
  have h2 : (Nat.log 2 (k/J₀) : ℝ) ≤ Nat.log 2 (k/2/J₀) + 1 := by rw [h1]; exact_mod_cast (show Nat.log 2 (k/J₀) ≤ Nat.log 2 (k/J₀) - 1 + 1 by omega)
  have h3 := mul_le_mul_of_nonneg_left h2 hD
  rw [← min_add_add_right]
  refine le_min ((min_le_left _ _).trans (by linarith only [hD])) ((min_le_right _ _).trans (by linarith only [h3]))

theorem Pl_near {d : ℕ} (h : m < d + J) : Pl m J q τ d = 1 := if_neg (by omega)
theorem Pl_mid {d : ℕ} (h : d + J ≤ m) : Pl m J q τ d = 1 - q * (1 + τ * (1 - 2 * d / m)) := if_pos h
theorem frac_le {d : ℕ} (hm : 0 < m) (h : d ≤ m) : |1 - 2 * (d:ℝ) / m| ≤ 1 := by
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (d:ℝ) ≤ m := by exact_mod_cast h
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ h0]; linarith only [h1, h0]
  · have : 0 ≤ 2 * (d:ℝ) / m := by positivity
    linarith only [this]

theorem Rt.mpos (h : Rt m J J₀ n q τ c D) : 0 < m := by
  have h1 := h.top
  have h2 : 0 < J₀ * 2^n := Nat.mul_pos h.J0 (by positivity)
  have h3 := h.Jm
  omega

theorem Pl_ge (h : Rt m J J₀ n q τ c D) {d : ℕ} (hd : d ≤ m) : 1 - 2*q ≤ Pl m J q τ d := by
  unfold Pl
  have h1 := h.q0
  split
  · have h2 := (abs_le.1 (frac_le h.mpos hd)).2
    have h3 : τ * (1 - 2 * d / m) ≤ 1 := (mul_le_mul_of_nonneg_left h2 h.t0).trans (by linarith only [h.t1])
    have h4 := mul_le_mul_of_nonneg_left h3 h1.le
    linarith only [h4]
  · linarith only [h1]
theorem Pl_le (h : Rt m J J₀ n q τ c D) {d : ℕ} (hd : d ≤ m) : Pl m J q τ d ≤ 1 := by
  unfold Pl
  split
  · have h2 := (abs_le.1 (frac_le h.mpos hd)).1
    have h3 : -1 ≤ τ * (1 - 2 * d / m) := by
      have := mul_le_mul_of_nonneg_left h2 h.t0
      linarith only [this, h.t1]
    have h4 := mul_nonneg h.q0.le (by linarith only [h3] : 0 ≤ 1 + τ * (1 - 2 * d / m))
    linarith only [h4]
  · exact le_rfl

/-- The two ends of a length are tilted in opposite directions. -/
theorem Pl_add (h : Rt m J J₀ n q τ c D) {k : ℕ} (hk : J ≤ k) (hk' : k + J ≤ m) : Pl m J q τ (m - k) + Pl m J q τ k = 2 * (1 - q) := by
  have h0 : (m:ℝ) ≠ 0 := by exact_mod_cast h.mpos.ne'
  rw [Pl_mid (by omega), Pl_mid hk', Nat.cast_sub (by omega)]
  field_simp
  ring

theorem far_nonneg (h : Rt m J J₀ n q τ c D) (k : ℕ) : 0 ≤ far m J J₀ q τ c D k := by
  have h1 := Pl_ge h (d:=m-k) (Nat.sub_le _ _)
  have h2 := rmp_le (D:=D) (J₀:=J₀) h.c0 (k/2)
  have h3 : c ≤ c * (1 + D) := le_mul_of_one_le_right h.c0 (by linarith only [h.D0])
  have h4 := h.cD
  unfold far
  linarith only [h1, h2, h3, h4]

theorem nea_nonneg (h : Rt m J J₀ n q τ c D) (k : ℕ) : 0 ≤ nea m J J₀ q τ c D k := by
  have h1 := Pl_le h (d:=m-k) (Nat.sub_le _ _)
  have h2 := rmp_le (D:=D) (J₀:=J₀) h.c0 k
  have h3 := rmp_half (J₀:=J₀) h.c0 h.D0.le k
  have h4 := h.cD
  unfold nea far
  linarith only [h1, h2, h3, h4]

theorem rte_nonneg (h : Rt m J J₀ n q τ c D) (t : ℕ) : 0 ≤ rte m J J₀ q τ c D t := by
  unfold rte
  split
  · exact le_rfl
  split
  · exact nea_nonneg h t
  split
  · exact far_nonneg h _
  · exact le_rfl

theorem rte_le_near (h : Rt m J J₀ n q τ c D) {t : ℕ} (ht : 2*t < m) : rte m J J₀ q τ c D t ≤ nea m J J₀ q τ c D t := by
  unfold rte
  split
  · exact nea_nonneg h t
  · exact le_rfl
theorem rte_le_far (h : Rt m J J₀ n q τ c D) {t : ℕ} (ht : m < 2*t) : rte m J J₀ q τ c D t ≤ far m J J₀ q τ c D (m-t) := by
  by_cases h1 : t < J₀ ∨ m < t + J₀
  · rw [rte, if_pos h1]; exact far_nonneg h _
  · rw [rte, if_neg h1, if_neg (by omega), if_pos ht]
theorem rte_mid {t : ℕ} (ht : 2*t = m) : rte m J J₀ q τ c D t = 0 := by
  unfold rte
  split
  · rfl
  · rw [if_neg (by omega), if_neg (by omega)]

/-- **Load of a label.** -/
theorem lab_load (h : Rt m J J₀ n q τ c D) {y : ℕ} (hy : y ≤ m) :
    rte m J J₀ q τ c D y + rte m J J₀ q τ c D (m-y) + rmp c D J₀ (min y (m-y)) ≤ 1 - q := by
  have key {k : ℕ} (hk : 2*k < m) : rte m J J₀ q τ c D k + rte m J J₀ q τ c D (m-k) + rmp c D J₀ k ≤ 1 - q := by
    have h1 := rte_le_near h hk
    have h2 := rte_le_far h (t:=m-k) (by omega)
    rw [show m - (m - k) = k by omega] at h2
    unfold nea at h1
    linarith only [h1, h2]
  rcases lt_trichotomy (2*y) m with h1 | h1 | h1
  · rw [min_eq_left (by omega)]; exact key h1
  · rw [show m - y = y by omega, min_self, rte_mid h1]
    have h2 := rmp_le (D:=D) (J₀:=J₀) h.c0 y
    have h3 : c ≤ c * (1 + D) := le_mul_of_one_le_right h.c0 (by linarith only [h.D0])
    linarith only [h2, h3, h.cD, h.q0]
  · rw [min_eq_right (by omega)]
    have h2 := key (k:=m-y) (by omega)
    rw [show m - (m - y) = y by omega] at h2
    linarith only [h2]

/-- **Load of a length.** The chains supply no length below `J`. -/
theorem len_load (h : Rt m J J₀ n q τ c D) {d : ℕ} (hd : d ≤ m) :
    2 * rte m J J₀ q τ c D d + (if J ≤ d then rmp c D J₀ ((m-d)/2) else 0) ≤ Pl m J q τ d := by
  have hJm := h.Jm
  have hq := h.q0
  have hge := Pl_ge h hd
  have hc1 : c ≤ c * (1 + D) := le_mul_of_one_le_right h.c0 (by linarith only [h.D0])
  have hcD := h.cD
  rcases lt_trichotomy (2*d) m with h1 | h1 | h1
  · have h2 := rte_le_near h h1
    by_cases h3 : J ≤ d
    · rw [if_pos h3, rmp_top h (by omega)]
      have h4 := Pl_add h h3 (by omega)
      have h5 := rmp_le (D:=D) (J₀:=J₀) h.c0 (d/2)
      unfold nea far at h2
      rw [rmp_top h h3] at h2
      linarith only [h2, h4, h5]
    · rw [if_neg h3]
      have h4 : Pl m J q τ (m-d) = 1 := Pl_near (by omega)
      have h5 := rmp_mono (J₀:=J₀) h.c0 h.D0.le (Nat.div_le_self d 2)
      have h6 := rmp_nonneg (J₀:=J₀) h.c0 h.D0.le d
      unfold nea far at h2
      rw [h4] at h2
      linarith only [h2, h5, h6, hge]
  · rw [rte_mid h1]
    have h2 : (if J ≤ d then rmp c D J₀ ((m-d)/2) else 0) ≤ c := by split; exact rmp_le h.c0 _; exact h.c0
    linarith only [h2, hc1, hcD, hge]
  · have h2 := rte_le_far h h1
    rw [if_pos (by omega)]
    unfold far at h2
    rw [show m - (m - d) = d by omega] at h2
    linarith only [h2]

end LargeTrees.Place.Med

import Mathlib.Tactic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Integer tilts (`parents.tex`, "Bulk laws")

A tilt is a map `g` of `[0,n]` with `g 0 = 0`, `g n = n` and increments `0, 1, 2`. `pos U` is its inverse;
the number of `U < n` with `pos U` in `[a,b)` is `g b - g a`. The partner tilt makes the label loads of a
tilted pair add up exactly (`partner_sum`). `window`: the number of `U` for which the sum of two positions lies
in a window of length `w` is `(w/2)(1 + (ε + ε')/2)` up to `20 + 100 l² w`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset

variable {n w : ℕ} {l : ℝ}

structure Tilt (n : ℕ) where
  g : ℕ → ℕ
  zero : g 0 = 0
  top : g n = n
  step : ∀ p, g p ≤ g (p+1) ∧ g (p+1) ≤ g p + 2

namespace Tilt
variable (T : Tilt n)

theorem mono : Monotone T.g := monotone_nat_of_le_succ fun p => (T.step p).1

theorem fast {p q : ℕ} (h : p ≤ q) : T.g q ≤ T.g p + 2*(q-p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (Nat.le_add_right _ _)
    have := (T.step (p+k)).2
    rw [← add_assoc] at *
    omega

/-- Position at time `U`. -/
def pos (U : ℕ) : ℕ := Nat.findGreatest (fun p => T.g p ≤ U) n

theorem pos_le (U : ℕ) : T.pos U ≤ n := Nat.findGreatest_le n

theorem g_pos (U : ℕ) : T.g (T.pos U) ≤ U :=
  Nat.findGreatest_spec (P:=fun p => T.g p ≤ U) (Nat.zero_le n) (by show T.g 0 ≤ U; rw [T.zero]; exact Nat.zero_le _)

theorem le_pos {U a : ℕ} (ha : a ≤ n) : a ≤ T.pos U ↔ T.g a ≤ U :=
  ⟨fun h => (T.mono h).trans (T.g_pos U), fun h => Nat.le_findGreatest ha h⟩

theorem pos_lt {U : ℕ} (hU : U < n) : T.pos U < n := by
  refine lt_of_le_of_ne (T.pos_le U) fun h => ?_
  have := T.g_pos U
  rw [h, T.top] at this
  omega

theorem lt_g {U : ℕ} (hU : U < n) : U < T.g (T.pos U + 1) := by
  by_contra h
  have := (T.le_pos (U:=U) (T.pos_lt hU)).2 (not_lt.1 h)
  omega

theorem pos_mono : Monotone T.pos := fun U _ h =>
  (T.le_pos (T.pos_le U)).2 ((T.g_pos U).trans h)

theorem near {U : ℕ} (hU : U < n) : T.g (T.pos U) ≤ U ∧ U ≤ T.g (T.pos U) + 1 := by
  have := T.lt_g hU
  have := (T.step (T.pos U)).2
  exact ⟨T.g_pos U, by omega⟩

theorem filter_pos {a b : ℕ} (hb : b ≤ n) (hab : a ≤ b) :
    ((range n).filter fun U => a ≤ T.pos U ∧ T.pos U < b) = Ico (T.g a) (T.g b) := by
  ext U
  rw [mem_filter, mem_range, mem_Ico, T.le_pos (hab.trans hb), ← not_le (a:=b), T.le_pos hb, not_le]
  have := T.mono hb
  rw [T.top] at this
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The complementary tilt, read from the other end. -/
def partner : Tilt n where
  g p := if p ≤ n then 2*p + T.g (n-p) - n else p
  zero := by simp [T.top]
  top := by simp [T.zero]; omega
  step p := by
    have h1 := T.fast (Nat.sub_le n p)
    rw [T.top] at h1
    by_cases h : p + 1 ≤ n
    · have h2 := T.step (n-(p+1))
      have h3 := T.fast (Nat.sub_le n (p+1))
      rw [T.top] at h3
      rw [show n-(p+1)+1 = n-p by omega] at h2
      rw [if_pos (by omega : p ≤ n), if_pos h]
      omega
    · rw [if_neg h]
      by_cases h' : p ≤ n
      · obtain rfl : p = n := by omega
        rw [if_pos le_rfl, Nat.sub_self, T.zero]; omega
      · rw [if_neg h']; omega

/-- Exact uniformity of a tilted pair on windows. -/
theorem partner_sum {x : ℕ} (hx : x < n) (hw : w ≤ x + 1) :
    (T.g (x+1) - T.g (x+1-w)) + (T.partner.g (n-1-x+w) - T.partner.g (n-1-x)) = 2*w := by
  have h1 := T.mono (Nat.sub_le (x+1) w)
  have h2 := T.fast (Nat.sub_le (x+1) w)
  have h3 := T.fast (show x+1 ≤ n from hx)
  rw [T.top] at h3
  show _ + ((if _ then _ else _) - (if _ then _ else _)) = _
  rw [if_pos (by omega), if_pos (by omega), show n-(n-1-x+w) = x+1-w by omega,
    show n-(n-1-x) = x+1 by omega]
  omega

end Tilt

/-- `ε` is the relative density of the tilt `T` up to second order. -/
structure Slope (T : Tilt n) (ε : ℕ → ℝ) (l : ℝ) : Prop where
  bound : ∀ p ≤ n, |ε p| ≤ l
  lip : ∀ p ≤ n, ∀ q ≤ n, |ε p - ε q| ≤ 4*l*|(p:ℝ) - q|/n
  inc : ∀ p q, p ≤ q → q ≤ n →
    |((T.g q : ℝ) - T.g p) - ((q:ℝ) - p)*(1 + ε p)| ≤ 1 + 8*l*((q:ℝ) - p)^2/n

theorem inv_step {x D e r l B : ℝ} (hl : l ≤ 1/100) (he : |e| ≤ l) (hx : 0 ≤ x)
    (hr : x*(1+e) - D = r) (hB : |r| ≤ 2 + B) (hB0 : 0 ≤ B) :
    |x - D*(1-e)| ≤ 3 + 2*B + l^2*x := by
  have h1 : x - D*(1-e) = x*e^2 + (1-e)*r := by rw [← hr]; ring
  have h2 := abs_le.1 he
  have h3 := abs_le.1 hB
  have h4 : e^2 ≤ l^2 := sq_le_sq' h2.1 h2.2
  have h5 := mul_le_mul_of_nonneg_left h4 hx
  have h6 := mul_nonneg hx (sq_nonneg e)
  rw [h1, abs_le]
  constructor <;> nlinarith only [h2.1, h2.2, h3.1, h3.2, hl, hB0, h5, h6]

namespace Slope
variable {T T' : Tilt n} {ε ε' : ℕ → ℝ}

theorem pos_diff (h : Slope T ε l) (hl : l ≤ 1/100) {U V : ℕ} (hUV : U ≤ V) (hV : V < n) :
    |((T.pos V : ℝ) - T.pos U) - ((V:ℝ) - U)*(1 - ε (T.pos U))| ≤
      3 + 16*l*((T.pos V : ℝ) - T.pos U)^2/n + l^2*((T.pos V : ℝ) - T.pos U) := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have h1 := T.pos_mono hUV
  have h1' : (T.pos U : ℝ) ≤ T.pos V := by exact_mod_cast h1
  have h2 := h.inc _ _ h1 (T.pos_le V)
  have h3 := T.near (hUV.trans_lt hV)
  have h4 := T.near hV
  have a1 : (T.g (T.pos U) : ℝ) ≤ U := by exact_mod_cast h3.1
  have a2 : (U:ℝ) ≤ T.g (T.pos U) + 1 := by exact_mod_cast h3.2
  have a3 : (T.g (T.pos V) : ℝ) ≤ V := by exact_mod_cast h4.1
  have a4 : (V:ℝ) ≤ T.g (T.pos V) + 1 := by exact_mod_cast h4.2
  have h5 := abs_le.1 h2
  have h6 := inv_step (D:=(V:ℝ)-U) (B:=8*l*((T.pos V : ℝ) - T.pos U)^2/n) hl
    (h.bound _ (T.pos_le U)) (sub_nonneg.2 h1') rfl
    (abs_le.2 ⟨by linarith only [h5.1, h5.2, a1, a2, a3, a4], by
      linarith only [h5.1, h5.2, a1, a2, a3, a4]⟩) (by positivity)
  refine h6.trans (le_of_eq ?_)
  ring

theorem pos_near (h : Slope T ε l) {U : ℕ} (hU : U < n) : |(T.pos U : ℝ) - U| ≤ 2 + 9*l*n := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le U).trans_lt hU
  have h2 := abs_le.1 (h.inc 0 _ (Nat.zero_le _) (T.pos_le U))
  have h3 := T.near hU
  have a1 : (T.g (T.pos U) : ℝ) ≤ U := by exact_mod_cast h3.1
  have a2 : (U:ℝ) ≤ T.g (T.pos U) + 1 := by exact_mod_cast h3.2
  have a3 : (T.pos U : ℝ) ≤ n := by exact_mod_cast T.pos_le U
  have a4 : (0:ℝ) ≤ T.pos U := Nat.cast_nonneg _
  have h4 := abs_le.1 (h.bound 0 (Nat.zero_le _))
  rw [T.zero, Nat.cast_zero, sub_zero, sub_zero] at h2
  have h5 : 8*l*(T.pos U : ℝ)^2/n ≤ 8*l*n := by
    rw [div_le_iff₀ hn]
    nlinarith only [mul_le_mul a3 a3 a4 hn.le, hl0]
  have h6 : |(T.pos U : ℝ)*ε 0| ≤ l*n := by
    rw [abs_mul, abs_of_nonneg a4, mul_comm]
    exact mul_le_mul (h.bound 0 (Nat.zero_le _)) a3 a4 hl0
  have h7 := abs_le.1 h6
  rw [abs_le]
  constructor <;> linarith only [h2.1, h2.2, a1, a2, h5, h7.1, h7.2]

theorem pos_succ (h : Slope T ε l) (hl : l ≤ 1/100) {U : ℕ} (hU : U + 1 < n) :
    T.pos (U+1) ≤ T.pos U + 4 := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hU
  have h1 := h.pos_diff hl (Nat.le_succ U) hU
  have h2 := T.pos_mono (Nat.le_succ U)
  have h2' : (T.pos U : ℝ) ≤ T.pos (U+1) := by exact_mod_cast h2
  have h3 : (T.pos (U+1) : ℝ) ≤ n := by exact_mod_cast T.pos_le _
  have h4 : (0:ℝ) ≤ T.pos U := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x, x = (T.pos (U+1) : ℝ) - T.pos U := ⟨_, rfl⟩
  rw [show ((T.pos U.succ : ℕ) : ℝ) = T.pos (U+1) from rfl, ← hx] at h1
  have h5 : 16*l*x^2/n ≤ 16*l*x := by
    rw [div_le_iff₀ hn]
    have : x*x ≤ x*n := mul_le_mul_of_nonneg_left (by linarith only [hx, h3, h4])
      (by linarith only [hx, h2'])
    nlinarith only [this, hl0]
  have h6 := abs_le.1 (h.bound _ (T.pos_le U))
  have h7 := (abs_le.1 h1).2
  push_cast at h7
  have hx0 : 0 ≤ x := by linarith only [hx, h2']
  have h8 : l^2*x ≤ 1/100*x := by
    refine mul_le_mul_of_nonneg_right ?_ hx0
    nlinarith only [hl0, hl]
  have h9 : 16*l*x ≤ 16/100*x := by nlinarith only [hl, hx0]
  have h10 : x < 5 := by nlinarith only [h5, h6.1, h7, h8, h9, hl, hx0]
  have h11 : (T.pos (U+1) : ℝ) < T.pos U + 5 := by linarith only [hx, h10]
  have h12 : T.pos (U+1) < T.pos U + 5 := by exact_mod_cast h11
  omega

end Slope

/-- A monotone function crosses `k` once. -/
theorem crossing {F : ℕ → ℕ} (hF : Monotone F) (n k : ℕ) :
    ∃ a ≤ n, ∀ U < n, (F U ≤ k ↔ U < a) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun U hU => absurd hU (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih
    by_cases hn : F n ≤ k
    · refine ⟨n+1, le_rfl, fun U hU => ⟨fun _ => hU, fun _ => (hF (by omega)).trans hn⟩⟩
    · refine ⟨a, by omega, fun U hU => ?_⟩
      rcases Nat.lt_or_ge U n with h1 | h1
      · exact h U h1
      · obtain rfl : U = n := by omega
        exact ⟨fun h2 => absurd h2 hn, fun h2 => by omega⟩

theorem solve {D w e l R : ℝ} (hw : 0 ≤ w) (he : |e| ≤ l) (hl : l ≤ 1/100)
    (h : |w - 2*D*(1-e)| ≤ R) : |D - w/2*(1+e)| ≤ R + w*l^2 := by
  have h1 := abs_le.1 he
  have h2 : e^2 ≤ l^2 := sq_le_sq' h1.1 h1.2
  have h3 : 2*(1-e)*(D - w/2*(1+e)) = -(w - 2*D*(1-e)) + w*e^2 := by ring
  have h4 : |2*(1-e)*(D - w/2*(1+e))| ≤ R + w*l^2 := by
    rw [h3]
    refine (abs_add _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 hw
  rw [abs_mul, abs_of_nonneg (by linarith only [h1.2, hl] : 0 ≤ 2*(1-e))] at h4
  nlinarith only [h4, abs_nonneg (D - w/2*(1+e)), h1.2, hl]

/-- One coordinate: the time difference `D` from the position difference `x`. -/
theorem one_side {l w n x D u u₀ x₀ c : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1/100) (hw : 1 ≤ w)
    (hn : 1000*w^2 ≤ n) (hx : 0 ≤ x) (hx1 : x ≤ w + 7) (hD : 0 ≤ D) (hu : |u| ≤ l)
    (h : |x - D*(1-u)| ≤ 3 + 16*l*x^2/n + l^2*x) (hc : |x₀ - c| ≤ 6 + w + 9*l*n)
    (hv : |u - u₀| ≤ 4*l*|x₀ - c|/n) : |x - D*(1-u₀)| ≤ 3.1 + 38*l^2*w := by
  have hn0 : 0 < n := by nlinarith only [hw, hn]
  have hl2 : l^2 ≤ 1/10000 := by nlinarith only [hl0, hl]
  have hl20 := sq_nonneg l
  have s1 : 16*l*x^2/n ≤ 0.011 := by
    rw [div_le_iff₀ hn0]
    have h1 : x^2 ≤ 64*w^2 := by nlinarith only [hx, hx1, hw]
    have h2 : l*x^2 ≤ 1/100*(64*w^2) := mul_le_mul hl h1 (sq_nonneg _) (by norm_num)
    nlinarith only [h2, hn]
  have s2 : l^2*x ≤ l^2*w + 0.001 := by nlinarith only [mul_le_mul_of_nonneg_left hx1 hl20, hl2]
  have h1 := abs_le.1 h
  have h2 := abs_le.1 hu
  have hl2w : l^2*w ≤ 1/10000*w := mul_le_mul_of_nonneg_right hl2 (by linarith only [hw])
  have d0 : D*u ≤ D*(1/100) := mul_le_mul_of_nonneg_left (h2.2.trans hl) hD
  have d1 : D*(99/100) ≤ 1001/1000*w + 11 := by linarith only [h1.1, d0, s1, s2, hx1, hl2w, hw]
  have d2 : |u - u₀| ≤ 28*l*w/n + 36*l^2 := by
    refine hv.trans ?_
    rw [div_add' _ _ _ hn0.ne', div_le_div_iff_of_pos_right hn0]
    have : 4*l*|x₀ - c| ≤ 4*l*(7*w + 9*l*n) := mul_le_mul_of_nonneg_left (by linarith only [hc, hw])
      (by positivity)
    nlinarith only [this]
  have d3 : 28*l*w/n*D ≤ 0.004 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have h3 : D ≤ 13*w := by nlinarith only [d1, hw]
    have h4 : w*D ≤ 13*w^2 := by nlinarith only [h3, hw]
    have h5 : l*(w*D) ≤ 1/100*(13*w^2) := mul_le_mul hl h4 (by positivity) (by norm_num)
    nlinarith only [h5, hn]
  have d4 : 36*l^2*D ≤ 37*l^2*w + 0.05 := by nlinarith only [mul_le_mul_of_nonneg_left d1 hl20, hl2, hl20, hw]
  have d5 : |D*(u - u₀)| ≤ 37*l^2*w + 0.054 := by
    rw [abs_mul, abs_of_nonneg hD]
    have := mul_le_mul_of_nonneg_left d2 hD
    linarith only [this, d3, d4]
  have d6 := abs_le.1 d5
  have h6 : x - D*(1-u₀) = (x - D*(1-u)) - D*(u - u₀) := by ring
  rw [h6, abs_le]
  constructor <;> linarith only [h1.1, h1.2, d6.1, d6.2, s1, s2]

namespace Slope
variable {T T' : Tilt n} {ε ε' : ℕ → ℝ}

theorem pos_zero (h : Slope T ε l) (hl : l ≤ 1/100) (hn : 0 < n) : T.pos 0 ≤ 4 := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : T.g (T.pos 0) = 0 := Nat.le_zero.1 (T.g_pos 0)
  have h2 := (abs_le.1 (h.inc 0 _ (Nat.zero_le _) (T.pos_le 0))).1
  have h3 := (abs_le.1 (h.bound 0 (Nat.zero_le _))).1
  have h4 : (T.pos 0 : ℝ) ≤ n := by exact_mod_cast T.pos_le 0
  obtain ⟨x, hx⟩ : ∃ x, x = (T.pos 0 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Nat.cast_nonneg _
  rw [h1, T.zero, ← hx] at h2
  rw [← hx] at h4
  have h5 : 8*l*(x-(0:ℕ))^2/n ≤ 8*l*x := by
    rw [div_le_iff₀ hn', Nat.cast_zero, sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h4 hx0, hl0]
  push_cast at h2 h5
  have h6 : x < 5 := by nlinarith only [h2, h3, h5, hl, hx0]
  have h7 : T.pos 0 < 5 := by rw [hx] at h6; exact_mod_cast h6
  omega

theorem pos_last (h : Slope T ε l) (hl : l ≤ 1/100) (hn : 0 < n) : n ≤ T.pos (n-1) + 5 := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (T.near (Nat.sub_lt hn one_pos)).2
  have h1' : (n:ℝ) ≤ T.g (T.pos (n-1)) + 2 := by exact_mod_cast (by omega : n ≤ T.g (T.pos (n-1)) + 2)
  have h2 := (abs_le.1 (h.inc _ n (T.pos_le (n-1)) le_rfl)).1
  have h3 := (abs_le.1 (h.bound _ (T.pos_le (n-1)))).1
  have h4 : (T.pos (n-1) : ℝ) ≤ n := by exact_mod_cast T.pos_le _
  have h0 : (0:ℝ) ≤ T.pos (n-1) := Nat.cast_nonneg _
  rw [T.top] at h2
  obtain ⟨x, hx⟩ : ∃ x, x = (n:ℝ) - T.pos (n-1) := ⟨_, rfl⟩
  rw [← hx] at h2
  have hx0 : 0 ≤ x := by linarith only [hx, h4]
  have h5 : 8*l*x^2/n ≤ 8*l*x := by
    rw [div_le_iff₀ hn']
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [hx, h0] : x ≤ n) hx0, hl0]
  have h6 : x < 6 := by nlinarith only [h1', h2, h3, h5, hl, hx0]
  have h7 : (n:ℝ) < T.pos (n-1) + 6 := by linarith only [hx, h6]
  have h8 : n < T.pos (n-1) + 6 := by exact_mod_cast h7
  omega

/-- **The number of times for which a sum of two positions lies in a window.** -/
theorem window (h : Slope T ε l) (h' : Slope T' ε' l) (hl : l ≤ 1/100) (hw : 1 ≤ w)
    (hn : 1000*w^2 ≤ n) {k c : ℕ} (hc : c ≤ n) (hkc : |(k:ℝ) - 2*c| ≤ 2*w) (hk : k + w + 12 ≤ 2*n) :
    |((((range n).filter fun U => k < T.pos U + T'.pos U ∧ T.pos U + T'.pos U ≤ k + w).card : ℕ) : ℝ) -
      w/2*(1 + (ε c + ε' c)/2)| ≤ 20 + 100*l^2*w := by
  have hl0 : 0 ≤ l := (abs_nonneg _).trans (h.bound 0 (Nat.zero_le _))
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hn' : 1000*(w:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by nlinarith only [hw', hn']
  have hnp : 0 < n := by exact_mod_cast hn0
  let F : ℕ → ℕ := fun U => T.pos U + T'.pos U
  have hF : Monotone F := fun U V hUV => Nat.add_le_add (T.pos_mono hUV) (T'.pos_mono hUV)
  obtain ⟨a, ha, ha'⟩ := crossing hF n k
  obtain ⟨b, hb, hb'⟩ := crossing hF n (k+w)
  have hbn : b < n := by
    refine lt_of_le_of_ne hb fun he => ?_
    have h1 := (hb' (n-1) (by omega)).2 (by omega)
    have h2 := h.pos_last hl hnp
    have h3 := h'.pos_last hl hnp
    have h4 : F (n-1) = T.pos (n-1) + T'.pos (n-1) := rfl
    omega
  have hab : a ≤ b := by
    by_contra hh
    have := (hb' b hbn).1 (((ha' b hbn).2 (not_le.1 hh)).trans (Nat.le_add_right _ _))
    omega
  have hcard : ((range n).filter fun U => k < T.pos U + T'.pos U ∧ T.pos U + T'.pos U ≤ k + w) =
      Ico a b := by
    ext U
    rw [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨not_lt.1 fun hh => absurd ((ha' U h1).2 hh) (not_le.2 h2), (hb' U h1).1 h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : U < n := h2.trans hbn
      exact ⟨h3, not_le.1 fun hh => absurd ((ha' U h3).1 hh) (not_lt.2 h1), (hb' U h3).2 h2⟩
  have cross {j e : ℕ} (he : e < n) (hj : ∀ U < n, (F U ≤ j ↔ U < e)) : j < F e ∧ F e ≤ j + 8 := by
    refine ⟨not_le.1 fun hh => absurd ((hj e he).1 hh) (lt_irrefl _), ?_⟩
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · have h1 := h.pos_zero hl hnp
      have h2 := h'.pos_zero hl hnp
      show T.pos 0 + T'.pos 0 ≤ _
      omega
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have h1 := h.pos_succ hl he
      have h2 := h'.pos_succ hl he
      have h3 := (hj e (by omega)).2 (Nat.lt_succ_self e)
      have h4 : F e = T.pos e + T'.pos e := rfl
      show T.pos (e+1) + T'.pos (e+1) ≤ _
      omega
  have h1 := cross (hab.trans_lt hbn) ha'
  have h2 := cross hbn hb'
  rw [hcard, Nat.card_Ico, Nat.cast_sub hab]
  have e1 := h.pos_diff hl hab hbn
  have e2 := h'.pos_diff hl hab hbn
  have m1 : (T.pos a : ℝ) ≤ T.pos b := by exact_mod_cast T.pos_mono hab
  have m2 : (T'.pos a : ℝ) ≤ T'.pos b := by exact_mod_cast T'.pos_mono hab
  have f1 : (k:ℝ) + 1 ≤ T.pos a + T'.pos a := by exact_mod_cast h1.1
  have f2 : (T.pos a : ℝ) + T'.pos a ≤ k + 8 := by exact_mod_cast h1.2
  have f3 : (k:ℝ) + w + 1 ≤ T.pos b + T'.pos b := by exact_mod_cast h2.1
  have f4 : (T.pos b : ℝ) + T'.pos b ≤ k + w + 8 := by exact_mod_cast h2.2
  have p1 := abs_le.1 (h.pos_near (hab.trans_lt hbn))
  have p2 := abs_le.1 (h'.pos_near (hab.trans_lt hbn))
  have b1 := h.lip _ (T.pos_le a) _ hc
  have b2 := h'.lip _ (T'.pos_le a) _ hc
  have b3 := h.bound _ (T.pos_le a)
  have b4 := h'.bound _ (T'.pos_le a)
  have c1 := abs_le.1 (h.bound _ hc)
  have c2 := abs_le.1 (h'.bound _ hc)
  have hD : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.2 (by exact_mod_cast hab)
  have hkc' := abs_le.1 hkc
  have r1 := one_side hl0 hl hw' hn' (sub_nonneg.2 m1) (by linarith only [f1, f4, m2]) hD b3 e1
    (abs_le.2 ⟨by linarith only [f1, f2, p1.1, p1.2, p2.1, p2.2, hkc'.1, hkc'.2], by
      linarith only [f1, f2, p1.1, p1.2, p2.1, p2.2, hkc'.1, hkc'.2]⟩) b1
  have r2 := one_side hl0 hl hw' hn' (sub_nonneg.2 m2) (by linarith only [f1, f4, m1]) hD b4 e2
    (abs_le.2 ⟨by linarith only [f1, f2, p1.1, p1.2, p2.1, p2.2, hkc'.1, hkc'.2], by
      linarith only [f1, f2, p1.1, p1.2, p2.1, p2.2, hkc'.1, hkc'.2]⟩) b2
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have r3 := solve (D:=(b:ℝ)-a) (w:=w) (e:=(ε c + ε' c)/2) (l:=l) (R:=13.2 + 76*l^2*w) (by positivity)
    (abs_le.2 ⟨by linarith only [c1.1, c2.1], by linarith only [c1.2, c2.2]⟩) hl
    (abs_le.2 ⟨by linarith only [r1'.1, r1'.2, r2'.1, r2'.2, f1, f2, f3, f4], by
      linarith only [r1'.1, r1'.2, r2'.1, r2'.2, f1, f2, f3, f4]⟩)
  have h3 : 0 ≤ l^2*w := by positivity
  exact r3.trans (by linarith only [h3])

end Slope

/-! ### The three tilts -/

/-- A tilt from a real function with increments in `[0,2]`. -/
def Tilt.ofReal (n : ℕ) (Q : ℕ → ℝ) (h0 : Q 0 = 0) (hn : Q n = n)
    (hs : ∀ p < n, 0 ≤ Q (p+1) - Q p ∧ Q (p+1) - Q p ≤ 2) : Tilt n where
  g p := if p ≤ n then ⌈Q p⌉₊ else p
  zero := by simp [h0]
  top := by simp [hn]
  step p := by
    by_cases h : p + 1 ≤ n
    · obtain ⟨h1, h2⟩ := hs p h
      rw [if_pos (by omega : p ≤ n), if_pos h]
      refine ⟨Nat.ceil_mono (by linarith only [h1]), Nat.ceil_le.2 ?_⟩
      push_cast
      linarith only [h2, Nat.le_ceil (Q p)]
    · rw [if_neg h]
      by_cases h' : p ≤ n
      · obtain rfl : p = n := by omega
        rw [if_pos le_rfl, hn, Nat.ceil_natCast]; omega
      · rw [if_neg h']; omega

theorem Tilt.ofReal_inc {Q : ℕ → ℝ} {h0 : Q 0 = 0} {hn : Q n = n}
    {hs : ∀ p < n, 0 ≤ Q (p+1) - Q p ∧ Q (p+1) - Q p ≤ 2} (hQ : ∀ p ≤ n, 0 ≤ Q p) {p q : ℕ}
    (hp : p ≤ n) (hq : q ≤ n) : |(((Tilt.ofReal n Q h0 hn hs).g q : ℝ) -
      (Tilt.ofReal n Q h0 hn hs).g p) - (Q q - Q p)| ≤ 1 := by
  have h1 : (Tilt.ofReal n Q h0 hn hs).g q = ⌈Q q⌉₊ := if_pos hq
  have h2 : (Tilt.ofReal n Q h0 hn hs).g p = ⌈Q p⌉₊ := if_pos hp
  rw [h1, h2, abs_le]
  have a1 := Nat.le_ceil (Q q)
  have a2 := Nat.le_ceil (Q p)
  have a3 := Nat.ceil_lt_add_one (hQ q hq)
  have a4 := Nat.ceil_lt_add_one (hQ p hp)
  constructor <;> linarith only [a1, a2, a3, a4]

/-- Relative density `c (2p/n - 1)`: tilt of a vertex with an edge to the separator. -/
def lin (n : ℕ) (c : ℝ) (p : ℕ) : ℝ := c*(2*p/n - 1)

/-- Relative density `c (1 - 4t/n)`, `t = min p (n-p)`: tilt of a leaf parent against its leaf. -/
def tent (n : ℕ) (c : ℝ) (p : ℕ) : ℝ := c*(1 - 4*min (p:ℝ) (n-p)/n)

theorem abs_mul_le {c x B : ℝ} (hx : |x| ≤ B) : |c*x| ≤ |c| * B := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)

/-- A tilt with density `ε`, and its partner with density `-ε(n-p)`. -/
theorem slopes {ε : ℕ → ℝ} {Q : ℕ → ℝ} {h0 : Q 0 = 0} {hn : Q n = n}
    {hs : ∀ p < n, 0 ≤ Q (p+1) - Q p ∧ Q (p+1) - Q p ≤ 2} (hl : 0 ≤ l) (hQ : ∀ p ≤ n, 0 ≤ Q p)
    (hb : ∀ p ≤ n, |ε p| ≤ l) (hlip : ∀ p ≤ n, ∀ q ≤ n, |ε p - ε q| ≤ 4*l*|(p:ℝ) - q|/n)
    (hi : ∀ p q, p ≤ q → q ≤ n → |(Q q - Q p) - ((q:ℝ) - p)*(1 + ε p)| ≤ 2*l*((q:ℝ) - p)^2/n) :
    Slope (Tilt.ofReal n Q h0 hn hs) ε l ∧
      Slope (Tilt.ofReal n Q h0 hn hs).partner (fun p => -ε (n-p)) l := by
  set T := Tilt.ofReal n Q h0 hn hs with hT
  have key (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n) :
      |((T.g q : ℝ) - T.g p) - ((q:ℝ) - p)*(1 + ε p)| ≤ 1 + 2*l*((q:ℝ) - p)^2/n := by
    have h1 := abs_le.1 (Tilt.ofReal_inc (h0:=h0) (hn:=hn) (hs:=hs) hQ (hpq.trans hq) hq)
    have h2 := abs_le.1 (hi p q hpq hq)
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have nn (x : ℝ) : 0 ≤ l*x^2/n := by positivity
  refine ⟨⟨hb, hlip, fun p q hpq hq => (key p q hpq hq).trans ?_⟩,
    ⟨fun p _ => by rw [abs_neg]; exact hb _ (Nat.sub_le _ _), fun p hp q hq => ?_,
      fun p q hpq hq => ?_⟩⟩
  · have := nn ((q:ℝ)-p)
    have e1 : 2*l*((q:ℝ) - p)^2/n = 2*(l*((q:ℝ)-p)^2/n) := by ring
    have e2 : 8*l*((q:ℝ) - p)^2/n = 8*(l*((q:ℝ)-p)^2/n) := by ring
    rw [e1, e2]; linarith only [this]
  · have h1 := hlip (n-p) (Nat.sub_le _ _) (n-q) (Nat.sub_le _ _)
    rw [Nat.cast_sub hp, Nat.cast_sub hq, sub_sub_sub_cancel_left, abs_sub_comm (q:ℝ)] at h1
    rwa [neg_sub_neg, abs_sub_comm]
  · have hp := hpq.trans hq
    have h1 := abs_le.1 (key (n-q) (n-p) (by omega) (Nat.sub_le _ _))
    have h2 := abs_le.1 (hlip (n-q) (Nat.sub_le _ _) (n-p) (Nat.sub_le _ _))
    have f1 := T.fast (Nat.sub_le n p)
    have f2 := T.fast (Nat.sub_le n q)
    rw [T.top] at f1 f2
    have g1 : (T.partner.g p : ℝ) = 2*p + T.g (n-p) - n := by
      have : T.partner.g p = 2*p + T.g (n-p) - n := if_pos hp
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    have g2 : (T.partner.g q : ℝ) = 2*q + T.g (n-q) - n := by
      have : T.partner.g q = 2*q + T.g (n-q) - n := if_pos hq
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_sub hp, Nat.cast_sub hq] at h1 h2
    have hx : (0:ℝ) ≤ (q:ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
    rw [show ((n:ℝ) - q) - (n - p) = -((q:ℝ) - p) by ring, abs_neg, abs_of_nonneg hx] at h2
    rw [show ((n:ℝ) - p) - (n - q) = (q:ℝ) - p by ring] at h1
    rw [g1, g2]
    show |_ - _*(1 + -ε (n-p))| ≤ _
    generalize ε (n-p) = u at *
    generalize ε (n-q) = v at *
    have e0 : 4*l*((q:ℝ)-p)/n*((q:ℝ)-p) = 4*(l*((q:ℝ)-p)^2/n) := by ring
    have e1 : 2*l*((q:ℝ) - p)^2/n = 2*(l*((q:ℝ)-p)^2/n) := by ring
    have e2 : 8*l*((q:ℝ) - p)^2/n = 8*(l*((q:ℝ)-p)^2/n) := by ring
    have h3 := mul_le_mul_of_nonneg_right h2.1 hx
    have h4 := mul_le_mul_of_nonneg_right h2.2 hx
    rw [neg_mul, e0] at h3
    rw [e0] at h4
    rw [e1] at h1
    rw [e2, abs_le]
    have := nn ((q:ℝ)-p)
    constructor <;> nlinarith only [h1.1, h1.2, h3, h4, this]

theorem exists_lin (hn : 0 < n) {c : ℝ} (hc : |c| ≤ l) (hl : l ≤ 1/100) :
    ∃ T : Tilt n, Slope T (lin n c) l ∧ Slope T.partner (lin n c) l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 ≤ l := (abs_nonneg _).trans hc
  have hc' := abs_le.1 hc
  let Q : ℕ → ℝ := fun p => p + c*((p:ℝ)^2/n - p)
  have hs : ∀ p < n, 0 ≤ Q (p+1) - Q p ∧ Q (p+1) - Q p ≤ 2 := fun p hp => by
    have h1 : Q (p+1) - Q p = 1 + c*((2*p+1)/n - 1) := by
      simp only [Q]; push_cast; field_simp; ring
    have h2 : |((2*p+1)/n - 1 : ℝ)| ≤ 1 := by
      have h3 : (p:ℝ) + 1 ≤ n := by exact_mod_cast hp
      have h4 : (0:ℝ) ≤ (2*p+1)/n := by positivity
      have h5 : ((2*p+1)/n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn']; linarith only [h3]
      rw [abs_le]; constructor <;> linarith only [h4, h5]
    have h3 := abs_le.1 ((abs_mul_le (c:=c) h2).trans (by rwa [mul_one] : |c| * 1 ≤ l))
    rw [h1]
    constructor <;> linarith only [h3.1, h3.2, hl]
  have h := slopes (n:=n) (l:=l) (ε:=lin n c) (Q:=Q) (h0:=by simp [Q])
    (hn:=by simp only [Q]; field_simp; ring) (hs:=hs) hl0 (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp q hq => ?_) (fun p q hpq hq => ?_)
  · refine ⟨_, h.1, ?_⟩
    have h2 := h.2
    have e (p : ℕ) (hp : p ≤ n) : lin n c p = -lin n c (n-p) := by
      unfold lin; rw [Nat.cast_sub hp]; field_simp; ring
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun p q hpq hq => ?_⟩
    · rw [e p hp]; exact h2.bound p hp
    · rw [e p hp, e q hq]; exact h2.lip p hp q hq
    · rw [e p (hpq.trans hq)]; exact h2.inc p q hpq hq
  · have h1 : (p:ℝ) ≤ n := by exact_mod_cast hp
    have h2 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have h3 : (p:ℝ)^2/n ≤ p := by rw [div_le_iff₀ hn']; nlinarith only [h1, h2]
    have h4 : 0 ≤ (p:ℝ)^2/n := by positivity
    show 0 ≤ (p:ℝ) + c*((p:ℝ)^2/n - p)
    nlinarith only [h3, h4, hc'.1, hc'.2, hl, h2]
  · have h1 : (p:ℝ) ≤ n := by exact_mod_cast hp
    have h2 : |(2*p/n - 1 : ℝ)| ≤ 1 := by
      have h4 : (0:ℝ) ≤ 2*p/n := by positivity
      have h5 : (2*p/n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn']; linarith only [h1]
      rw [abs_le]; constructor <;> linarith only [h4, h5]
    exact (abs_mul_le h2).trans (by rwa [mul_one])
  · have h1 : lin n c p - lin n c q = c*(2*((p:ℝ)-q)/n) := by unfold lin; ring
    have h2 : |2*((p:ℝ)-q)/n| = 2 * |(p:ℝ)-q|/n := by
      rw [abs_div, abs_mul, abs_of_pos hn', abs_two]
    rw [h1, abs_mul, h2]
    have h3 : 0 ≤ |(p:ℝ)-q|/n := by positivity
    calc |c| * (2 * |(p:ℝ)-q|/n) = 2*(|c| * (|(p:ℝ)-q|/n)) := by ring
      _ ≤ 4*(l*(|(p:ℝ)-q|/n)) := by nlinarith only [mul_le_mul_of_nonneg_right hc h3, mul_nonneg hl0 h3]
      _ = _ := by ring
  · have h1 : (Q q - Q p) - ((q:ℝ) - p)*(1 + lin n c p) = c*(((q:ℝ)-p)^2/n) := by
      simp only [Q, lin]; field_simp; ring
    have h3 : 0 ≤ ((q:ℝ)-p)^2/n := by positivity
    rw [h1, abs_mul, abs_of_nonneg h3]
    calc |c| * (((q:ℝ)-p)^2/n) ≤ 2*(l*(((q:ℝ)-p)^2/n)) := by
          nlinarith only [mul_le_mul_of_nonneg_right hc h3, mul_nonneg hl0 h3]
      _ = _ := by ring

/-- The primitive of `1 - 4 min(p,n-p)/n`. -/
def hump (n : ℕ) (p : ℕ) : ℝ :=
  if (2*p:ℝ) ≤ n then p - 2*(p:ℝ)^2/n else -((n:ℝ)-p) + 2*((n:ℝ)-p)^2/n

theorem hump_inc (hn : 0 < n) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) :
    |(hump n q - hump n p) - ((q:ℝ) - p)*(1 - 4*min (p:ℝ) (n-p)/n)| ≤ 2*((q:ℝ)-p)^2/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have h2 : (q:ℝ) ≤ n := by exact_mod_cast hq
  unfold hump
  by_cases a : (2*p:ℝ) ≤ n
  · rw [if_pos a, min_eq_left (by linarith only [a])]
    by_cases b : (2*q:ℝ) ≤ n
    · rw [if_pos b]
      have : ((q:ℝ) - 2*(q:ℝ)^2/n - (p - 2*(p:ℝ)^2/n)) - ((q:ℝ) - p)*(1 - 4*p/n) =
          -(2*((q:ℝ)-p)^2/n) := by field_simp; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    · rw [if_neg b]
      push_neg at b
      have e : (-((n:ℝ)-q) + 2*((n:ℝ)-q)^2/n - (p - 2*(p:ℝ)^2/n)) - ((q:ℝ) - p)*(1 - 4*p/n) =
          (2*((q:ℝ)-n/2)^2 - 2*((n:ℝ)/2-p)^2 - 4*((n:ℝ)/2-p)*((q:ℝ)-n/2))/n := by
        field_simp; ring
      have ha : 0 ≤ (n:ℝ)/2-p := by linarith only [a]
      have hb : 0 ≤ (q:ℝ)-n/2 := by linarith only [b]
      have hab := mul_nonneg ha hb
      rw [e, abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn', abs_le]
      constructor <;> nlinarith only [hab, sq_nonneg ((n:ℝ)/2-p), sq_nonneg ((q:ℝ)-n/2)]
  · have b : ¬ (2*q:ℝ) ≤ n := by linarith only [a, h1]
    rw [if_neg a, if_neg b, min_eq_right (by linarith only [a])]
    have : (-((n:ℝ)-q) + 2*((n:ℝ)-q)^2/n - (-((n:ℝ)-p) + 2*((n:ℝ)-p)^2/n)) -
        ((q:ℝ) - p)*(1 - 4*(n-p)/n) = 2*((q:ℝ)-p)^2/n := by field_simp; ring
    rw [this, abs_of_nonneg (by positivity)]

theorem tent_bound (hn : 0 < n) {p : ℕ} (hp : p ≤ n) : |1 - 4*min (p:ℝ) (n-p)/n| ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (p:ℝ) ≤ n := by exact_mod_cast hp
  have h2 : 0 ≤ min (p:ℝ) (n-p) := le_min (Nat.cast_nonneg _) (sub_nonneg.2 h1)
  have h3 : 2*min (p:ℝ) (n-p) ≤ n := by
    linarith only [min_le_left (p:ℝ) (n-p), min_le_right (p:ℝ) (n-p)]
  have h4 : 0 ≤ 4*min (p:ℝ) (n-p)/n := by positivity
  have h5 : 4*min (p:ℝ) (n-p)/n ≤ 2 := by rw [div_le_iff₀ hn']; linarith only [h3]
  rw [abs_le]; constructor <;> linarith only [h4, h5]

theorem exists_tent (hn : 0 < n) {c : ℝ} (hc : |c| ≤ l) (hl : l ≤ 1/100) :
    ∃ T : Tilt n, Slope T (tent n c) l ∧ Slope T.partner (tent n (-c)) l := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 ≤ l := (abs_nonneg _).trans hc
  have hc' := abs_le.1 hc
  let Q : ℕ → ℝ := fun p => p + c*hump n p
  have hh0 : hump n 0 = 0 := by simp [hump, hn'.le]
  have hhn : hump n n = 0 := by
    unfold hump
    rw [if_neg (by linarith only [hn'])]; simp
  -- growth of the primitive
  have hg (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n) : |hump n q - hump n p| ≤ 3*((q:ℝ)-p) := by
    have h1 := abs_le.1 (hump_inc hn hpq hq)
    have h2 := abs_le.1 (tent_bound hn (hpq.trans hq))
    have h3 : (0:ℝ) ≤ (q:ℝ)-p := sub_nonneg.2 (by exact_mod_cast hpq)
    have h4 : (q:ℝ)-p ≤ n := by
      have : (q:ℝ) ≤ n := by exact_mod_cast hq
      linarith only [this, (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    have h5 : 2*((q:ℝ)-p)^2/n ≤ 2*((q:ℝ)-p) := by
      rw [div_le_iff₀ hn']; nlinarith only [h3, h4]
    have h6 := mul_le_mul_of_nonneg_left h2.1 h3
    have h7 := mul_le_mul_of_nonneg_left h2.2 h3
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h5, h6, h7]
  have hs : ∀ p < n, 0 ≤ Q (p+1) - Q p ∧ Q (p+1) - Q p ≤ 2 := fun p hp => by
    have h1 : Q (p+1) - Q p = 1 + c*(hump n (p+1) - hump n p) := by
      simp only [Q]; push_cast; ring
    have h2 := hg p (p+1) (Nat.le_succ p) hp
    push_cast at h2
    rw [add_sub_cancel_left, mul_one] at h2
    have h3 := abs_le.1 (abs_mul_le (c:=c) h2)
    rw [h1]
    constructor <;> nlinarith only [h3.1, h3.2, hl, hc]
  have h := slopes (n:=n) (l:=l) (ε:=tent n c) (Q:=Q) (h0:=by simp [Q, hh0])
    (hn:=by simp only [Q, hhn]; ring) (hs:=hs) hl0 (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp q hq => ?_) (fun p q hpq hq => ?_)
  · refine ⟨_, h.1, ?_⟩
    have h2 := h.2
    have e (p : ℕ) (hp : p ≤ n) : tent n (-c) p = -tent n c (n-p) := by
      unfold tent; rw [Nat.cast_sub hp, sub_sub_cancel, min_comm]; ring
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun p q hpq hq => ?_⟩
    · rw [e p hp]; exact h2.bound p hp
    · rw [e p hp, e q hq]; exact h2.lip p hp q hq
    · rw [e p (hpq.trans hq)]; exact h2.inc p q hpq hq
  · have h1 := hg 0 p (Nat.zero_le _) hp
    rw [hh0, sub_zero, Nat.cast_zero, sub_zero] at h1
    have h2 := abs_le.1 (abs_mul_le (c:=c) h1)
    have h3 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    show 0 ≤ (p:ℝ) + c*hump n p
    nlinarith only [h2.1, hl, hc, h3]
  · exact (abs_mul_le (tent_bound hn hp)).trans (by rwa [mul_one])
  · have h1 : tent n c p - tent n c q = c*(4*(min (q:ℝ) (n-q) - min (p:ℝ) (n-p))/n) := by
      unfold tent; ring
    have h2 : |min (q:ℝ) (n-q) - min (p:ℝ) (n-p)| ≤ |(p:ℝ)-q| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq (abs_sub_comm _ _)) ?_)
      rw [sub_sub_sub_cancel_left]
    have h3 : |4*(min (q:ℝ) (n-q) - min (p:ℝ) (n-p))/n| ≤ 4 * |(p:ℝ)-q|/n := by
      rw [abs_div, abs_mul, abs_of_pos hn', abs_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr
    rw [h1]
    refine (abs_mul_le h3).trans ?_
    have h4 : 0 ≤ |(p:ℝ)-q|/n := by positivity
    calc |c| * (4 * |(p:ℝ)-q|/n) = 4*(|c| * (|(p:ℝ)-q|/n)) := by ring
      _ ≤ 4*(l*(|(p:ℝ)-q|/n)) := by nlinarith only [mul_le_mul_of_nonneg_right hc h4]
      _ = _ := by ring
  · have h1 : (Q q - Q p) - ((q:ℝ) - p)*(1 + tent n c p) =
        c*((hump n q - hump n p) - ((q:ℝ) - p)*(1 - 4*min (p:ℝ) (n-p)/n)) := by
      simp only [Q, tent]; ring
    rw [h1]
    refine (abs_mul_le (hump_inc hn hpq hq)).trans ?_
    have h3 : 0 ≤ 2*((q:ℝ)-p)^2/n := by positivity
    calc |c| * (2*((q:ℝ)-p)^2/n) ≤ l*(2*((q:ℝ)-p)^2/n) := mul_le_mul_of_nonneg_right hc h3
      _ = _ := by ring

/-- No tilt. -/
def Tilt.flat (n : ℕ) : Tilt n := ⟨id, rfl, rfl, fun p => ⟨Nat.le_succ p, by simp⟩⟩

theorem Tilt.flat_pos {U : ℕ} (hU : U < n) : (Tilt.flat n).pos U = U :=
  le_antisymm ((Tilt.flat n).g_pos U) (((Tilt.flat n).le_pos hU.le).2 le_rfl)

theorem flat_slope (hl : 0 ≤ l) : Slope (Tilt.flat n) (fun _ => 0) l :=
  ⟨fun _ _ => by rw [abs_zero]; exact hl, fun _ _ _ _ => by rw [sub_zero, abs_zero]; positivity,
    fun p q _ _ => by
      show |((q:ℝ) - p) - _| ≤ _
      rw [add_zero, mul_one, sub_self, abs_zero]; positivity⟩

end LargeTrees.Place

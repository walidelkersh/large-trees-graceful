import LargeTrees.Place.Medium.Rates
import LargeTrees.Place.Medium.Stage
import LargeTrees.Place.RoundWithColours
import LargeTrees.Rows.RoundDraw

/-!
# The colouring for medium piles

`mcol`: labels are drawn with probability `q`, a length `d` with probability `1 - Pl d`, so long lengths are never drawn. `mcol_marks`: hypotheses of `med_rows`.
`mcol_lists`: lists for the greedy end step. `mcol_never`: what is never drawn. `mcol_sum`: weighted counts of drawn labels.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function Real RandomTree.Colour LargeTrees.Rows LargeTrees.Round
open scoped Classical

variable {m J : ℕ} {q τ : ℝ}

/-- Probability of a length. -/
def mpd (m J : ℕ) (q τ : ℝ) (d : ℕ) : ℝ := if d + J ≤ m then q * (1 + τ * (1 - 2*d/m)) else 0

theorem mpd_eq (d : ℕ) : mpd m J q τ d = 1 - Med.Pl m J q τ d := by
  unfold mpd Med.Pl; split <;> ring

theorem mpd_bd (hq : 0 < q) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) {d : ℕ} (hd : d ≤ m) : q/2 ≤ q * (1 + τ * (1 - 2*d/m)) ∧ q * (1 + τ * (1 - 2*d/m)) ≤ 5/4*q := by
  have h1 := abs_le.1 (Med.frac_le hm hd)
  have h2 := mul_le_mul_of_nonneg_left h1.2 hτ
  have h3 := mul_le_mul_of_nonneg_left h1.1 hτ
  constructor
  · have h4 := mul_le_mul_of_nonneg_left (by linarith only [h3, hτ1] : 1/2 ≤ 1 + τ * (1 - 2*d/m)) hq.le
    linarith only [h4]
  · have h4 := mul_le_mul_of_nonneg_left (by linarith only [h2, hτ1] : 1 + τ * (1 - 2*d/m) ≤ 5/4) hq.le
    linarith only [h4]

theorem mpd_nn (hq : 0 < q) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) (d : ℕ) : 0 ≤ mpd m J q τ d := by
  unfold mpd; split
  · exact (by positivity : 0 ≤ q/2).trans (mpd_bd hq hτ hτ1 hm (by omega)).1
  · exact le_rfl
theorem mpd_le (hq : 0 < q) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) (d : ℕ) : mpd m J q τ d ≤ 5/4*q := by
  unfold mpd; split
  · exact (mpd_bd hq hτ hτ1 hm (by omega)).2
  · positivity

/-- The colouring. -/
def mcol (m J : ℕ) (q τ : ℝ) (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) : Colours m 0 where
  B := 1
  a := fun _ => 0
  q := q
  θ := q
  pd := mpd m J q τ
  β := fun _ _ => 1
  t := fun _ _ => q
  dep := false
  B0 := one_pos
  q0 := hq
  q1 := hq1.trans (by norm_num)
  th0 := hq
  thq := le_rfl
  pd0 := mpd_nn hq hτ hτ1 hm
  pd1 := fun d => (mpd_le hq hτ hτ1 hm d).trans (by linarith only [hq1])
  bnn := fun j => j.elim0
  bsum := fun _ => by simp
  t0 := fun j => j.elim0
  t1 := fun j => j.elim0

section
variable (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m)

theorem mcol_marks (hJ : 2*J ≤ m) : Marks m J q τ 0 (mpd m J q τ) (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) where
  half := hJ
  near d _ h2 := by rw [mpd, if_pos h2, sub_self, abs_zero, zero_mul, mul_zero]
  lab i hi x h1 h2 := (mcol m J q τ hq hq1 hτ hτ1 hm).pr_eq.1 i hi x h1 h2
  len d h1 h2 := (mcol m J q τ hq hq1 hτ hτ1 hm).pr_eq.2 d h1 (by omega)

theorem mcol_lab (y : Fin (m+1)) (hy : 1 ≤ y.val) : pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) (1, y) = q := by
  have h1 := (mcol m J q τ hq hq1 hτ hτ1 hm).pr_eq.1 1 (by decide) y.val hy (Nat.lt_succ_iff.1 y.2)
  rwa [ob_fin] at h1

theorem mcol_len (d : Fin (m+1)) (hd : 1 ≤ d.val) : pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) (2, d) = 1 - Med.Pl m J q τ d.val := by
  have h1 := (mcol m J q τ hq hq1 hτ hτ1 hm).pr_eq.2 d.val hd (Nat.lt_succ_iff.1 d.2)
  rw [ob_fin] at h1
  rw [← mpd_eq]; exact h1

theorem mcol_zero (C : Colours m 0) (i : Fin 3) : pr C.P (Colours.sel 0) (i, 0) = 0 := by
  have hz : ((0 : Fin (m+1)).val) = 0 := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hq0 : C.qq (0 : Fin (m+1)) = 0 := if_pos hz
  have hp0 : C.pp (0 : Fin (m+1)) = 0 := if_pos hz
  rcases hi with rfl | rfl | rfl
  · show mean (C.P 0) (fun z => if Colours.sel 0 z 0 then (1:ℝ) else 0) = 0
    have e (z : Col 0) : (if Colours.sel 0 z 0 then (1:ℝ) else 0) = if z.1.1 = 0 then (1:ℝ) else 0 := if_congr (by simp [Colours.sel]) rfl rfl
    simp only [e]
    rw [C.mean_hue _ fun z : Hue => if z.1 = 0 then (1:ℝ) else 0, Colours.hue_mean, hq0, hp0]
    simp
  · show mean (C.P 0) (fun z => if Colours.sel 0 z 1 then (1:ℝ) else 0) = 0
    have e (z : Col 0) : (if Colours.sel 0 z 1 then (1:ℝ) else 0) = if z.1.1 = 1 then (1:ℝ) else 0 := if_congr (by simp [Colours.sel]) rfl rfl
    simp only [e]
    rw [C.mean_hue _ fun z : Hue => if z.1 = 1 then (1:ℝ) else 0, Colours.hue_mean, hq0, hp0]
    simp
  · show mean (C.P 0) (fun z => if Colours.sel 0 z 2 then (1:ℝ) else 0) = 0
    have e (z : Col 0) : (if Colours.sel 0 z 2 then (1:ℝ) else 0) = if z.1.2 = true ∧ z.1.1 ≠ 0 then (1:ℝ) else 0 := if_congr (by simp [Colours.sel]) rfl rfl
    simp only [e]
    rw [C.mean_hue _ fun z : Hue => if z.2 = true ∧ z.1 ≠ 0 then (1:ℝ) else 0, Colours.hue_mean, hq0, hp0]
    simp

/-- What is never drawn. -/
def Never (m J : ℕ) (v : Nm m) : Prop := v.2.val = 0 ∨ (v.1 = 2 ∧ m < v.2.val + J)

theorem mcol_never : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ ∀ v ∈ drawn (Colours.sel 0) y, ¬ Never m J v) = 0 := by
  refine le_antisymm ((prob_union _ _ (univ.filter fun v : Nm m => Never m J v) (fun v y => v ∈ drawn (Colours.sel 0) y) fun y hy => ?_).trans (le_of_eq (sum_eq_zero fun v hv => ?_))) (prob_nn _ _)
  · push_neg at hy
    obtain ⟨v, h1, h2⟩ := hy
    exact ⟨v, mem_filter.2 ⟨mem_univ _, h2⟩, h1⟩
  · have h1 : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => v ∈ drawn (Colours.sel 0) y) = pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) v := by
      rw [← mean_one, prob_eq]
      congr 1; funext y
      exact if_congr (by simp [drawn]) rfl rfl
    rw [h1]
    obtain ⟨i, x⟩ := v
    by_cases hx : x.val = 0
    · rw [show x = 0 from Fin.ext hx]; exact mcol_zero _ i
    · rcases (mem_filter.1 hv).2 with h2 | ⟨h2, h3⟩
      · exact absurd h2 hx
      · dsimp only at h2 h3
        subst h2
        rw [mcol_len hq hq1 hτ hτ1 hm x (by omega), Med.Pl_near h3, sub_self]

/-- **Weighted counts of drawn labels.** -/
theorem mcol_sum {k W b : ℝ} {ω : Fin (m+1) → ℝ} (hk : 0 < k) (hW : 0 < W) (hω : ∀ x, 0 ≤ ω x ∧ ω x ≤ k) (hωW : ∑ x, ω x ≤ W) (hb : 0 ≤ b) :
    prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => b ≤ |∑ x, ω x * ind ((1, x) ∈ drawn (Colours.sel 0) y) - ∑ x, ω x * pr (mcol m J q τ hq hq1 hτ hτ1 hm).P (Colours.sel 0) (1, x)|) ≤
      2 * exp (-(b^2 / (2*(k*W)))) := by
  set C := mcol m J q τ hq hq1 hτ hτ1 hm
  have h1 : mean (product C.P) (fun y => ∑ x, ω x * ind ((1, x) ∈ drawn (Colours.sel 0) y)) = ∑ x, ω x * pr C.P (Colours.sel 0) (1, x) := by
    rw [mean_fsum]
    refine sum_congr rfl fun x _ => ?_
    rw [RandomTree.Colour.mul, ← mean_one]
    congr 2; funext y
    rw [ind_eq]
    exact if_congr (by simp [drawn]) rfl rfl
  rw [← h1]
  refine tail C.P (F:=fun y => ∑ x, ω x * ind ((1, x) ∈ drawn (Colours.sel 0) y)) (c:=ω) (fun i y a b' => ?_) (by positivity) ?_ hb
  · rw [← sum_sub_distrib, sum_eq_single i (fun x _ hx => ?_) fun h => absurd (mem_univ i) h]
    · rw [← mul_sub, abs_mul, abs_of_nonneg (hω i).1]
      refine mul_le_of_le_one_right (hω i).1 (abs_le.2 ⟨?_, ?_⟩)
      · linarith only [ind_nonneg ((1, i) ∈ drawn (Colours.sel 0) (update y i a)), ind_le_one ((1, i) ∈ drawn (Colours.sel 0) (update y i b'))]
      · linarith only [ind_nonneg ((1, i) ∈ drawn (Colours.sel 0) (update y i b')), ind_le_one ((1, i) ∈ drawn (Colours.sel 0) (update y i a))]
    · have h2 (a : Col 0) : (((1 : Fin 3), x) ∈ drawn (Colours.sel 0) (update y i a)) = (((1 : Fin 3), x) ∈ drawn (Colours.sel 0) y) := by
        simp only [drawn, mem_filter, mem_univ, true_and, update_of_ne hx]
      rw [h2, h2, sub_self]
  · calc ∑ x, (ω x)^2 ≤ ∑ x, k * ω x := sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hω x).2 (hω x).1
      _ ≤ k * W := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hωW hk.le

end

/-- **Lists for the greedy step.** -/
theorem mcol_lists {ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hε : 0 < ε) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ (hm : 1 ≤ m) (J : ℕ), 4*J ≤ m →
    prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Lsts m (cs q) (drawn (Colours.sel 0) y)) ≤ ε := by
  obtain ⟨m₀, h1, h⟩ := supply_likely hq hε
  refine ⟨m₀, h1, fun m hm hm1 J hJ => (prob_le _ fun y hy hs => hy hs.1).trans (h m hm 0 (mcol m J q τ hq hq1 hτ hτ1 hm1) J rfl hJ fun d _ hd => ?_)⟩
  show q/2 ≤ mpd m J q τ d
  rw [mpd, if_pos hd]
  exact (mpd_bd hq hτ hτ1 hm1 (by omega)).1

end LargeTrees.Place

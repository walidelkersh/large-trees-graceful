import Mathlib
import LargeTrees.LongChains.Rows.EarlyScales

/-!
# Classes 3/4: counts and lists that hold on all scales or for all parameters

Events `ok x` that depend on at most `R` independent trials each, every trial being used by at most `R` of them: the number of true events is close to its mean with an exponentially small
error probability. So it holds on all scales `2^j U` together, and for polynomially many families together.
-/

namespace LargeTrees.LongChains
open Finset Real RandomTree.Colour RandomTree.Rounding
open scoped Classical

/-- **One count.** -/
theorem avail_tail {I A X : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (S : Finset X) (ok : X → (I → A) → Prop) (β : X → Finset I) (R : ℕ)
    (hD : ∀ x, Depends (β x) fun y => ch (ok x y)) (hR : ∀ x, (β x).card ≤ R) (hR' : ∀ i, (S.filter fun x => i ∈ β x).card ≤ R) {N t : ℝ} (hN : 0 < N) (hS : (S.card : ℝ) ≤ N) (ht : 0 ≤ t) :
    prob (product P) (fun y => t * N ≤ |((S.filter fun x => ok x y).card : ℝ) - ∑ x ∈ S, mean (product P) fun y => ch (ok x y)|) ≤ 2 * exp (-(t^2 / (2 * ((R:ℝ)^2 + 1)) * N)) := by
  obtain ⟨F, hF⟩ : ∃ F : (I → A) → ℝ, F = fun y => ∑ x ∈ S, ch (ok x y) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : I → ℝ, d = fun i => ((S.filter fun x => i ∈ β x).card : ℝ) := ⟨_, rfl⟩
  have hF1 (y) : F y = ((S.filter fun x => ok x y).card : ℝ) := by
    rw [hF]
    dsimp only
    unfold ch
    rw [sum_boole]
  have hm : mean (product P) F = ∑ x ∈ S, mean (product P) fun y => ch (ok x y) := by
    rw [hF, mean_sum]
  have hch : Changes F d := fun i y u v => by
    rw [hF, hd]
    dsimp only
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hi : i ∈ β x
    · rw [if_pos hi, Nat.cast_one, abs_le]
      constructor <;> linarith [ch_nn (ok x (Function.update y i u)), ch_le (ok x (Function.update y i u)),
        ch_nn (ok x (Function.update y i v)), ch_le (ok x (Function.update y i v))]
    · rw [if_neg hi, Nat.cast_zero]
      have := hD x (Function.update y i u) (Function.update y i v) fun j hj => by
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      dsimp only at this
      rw [this, sub_self, abs_zero]
  have hsq : ∑ i, (d i)^2 ≤ ((R:ℝ)^2 + 1) * N := by
    have e1 : ∑ i, d i = ∑ x ∈ S, ((β x).card : ℝ) := by
      rw [hd]
      dsimp only
      simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← sum_filter]
      congr 2
      ext i
      simp
    have e2 : ∑ i, d i ≤ N * R := by
      rw [e1]
      refine (sum_le_sum fun x _ => Nat.cast_le.2 (hR x)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg R)
    have e3 (i) : (d i)^2 ≤ R * d i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by rw [hd]; exact Nat.cast_le.2 (hR' i))
        (by rw [hd]; exact Nat.cast_nonneg _)
    refine (sum_le_sum fun i _ => e3 i).trans ?_
    rw [← mul_sum]
    have e4 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg R : (0:ℝ) ≤ R)
    linarith only [e4, hN]
  have htl := Round.tail P hch (G := ((R:ℝ)^2 + 1) * N) (b := t * N) (by positivity) hsq (mul_nonneg ht hN.le)
  refine (prob_mono _ fun y hy => ?_).trans (htl.trans (le_of_eq ?_))
  · rw [hF1, hm]
    convert hy
  · congr 2
    have hR1 : (R:ℝ)^2 + 1 ≠ 0 := by positivity
    field_simp [hN.ne', hR1]
    ring

/-- **Lists for all parameters.** Polynomially many families `S j` of at least `a H` choices, each choice allowed with probability at least `p₂`: all keep half the expected number. -/
theorem lists_many {a p₂ : ℝ} (ha : 0 < a) (hp : 0 < p₂) (R s : ℕ) {η : ℝ} (hη : 0 < η) : ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J] (P : I → Law A)
    (S : J → Finset ℕ) (ok : J → ℕ → (I → A) → Prop) (β : J → ℕ → Finset I),
    Fintype.card J ≤ R * H^s → (∀ j, a * H ≤ (S j).card ∧ (S j).card ≤ H) → (∀ j x, Depends (β j x) fun y => ch (ok j x y)) → (∀ j x, (β j x).card ≤ R) →
    (∀ j i, ((S j).filter fun x => i ∈ β j x).card ≤ R) → (∀ j, ∀ x ∈ S j, p₂ ≤ mean (product P) fun y => ch (ok j x y)) →
    prob (product P) (fun y => ∃ j, (((S j).filter fun x => ok j x y).card : ℝ) < p₂ * a / 2 * H) ≤ η := by
  obtain ⟨c, hc⟩ : ∃ c, c = (p₂ * a / 2)^2 / (2 * ((R:ℝ)^2 + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcs : 0 < c^s := pow_pos hc0 s
  have hR1 : (0:ℝ) < (R:ℝ) + 1 := by positivity
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero s).comp
    (Filter.Tendsto.const_mul_atTop hc0 tendsto_natCast_atTop_atTop)
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (show (0:ℝ) < η * c^s / (2 * ((R:ℝ) + 1)) by positivity))
  refine ⟨max H₁ 1, fun H hH I A J _ _ _ _ P S ok β hJ hS hD hR hR' hm => ?_⟩
  have H1 : 1 ≤ H := (le_max_right _ _).trans hH
  have hH0 : (0:ℝ) < (H:ℝ) := Nat.cast_pos.2 H1
  have hbound : (c * (H:ℝ))^s * exp (-(c * (H:ℝ))) ≤ η * c^s / (2 * ((R:ℝ) + 1)) :=
    hH₁ H ((le_max_left _ _).trans hH)
  have herr : (R:ℝ) * (H:ℝ)^s * (2 * exp (-(c * (H:ℝ)))) ≤ η := by
    have h1 : (R:ℝ) * (H:ℝ)^s * (2 * exp (-(c * (H:ℝ)))) ≤
        ((R:ℝ) + 1) * (H:ℝ)^s * (2 * exp (-(c * (H:ℝ)))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    have h2 : ((R:ℝ) + 1) * (H:ℝ)^s * (2 * exp (-(c * (H:ℝ)))) =
        (2 * ((R:ℝ) + 1) / c^s) * ((c * (H:ℝ))^s * exp (-(c * (H:ℝ)))) := by
      rw [mul_pow]
      field_simp [hcs.ne']
      ring
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_)
    field_simp [hcs.ne', hR1.ne']
    ring
  have key (j : J) : prob (product P) (fun y => (((S j).filter fun x => ok j x y).card : ℝ) < p₂ * a / 2 * H) ≤
      2 * exp (-(c * (H:ℝ))) := by
    have hmean : p₂ * (a * (H:ℝ)) ≤ ∑ x ∈ S j, mean (product P) fun y => ch (ok j x y) := by
      refine le_trans ?_ (sum_le_sum fun x hx => hm j x hx)
      rw [sum_const, nsmul_eq_mul, mul_comm ((S j).card : ℝ) p₂]
      exact mul_le_mul_of_nonneg_left (hS j).1 hp.le
    have htail := avail_tail P (S j) (ok j) (β j) R (hD j) (hR j) (hR' j) hH0 (Nat.cast_le.2 (hS j).2)
      (by positivity : 0 ≤ p₂ * a / 2)
    refine (prob_mono _ fun y hy => ?_).trans (htail.trans (le_of_eq ?_))
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have hhalf : p₂ * (a * (H:ℝ)) = 2 * (p₂ * a / 2 * (H:ℝ)) := by ring
      linarith only [hy, hmean, hhalf]
    · rw [hc]
  refine (union_bound (product P) _ (fun j y => (((S j).filter fun x => ok j x y).card : ℝ) < p₂ * a / 2 * H) fun _ h => h).trans ?_
  refine (sum_le_sum fun j _ => key j).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hJR : (Fintype.card J : ℝ) ≤ (R:ℝ) * (H:ℝ)^s :=
    (Nat.cast_le.2 hJ).trans_eq (by rw [Nat.cast_mul, Nat.cast_pow])
  exact (mul_le_mul_of_nonneg_right hJR (by positivity)).trans herr

end LargeTrees.LongChains

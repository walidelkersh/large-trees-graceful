import Mathlib.Algebra.BigOperators.Field
import LargeTrees.Completion.Volume

/-!
# Classes 3/4: sizes of the pools
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion Filter Topology
open scoped Classical

private theorem marg_sum_eq {n : ℕ} (hn : 20 ≤ n) (f : Inside n → Fin n) :
    ∑ j : Fin n, marginal f j = 1 := by
  unfold marginal
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun x _ => mem_univ (f x)]
  exact div_self (omega_pos hn).ne'

/-- Expected number of pool labels, from below. -/
theorem pProb_sum_ge {n : ℕ} (hn : 20 ≤ n) {q : ℝ} : 6*(q*n) ≤ ∑ x : Fin n, pProb q x := by
  unfold pProb
  rw [← mul_sum, sum_comm]
  have h : ∑ i : Fin 6, ∑ x : Fin n, marginal (fun w => w i) x = 6 := by
    refine (sum_congr rfl fun i _ => marg_sum_eq hn _).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [h]
  exact le_of_eq (by ring)

private theorem endMarg_sum_eq {n : ℕ} (hn : 20 ≤ n) (i : Fin 6) :
    ∑ j : Fin n, endMarginal i j = 1 := by
  unfold endMarginal
  rw [← sum_div, sum_comm]
  have h : ∑ a ∈ centralSet n, ∑ j : Fin n, marginal (fun w => gap a (w i)) j =
      ((centralSet n).card : ℝ) := by
    refine (sum_congr rfl fun a _ => marg_sum_eq hn _).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [h]
  exact div_self (central_pos hn).ne'

private theorem central_gap_le {n : ℕ} {a b : Fin n} (ha : a ∈ centralSet n) :
    5 * (gap a b).val ≤ 4 * n := by
  have ha' := (mem_filter.mp ha).2
  have hb := b.isLt
  change 5 * ((a.val : ℤ) - b.val).natAbs ≤ 4 * n
  omega

private theorem marginal_gap_central_zero {n : ℕ} {a j : Fin n} (ha : a ∈ centralSet n)
    (hj : 4 * n < 5 * j.val) (i : Fin 6) :
    marginal (fun w : Inside n => gap a (w i)) j = 0 := by
  unfold marginal
  refine (congrArg (fun k : ℕ => (k : ℝ) / (Omega n).card) (card_eq_zero.mpr ?_)).trans ?_
  · exact eq_empty_of_forall_not_mem fun w hw => by
      have heq : gap a (w i) = j := (mem_filter.mp hw).2
      have hgap := central_gap_le (b := w i) ha
      rw [heq] at hgap
      omega
  · rw [Nat.cast_zero, zero_div]

private theorem marginal_gap_mid_zero {n : ℕ} {j : Fin n} (hj : 4 * n < 5 * j.val) (i : Fin 5) :
    marginal (fun w : Inside n => gap (w i.castSucc) (w i.succ)) j = 0 := by
  unfold marginal
  refine (congrArg (fun k : ℕ => (k : ℝ) / (Omega n).card) (card_eq_zero.mpr ?_)).trans ?_
  · exact eq_empty_of_forall_not_mem fun w hw => by
      have hw' := mem_filter.mp hw
      have hgap := (mem_filter.mp hw'.1).2 i
      have heq : gap (w i.castSucc) (w i.succ) = j := hw'.2
      rw [heq] at hgap
      omega
  · rw [Nat.cast_zero, zero_div]

private theorem endMarginal_zero_of_out {n : ℕ} {j : Fin n} (hj : 4 * n < 5 * j.val) (i : Fin 6) :
    endMarginal i j = 0 := by
  unfold endMarginal
  have h : ∑ a ∈ centralSet n, marginal (fun w => gap a (w i)) j = 0 :=
    sum_eq_zero fun a ha => marginal_gap_central_zero ha hj i
  rw [h, zero_div]

private def dWeight {n : ℕ} (j : Fin n) : ℝ :=
  endMarginal 0 j + endMarginal 5 j +
    ∑ i : Fin 5, marginal (fun w => gap (w i.castSucc) (w i.succ)) j

private theorem dWeight_sum {n : ℕ} (hn : 20 ≤ n) : ∑ j : Fin n, dWeight j = 7 := by
  unfold dWeight
  rw [sum_add_distrib, sum_add_distrib, endMarg_sum_eq hn 0, endMarg_sum_eq hn 5, sum_comm]
  have hmid : ∑ i : Fin 5, ∑ j : Fin n, marginal (fun w => gap (w i.castSucc) (w i.succ)) j = 5 := by
    refine (sum_congr rfl fun i _ => marg_sum_eq hn _).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [hmid]
  norm_num

private theorem dWeight_le {n : ℕ} (hn : 20 ≤ n) (j : Fin n) : (n : ℝ) * dWeight j ≤ 896 := by
  unfold dWeight
  rw [mul_add, mul_add, mul_sum]
  have h0 := endMarginal_upper hn 0 j
  have h5 := endMarginal_upper hn 5 j
  have hm : ∑ i : Fin 5, (n : ℝ) * marginal (fun w => gap (w i.castSucc) (w i.succ)) j ≤ 640 := by
    refine (sum_le_card_nsmul _ _ 128 fun i _ => marginal_upper hn (mid_upper i j)).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith only [h0, h5, hm]

private theorem dWeight_out {n : ℕ} (j : Fin n) (hj : 4 * n < 5 * j.val) : dWeight j = 0 := by
  unfold dWeight
  rw [endMarginal_zero_of_out hj 0, endMarginal_zero_of_out hj 5,
    sum_eq_zero fun i _ => marginal_gap_mid_zero hj i]
  norm_num

/-- Expected number of pool lengths, from below: only the lengths `0` are lost. -/
theorem dProb_sum_ge : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 20 ≤ n → ∀ {q : ℝ}, 0 ≤ q → 7*(q*n) - C*q ≤ ∑ x : Fin n, dProb q x := by
  refine ⟨896, by norm_num, fun {n} hn {q} hq => ?_⟩
  have hpt (j : Fin n) : (q * n) * dWeight j ≤ dProb q j + (if j.val = 0 then 896 * q else 0) := by
    by_cases hj : j ∈ lengthSet n
    · have hdp : dProb q j = (q * n) * dWeight j := by
        unfold dWeight
        rw [dProb, if_pos hj]
      rw [hdp]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> positivity
    · have hdp : dProb q j = 0 := by rw [dProb, if_neg hj]
      rw [hdp, zero_add]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]
        calc (q * n) * dWeight j = q * ((n : ℝ) * dWeight j) := by ring
          _ ≤ q * 896 := mul_le_mul_of_nonneg_left (dWeight_le hn j) hq
          _ = 896 * q := by ring
      · have hgt : 4 * n < 5 * j.val := by
          by_contra hle
          exact hj (mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩)
        rw [if_neg hj0, dWeight_out j hgt, mul_zero]
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hpt j
  rw [← mul_sum, dWeight_sum hn, sum_add_distrib] at hsum
  have hzero : ∑ j : Fin n, (if j.val = 0 then 896 * q else 0) = 896 * q := by
    refine sum_eq_single (⟨0, by omega⟩ : Fin n) ?_ ?_
    · intro b _ hb
      exact if_neg fun h => hb (Fin.ext h)
    · intro h
      exact absurd (mem_univ _) h
  rw [hzero, mul_comm (q * n) 7] at hsum
  linarith only [hsum]

private def pSurvey (n : ℕ) : Survey n (Fin n) where
  slots x := {(false, x)}
  want _ _ := 1
  weight _ := 1 / (n : ℝ)

private def dSurvey (n : ℕ) : Survey n (Fin n) where
  slots j := {(true, j)}
  want _ _ := 1
  weight j := if j ∈ lengthSet n then 1 / (n : ℝ) else 0

private def poolSurveys (n : ℕ) (j : Fin 3) : Survey n (Fin n) :=
  if j = 0 then countSurvey n else if j = 1 then pSurvey n else dSurvey n

private theorem pSurvey_weak (n : ℕ) : WeakInfluence (pSurvey n) 1 := by
  rintro ⟨b, x⟩
  cases b <;> simp [exposure, pSurvey]
  all_goals first | positivity | exact le_rfl | simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]

private theorem dSurvey_weak (n : ℕ) : WeakInfluence (dSurvey n) 1 := by
  rintro ⟨b, j⟩
  cases b <;> simp [exposure, dSurvey]
  all_goals (try split_ifs)
  all_goals first | positivity | exact le_rfl | simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]

private theorem poolSurveys_weak (n : ℕ) (j : Fin 3) : WeakInfluence (poolSurveys n j) 1 := by
  unfold poolSurveys
  split_ifs
  · exact count_weak n
  · exact pSurvey_weak n
  · exact dSurvey_weak n

private theorem pSurvey_score {n : ℕ} (ω : Colouring n) :
    score (pSurvey n) ω = (initP ω).card / (n : ℝ) := by
  simp only [score, pSurvey, ← mul_sum]
  have h (x : Fin n) : RandomTree.Colour.hit {(false, x)} (fun _ => (1 : Hue)) ω = if ω (false, x) = 1 then 1 else 0 := by simp [RandomTree.Colour.hit]
  rw [sum_congr rfl fun x _ => h x, sum_boole, one_div, mul_comm, ← div_eq_mul_inv]; rfl

private theorem dSurvey_score {n : ℕ} (ω : Colouring n) :
    score (dSurvey n) ω = (initD ω).card / (n : ℝ) := by
  simp only [score, dSurvey, ite_mul, zero_mul, ← sum_filter, filter_univ_mem, ← mul_sum]
  have h (x : Fin n) : RandomTree.Colour.hit {(true, x)} (fun _ => (1 : Hue)) ω = if ω (true, x) = 1 then 1 else 0 := by simp [RandomTree.Colour.hit]
  rw [sum_congr rfl fun x _ => h x, sum_boole, one_div, mul_comm, ← div_eq_mul_inv]; rfl

private theorem pSurvey_forecast {n : ℕ} {q : ℝ} (h : Feasible n q) :
    forecast (poolLaw q) (pSurvey n) = (∑ x : Fin n, pProb q x) / (n : ℝ) := by
  simp only [forecast, pSurvey, prod_singleton, mass_one h]
  have he (x : Fin n) : secondMass q (false, x) = pProb q x := by simp [secondMass]
  simp_rw [he]
  rw [← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]

private theorem dSurvey_forecast {n : ℕ} {q : ℝ} (h : Feasible n q) :
    forecast (poolLaw q) (dSurvey n) = (∑ j : Fin n, dProb q j) / (n : ℝ) := by
  simp only [forecast, dSurvey, prod_singleton, mass_one h]
  have he (j : Fin n) :
      (if j ∈ lengthSet n then 1 / (n : ℝ) else 0) * secondMass q (true, j) =
        (1 / (n : ℝ)) * dProb q j := by
    have hs : secondMass q (true, j) = dProb q j := by simp [secondMass]
    rw [hs]
    by_cases hj : j ∈ lengthSet n
    · rw [if_pos hj]
    · rw [if_neg hj, zero_mul, dProb, if_neg hj, mul_zero]
  rw [sum_congr rfl fun j _ => he j, ← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]

/-- **Sizes of the three pools.** -/
theorem pool_counts {q ε : ℝ} (hq : 0 < q) (hq' : q < 1/10000) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => prob (poolProd n q) fun ω => ¬ (((initE ω).card : ℝ) ≤ 2*(q*n) + ε*n ∧ 6*(q*n) ≤ (initP ω).card + ε*n ∧ 7*(q*n) ≤ (initD ω).card + ε*n)) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := dProb_sum_ge
  have hS := highProb_surveys (B := 1) (C := 3) (δ := ε / 2)
    (Y := fun n => Fin n) (I := fun _ => Fin 3) q poolSurveys 0
    zero_lt_one (half_pos hε)
    (Eventually.of_forall fun _ => by rw [Fintype.card_fin, pow_zero, mul_one]; norm_num)
    (Eventually.of_forall poolSurveys_weak)
  have hCq : ∀ᶠ n : ℕ in atTop, C * q ≤ (ε / 2) * (n : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)).eventually
      (eventually_ge_atTop (C * q))
  change HighProb q (fun n ω => ((initE ω).card : ℝ) ≤ 2*(q*n) + ε*n ∧ 6*(q*n) ≤ (initP ω).card + ε*n ∧ 7*(q*n) ≤ (initD ω).card + ε*n)
  refine hS.mono ?_
  filter_upwards [eventually_ge_atTop 20, hCq] with n hn hCn ω hrel
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : Feasible n q := feasible hn hq hq'
  have hnear_card : ((∅ : Finset (Draw n)).card : ℝ) ≤ radius (ε / 2) 1 * n := by
    rw [card_empty, Nat.cast_zero]
    exact mul_nonneg (radius_pos (half_pos hε) zero_lt_one).le hn0.le
  have hnear : Near (radius (ε / 2) 1) ω ω := ⟨∅, hnear_card, fun _ _ => rfl⟩
  have h0 := abs_le.1 (hrel 0 ω hnear)
  have h1 := abs_le.1 (hrel 1 ω hnear)
  have h2 := abs_le.1 (hrel 2 ω hnear)
  have hp0 : poolSurveys n 0 = countSurvey n := if_pos rfl
  have hp1 : poolSurveys n 1 = pSurvey n := (if_neg (by decide)).trans (if_pos rfl)
  have hp2 : poolSurveys n 2 = dSurvey n := (if_neg (by decide)).trans (if_neg (by decide))
  rw [hp0, count_score, count_forecast hn hf] at h0
  rw [hp1, pSurvey_score, pSurvey_forecast hf] at h1
  rw [hp2, dSurvey_score, dSurvey_forecast hf] at h2
  have hE : ((initE ω).card : ℝ) ≤ 2 * (q * n) + ε * n := by
    have hE1 : ((initE ω).card : ℝ) / n ≤ 2 * q + ε / 2 := by linarith only [h0.2]
    have hE2 := (div_le_iff₀ hn0).1 hE1
    calc ((initE ω).card : ℝ) ≤ (2 * q + ε / 2) * n := hE2
      _ = 2 * (q * n) + (ε / 2) * n := by ring
      _ ≤ 2 * (q * n) + ε * n :=
          add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [hε]) hn0.le) _
  have hP : 6 * (q * n) ≤ ((initP ω).card : ℝ) + ε * n := by
    have hP1 : (∑ x : Fin n, pProb q x) / n - ε / 2 ≤ ((initP ω).card : ℝ) / n := by
      linarith only [h1.1]
    have hP2 := mul_le_mul_of_nonneg_right hP1 hn0.le
    rw [sub_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne'] at hP2
    have hP3 : (ε / 2) * (n : ℝ) ≤ ε * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε]) hn0.le
    linarith only [hP2, pProb_sum_ge hn (q := q), hP3]
  have hD : 7 * (q * n) ≤ ((initD ω).card : ℝ) + ε * n := by
    have hD1 : (∑ x : Fin n, dProb q x) / n - ε / 2 ≤ ((initD ω).card : ℝ) / n := by
      linarith only [h2.1]
    have hD2 := mul_le_mul_of_nonneg_right hD1 hn0.le
    rw [sub_mul, div_mul_cancel₀ _ hn0.ne', div_mul_cancel₀ _ hn0.ne'] at hD2
    have hhalf : (ε / 2) * (n : ℝ) + (ε / 2) * (n : ℝ) = ε * (n : ℝ) := by ring
    linarith only [hD2, hC hn hq.le, hCn, hhalf]
  exact ⟨hE, hP, hD⟩

end LargeTrees.LongChains

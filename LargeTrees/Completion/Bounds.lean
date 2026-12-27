import LargeTrees.Completion.Counting

/-! D.3 §1. Explicit bounds valid starting at n = 20.
Power comparison as in Dumas, Graceful/Nominal.lean, Marginals.uniform.
-/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter
variable {q : ℝ}

theorem n_le_small (n : ℕ) : (n:ℝ) ≤ 20 * small n := by
  exact_mod_cast (show n ≤ 20 * small n by unfold small; omega)

theorem n_le_central (hn : 20 ≤ n) : (n:ℝ) ≤ 20 * (centralSet n).card := by
  exact (n_le_small n).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast central_count hn) (by norm_num))

theorem n_le_omega (hn : 20 ≤ n) : (n:ℝ)^6 ≤ 64 * (Omega n).card := by
  have hw : (n:ℝ) ≤ 2 * wide n := by
    exact_mod_cast (show n ≤ 2 * wide n by unfold wide; omega)
  have h := pow_le_pow_left₀ (by positivity) hw 6
  rw [mul_pow] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast omega_count hn) (by norm_num))

theorem central_pos (hn : 20 ≤ n) : (0:ℝ) < (centralSet n).card := by
  have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith [n_le_central hn]

theorem omega_pos (hn : 20 ≤ n) : (0:ℝ) < (Omega n).card := by
  have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  linarith [n_le_omega hn, show 0 < (n:ℝ)^6 by positivity]

theorem marginal_nonneg (f : Inside n → Fin n) (j : Fin n) : 0 ≤ marginal f j := by
  unfold marginal
  positivity

theorem marginal_upper (hn : 20 ≤ n) {f : Inside n → Fin n} {j : Fin n}
    (h : (hits f j).card ≤ 2*n^5) : n * marginal f j ≤ 128 := by
  change (n:ℝ) * ((hits f j).card / ((Omega n).card:ℝ)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (omega_pos hn)]
  have hh : ((hits f j).card:ℝ) ≤ 2*(n:ℝ)^5 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n), n_le_omega hn]

theorem marginal_lower (hn : 20 ≤ n) {f : Inside n → Fin n} {j : Fin n}
    (h : (small n)^5 ≤ (hits f j).card) : 1/(20:ℝ)^5 ≤ n * marginal f j := by
  change _ ≤ (n:ℝ) * ((hits f j).card / ((Omega n).card:ℝ))
  rw [← mul_div_assoc, le_div_iff₀ (omega_pos hn)]
  have hs := pow_le_pow_left₀ (by positivity) (n_le_small n) 5
  rw [mul_pow] at hs
  have hh : (small n:ℝ)^5 ≤ (hits f j).card := by exact_mod_cast h
  have ho : ((Omega n).card:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast omega_upper n
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]

theorem endMarginal_upper (hn : 20 ≤ n) (i : Fin 6) (j : Fin n) : n * endMarginal i j ≤ 128 := by
  rw [endMarginal, ← mul_div_assoc, div_le_iff₀ (central_pos hn), mul_sum, mul_comm (128:ℝ)]
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun a _ => marginal_upper hn (end_upper i a j))

theorem endMarginal_nonneg (i : Fin 6) (j : Fin n) : 0 ≤ endMarginal i j := by
  exact div_nonneg (sum_nonneg fun _ _ => marginal_nonneg _ _) (Nat.cast_nonneg _)

theorem uProb_bounds (hn : 20 ≤ n) (hq : 0 < q) (j : Fin n) : 0 ≤ uProb q j ∧ uProb q j ≤ 40*q := by
  unfold uProb
  split
  · refine ⟨by positivity, (div_le_iff₀ (central_pos hn)).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (n_le_central hn) hq.le]
  exact ⟨le_rfl,by positivity⟩

theorem pProb_bounds (hn : 20 ≤ n) (hq : 0 < q) (j : Fin n) : q/20^5 ≤ pProb q j ∧ pProb q j ≤ 768*q := by
  rw [pProb, mul_assoc, mul_sum]
  constructor
  · rw [show q / 20^5 = q * (1/20^5) by ring]
    apply mul_le_mul_of_nonneg_left _ hq.le
    refine (marginal_lower hn (pos_lower hn j)).trans ?_
    exact single_le_sum (f:=fun i : Fin 6 => (n:ℝ) * marginal (fun w => w i) j)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (marginal_nonneg _ _)) (mem_univ 0)
  apply le_trans (b:=q * ((univ : Finset (Fin 6)).card • (128:ℝ)))
  · apply mul_le_mul_of_nonneg_left _ hq.le
    apply sum_le_card_nsmul
    intro i _
    apply marginal_upper hn
    have := pos_upper i j
    omega
  norm_num [nsmul_eq_mul]
  linarith

theorem dProb_bounds (hn : 20 ≤ n) (hq : 0 < q) {j : Fin n} (hj : j ∈ lengthSet n) :
    q/20^5 ≤ dProb q j ∧ dProb q j ≤ 896*q := by
  rw [dProb, if_pos hj, mul_assoc, mul_add (n:ℝ), mul_add (n:ℝ), mul_sum]
  have h₀ := mul_nonneg (Nat.cast_nonneg n) (endMarginal_nonneg 0 j)
  have h₅ := mul_nonneg (Nat.cast_nonneg n) (endMarginal_nonneg 5 j)
  constructor
  · rw [show q / 20^5 = q * (1/20^5) by ring]
    apply mul_le_mul_of_nonneg_left _ hq.le
    refine le_add_of_nonneg_of_le (add_nonneg h₀ h₅) ?_
    have hl := marginal_lower hn (mid_lower hn hj)
    rw [show (fun x : Inside n => gap (x 0) (x 1)) =
      (fun x => gap (x (0:Fin 5).castSucc) (x (0:Fin 5).succ)) by rfl] at hl
    refine hl.trans ?_
    exact single_le_sum (f:=fun i : Fin 5 =>
      (n:ℝ) * marginal (fun w => gap (w i.castSucc) (w i.succ)) j)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (marginal_nonneg _ _)) (mem_univ 0)
  apply le_trans (b:=q * ((128 + 128) + (univ : Finset (Fin 5)).card • (128:ℝ)))
  · apply mul_le_mul_of_nonneg_left _ hq.le
    exact add_le_add (add_le_add (endMarginal_upper hn 0 j) (endMarginal_upper hn 5 j))
      (sum_le_card_nsmul _ _ _ fun i _ => marginal_upper hn (mid_upper i j))
  norm_num [nsmul_eq_mul]
  linarith

theorem feasible (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1 / 10000) : Feasible n q := by
  refine ⟨card_pos.mp (Nat.cast_pos.mp (central_pos hn)),
    card_pos.mp (Nat.cast_pos.mp (omega_pos hn)), ?_⟩
  rintro ⟨_ | _,j⟩
  · change Fits (uProb q j) (pProb q j)
    obtain ⟨hu,hu'⟩ := uProb_bounds hn hq j
    obtain ⟨hp,hp'⟩ := pProb_bounds hn hq j
    exact ⟨hu,by linarith,by linarith⟩
  change Fits 0 (dProb q j)
  by_cases hj : j ∈ lengthSet n
  · obtain ⟨hd,hd'⟩ := dProb_bounds hn hq hj
    exact ⟨le_rfl,by linarith,by linarith⟩
  simp [Fits,dProb,hj]

theorem eventually_feasible (hq : 0 < q) (hq' : q < 1 / 10000) : ∀ᶠ n : ℕ in atTop, Feasible n q := by
  filter_upwards [eventually_ge_atTop 20] with n hn
  exact feasible hn hq hq'

end LargeTrees.Completion

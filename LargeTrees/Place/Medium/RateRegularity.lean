import LargeTrees.Place.Medium.Rates

/-!
# Regularity of the bulk rates

Away from the breakpoints `J₀ 2^i` and `J` (`Rg`) the rates move slowly: `Rg.rmp`, `rte_reg`. The load identities `lab_eq`, `len_ge` hold there.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset

variable {m J J₀ n : ℕ} {q τ c D : ℝ}

/-- Depth at distance `Y` from every breakpoint. -/
structure Rg (J J₀ n Y k : ℕ) : Prop where
  two : ∀ i ≤ n+1, J₀ * 2^i + Y ≤ k ∨ k + Y ≤ J₀ * 2^i
  jj : J + Y ≤ k ∨ k + Y ≤ J

theorem rmp_eq (h : Rt m J J₀ n q τ c D) {k k' : ℕ} (hk : ∀ i ≤ n, J₀ * 2^i ≤ k ↔ J₀ * 2^i ≤ k') : rmp c D J₀ k = rmp c D J₀ k' := by
  have key {k k' : ℕ} (hk : ∀ i ≤ n, J₀ * 2^i ≤ k → J₀ * 2^i ≤ k') : rmp c D J₀ k ≤ rmp c D J₀ k' := by
    refine mul_le_mul_of_nonneg_left ?_ h.c0
    rcases le_total n (Nat.log 2 (k/J₀)) with h1 | h1
    · have h2 : k/J₀ ≠ 0 := fun h2 => by
        rw [h2, Nat.log_zero_right] at h1
        have h3 := h.n1
        rw [Nat.le_zero.1 h1, Nat.cast_zero, mul_zero] at h3
        exact absurd h3 (by norm_num)
      have h3 : J₀ * 2^n ≤ k := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le h.J0).1 ((Nat.pow_le_pow_right two_pos h1).trans (Nat.pow_log_le_self 2 h2))
      have h4 : 2^n ≤ k'/J₀ := (Nat.le_div_iff_mul_le h.J0).2 (by rw [mul_comm]; exact hk n le_rfl h3)
      exact (min_le_left _ _).trans (le_min le_rfl (h.n1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_log_of_pow_le one_lt_two h4)) h.D0.le)))
    · refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) h.D0.le)
      by_cases h2 : k/J₀ = 0
      · rw [h2, Nat.log_zero_right]; exact Nat.zero_le _
      · have h3 : J₀ * 2^(Nat.log 2 (k/J₀)) ≤ k := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le h.J0).1 (Nat.pow_log_le_self 2 h2)
        exact Nat.le_log_of_pow_le one_lt_two ((Nat.le_div_iff_mul_le h.J0).2 (by rw [mul_comm]; exact hk _ h1 h3))
  exact le_antisymm (key fun i hi => (hk i hi).1) (key fun i hi => (hk i hi).2)

variable {Y k k' : ℕ}

theorem Rg.rmp (h : Rt m J J₀ n q τ c D) (hk : Rg J J₀ n Y k) (h1 : k < k' + Y) (h2 : k' < k + Y) : rmp c D J₀ k' = rmp c D J₀ k :=
  rmp_eq h fun i hi => by rcases hk.two i (by omega) with h3 | h3 <;> constructor <;> intro h4 <;> omega

theorem Rg.half (h : Rt m J J₀ n q τ c D) (hk : Rg J J₀ n Y k) (h1 : k < k' + Y) (h2 : k' < k + Y) : Med.rmp c D J₀ (k'/2) = Med.rmp c D J₀ (k/2) :=
  rmp_eq h fun i hi => by
    have h5 : J₀ * 2^(i+1) = 2 * (J₀ * 2^i) := by rw [pow_succ]; ring
    rcases hk.two (i+1) (by omega) with h3 | h3 <;> rw [h5] at h3 <;> constructor <;> intro h4 <;> omega

theorem Pl_reg (h : Rt m J J₀ n q τ c D) (hk : Rg J J₀ n Y k) (h1 : k < k' + Y) (h2 : k' < k + Y) (hm : k ≤ m) (hm' : k' ≤ m) {h₀ : ℕ} (h3 : k ≤ k' + h₀) (h4 : k' ≤ k + h₀) :
    |Pl m J q τ (m-k') - Pl m J q τ (m-k)| ≤ h₀ / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast h.mpos
  by_cases h5 : J ≤ k
  · have h6 : J ≤ k' := by rcases hk.jj with h6 | h6 <;> omega
    rw [Pl_mid (by omega), Pl_mid (by omega), Nat.cast_sub hm, Nat.cast_sub hm']
    have h7 : (1 - q * (1 + τ * (1 - 2 * ((m:ℝ) - k') / m)) - (1 - q * (1 + τ * (1 - 2 * ((m:ℝ) - k) / m)))) = 2 * q * τ * ((k:ℝ) - k') / m := by field_simp; ring
    rw [h7, abs_div, abs_of_pos hm0]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    have h8 : |(k:ℝ) - k'| ≤ h₀ := by
      have h9 : (k:ℝ) ≤ k' + h₀ := by exact_mod_cast h3
      have h10 : (k':ℝ) ≤ k + h₀ := by exact_mod_cast h4
      rw [abs_le]; constructor <;> linarith only [h9, h10]
    have h9 : 2 * q * τ ≤ 1 := by nlinarith only [h.q0, h.q4, h.t0, h.t1]
    have h10 : 0 ≤ 2 * q * τ := by have := h.q0; have := h.t0; positivity
    rw [abs_mul, abs_of_nonneg h10]
    exact (mul_le_of_le_one_left (abs_nonneg _) h9).trans h8
  · have h6 : ¬ J ≤ k' := by rcases hk.jj with h6 | h6 <;> omega
    rw [Pl_near (by omega), Pl_near (by omega), sub_self, abs_zero]
    positivity

theorem far_reg (h : Rt m J J₀ n q τ c D) (hk : Rg J J₀ n Y k) (hm : k ≤ m) (hm' : k' ≤ m) {h₀ : ℕ} (hY : h₀ < Y) (h3 : k ≤ k' + h₀) (h4 : k' ≤ k + h₀) :
    |far m J J₀ q τ c D k' - far m J J₀ q τ c D k| ≤ h₀ / m := by
  have h1 := Pl_reg h hk (by omega) (by omega) hm hm' h3 h4
  have h5 : (0:ℝ) ≤ h₀ / m := by positivity
  unfold far
  rw [hk.half h (by omega) (by omega)]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [h1.1, h1.2, h5]

/-- **The leaf rate moves slowly.** -/
theorem rte_reg (h : Rt m J J₀ n q τ c D) {t t' h₀ : ℕ} (ht : t ≤ m) (hk : Rg J J₀ n Y (min t (m-t))) (h0 : J₀ + Y ≤ min t (m-t)) (h2 : 2 * min t (m-t) + 2*Y ≤ m) (hY : h₀ < Y)
    (h3 : t ≤ t' + h₀) (h4 : t' ≤ t + h₀) : rte m J J₀ q τ c D t - h₀ / m ≤ rte m J J₀ q τ c D t' := by
  have hJ := h.J0
  rcases le_total t (m-t) with h5 | h5
  · rw [min_eq_left h5] at hk h0 h2
    rw [rte, if_neg (by omega), if_pos (by omega), rte, if_neg (by omega), if_pos (by omega), nea, nea, hk.rmp h (k':=t') (by omega) (by omega)]
    have h6 := (abs_le.1 (far_reg h hk ht (by omega) hY h3 h4)).2
    linarith only [h6]
  · rw [min_eq_right h5] at hk h0 h2
    rw [rte, if_neg (by omega), if_neg (by omega), if_pos (by omega), rte, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h6 := (abs_le.1 (far_reg h hk (Nat.sub_le _ _) (Nat.sub_le m t') hY (by omega) (by omega))).1
    linarith only [h6]

/-- Load identity of a label. -/
theorem lab_eq (h : Rt m J J₀ n q τ c D) {y : ℕ} (hy : y ≤ m) (h0 : J₀ ≤ min y (m-y)) (h2 : 2 * min y (m-y) < m) :
    rte m J J₀ q τ c D y + rte m J J₀ q τ c D (m-y) + rmp c D J₀ (min y (m-y)) = 1 - q := by
  have hJ := h.J0
  have key {k : ℕ} (hk : 2*k < m) (h0 : J₀ ≤ k) : rte m J J₀ q τ c D k + rte m J J₀ q τ c D (m-k) + rmp c D J₀ k = 1 - q := by
    rw [rte, if_neg (by omega), if_pos hk, rte, if_neg (by omega), if_neg (by omega), if_pos (by omega), show m - (m - k) = k by omega, nea]
    ring
  rcases le_total y (m-y) with h5 | h5
  · rw [min_eq_left h5] at h0 h2 ⊢; exact key h2 h0
  · rw [min_eq_right h5] at h0 h2 ⊢
    have h6 := key h2 h0
    rw [show m - (m - y) = y by omega] at h6
    linarith only [h6]

/-- Load of a length that is not short. -/
theorem len_ge (h : Rt m J J₀ n q τ c D) {d : ℕ} (hd : d ≤ m) (h0 : J₀ ≤ min d (m-d)) (h2 : 2 * min d (m-d) < m) (hJ' : J ≤ d) :
    Pl m J q τ d - D ≤ 2 * rte m J J₀ q τ c D d + rmp c D J₀ ((m-d)/2) := by
  have hJ := h.J0
  have hJm := h.Jm
  have hc1 : c ≤ 1 := by
    have h3 : c ≤ c * (1 + D) := le_mul_of_one_le_right h.c0 (by linarith only [h.D0])
    linarith only [h3, h.cD, h.q0]
  have hcD : c * D ≤ D := mul_le_of_le_one_left h.D0.le hc1
  rcases le_total d (m-d) with h5 | h5
  · rw [min_eq_left h5] at h0 h2
    rw [rte, if_neg (by omega), if_pos h2, rmp_top h (by omega), nea, far, rmp_top h hJ']
    have h4 := Pl_add h hJ' (by omega)
    have h6 := rmp_half (J₀:=J₀) h.c0 h.D0.le d
    rw [rmp_top h hJ'] at h6
    linarith only [h4, h6, hcD]
  · rw [min_eq_right h5] at h0 h2
    rw [rte, if_neg (by omega), if_neg (by omega), if_pos (by omega), far, show m - (m - d) = d by omega]
    linarith only [h.D0]

/-- Labels carried by the chains, counted over the bases in use. -/
def ct (m J J₀ w : ℕ) (c D : ℝ) : ℝ := ∑ s : Fin (m+1), if s.val + 2*w + 2 + J ≤ m then rmp c D J₀ (s/2) else 0

/-- **Exact total.** Leaves and chains together carry no more labels than there are undrawn ones. -/
theorem rte_ct (h : Rt m J J₀ n q τ c D) (w : ℕ) : 2 * ∑ t : Fin (m+1), rte m J J₀ q τ c D t + ct m J J₀ w c D ≤ (m+1) * (1 - q) := by
  have h1 : ∑ t : Fin (m+1), rte m J J₀ q τ c D t = ∑ t : Fin (m+1), rte m J J₀ q τ c D (m-t) := by
    refine (Equiv.sum_comp Fin.revPerm fun t : Fin (m+1) => rte m J J₀ q τ c D t).symm.trans (sum_congr rfl fun t _ => ?_)
    rw [Fin.revPerm_apply, Fin.val_rev, show m + 1 - (t.val + 1) = m - t.val by omega]
  have hR (k) := rmp_nonneg (J₀:=J₀) h.c0 h.D0.le k
  have h2 : ct m J J₀ w c D ≤ ∑ t : Fin (m+1), rmp c D J₀ (min t.val (m-t)) := by
    let φ (s : Fin (m+1)) : Fin (m+1) := if s.val % 2 = 0 then ⟨s/2, by omega⟩ else ⟨m - s/2, by omega⟩
    have hφ (s : Fin (m+1)) : (φ s).val = if s.val % 2 = 0 then s.val/2 else m - s/2 := by dsimp only [φ]; split <;> rfl
    have hi : Function.Injective φ := fun a b hab => by
      have h3 := congrArg Fin.val hab
      rw [hφ, hφ] at h3
      have h4 := a.isLt; have h5 := b.isLt
      refine Fin.ext ?_
      split at h3 <;> split at h3 <;> omega
    refine le_trans (sum_le_sum (g:=fun s : Fin (m+1) => rmp c D J₀ (min (φ s).val (m - φ s))) fun s _ => ?_) ?_
    · have h3 : min (φ s).val (m - φ s) = s.val/2 := by
        have h4 := s.isLt
        rw [hφ]; split <;> omega
      dsimp only
      rw [h3]
      split
      · exact le_rfl
      · exact hR _
    · rw [← sum_image (s:=univ) (g:=φ) (f:=fun t : Fin (m+1) => rmp c D J₀ (min t.val (m-t))) fun a _ b _ hab => hi hab]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hR _
  have h3 : ∑ t : Fin (m+1), (rte m J J₀ q τ c D t + rte m J J₀ q τ c D (m-t) + rmp c D J₀ (min t.val (m-t))) ≤ (m+1) * (1 - q) := by
    refine (sum_le_card_nsmul _ _ _ fun t _ => lab_load h (Nat.lt_succ_iff.1 t.isLt)).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [sum_add_distrib, sum_add_distrib, ← h1] at h3
  linarith only [h2, h3]

theorem ct_mul (m J J₀ w : ℕ) (c D : ℝ) : ct m J J₀ w c D = c * ct m J J₀ w 1 D := by
  rw [ct, ct, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split
  · rw [rmp, rmp, one_mul]
  · rw [mul_zero]

/-- The chains can carry nearly everything. -/
theorem ct_ge (hD : 0 < D) (hJ : 0 < J₀) (top : J₀ * 2^n ≤ J) (n1 : 1 ≤ D * n) (w : ℕ) : (m:ℝ) + 1 - (3*J + 2*w + 2 : ℕ) ≤ ct m J J₀ w 1 D := by
  have h1 : ((univ.filter fun s : Fin (m+1) => 2*J ≤ s.val ∧ s.val + 2*w + 2 + J ≤ m).card : ℝ) ≤ ct m J J₀ w 1 D := by
    rw [← sum_boole]
    refine sum_le_sum fun s _ => ?_
    dsimp only
    by_cases h2 : s.val + 2*w + 2 + J ≤ m
    · rw [if_pos h2]
      split
      · rename_i h3
        have h4 : 2^n ≤ s.val/2 / J₀ := (Nat.le_div_iff_mul_le hJ).2 (by rw [mul_comm]; omega)
        have h5 : n ≤ Nat.log 2 (s.val/2 / J₀) := Nat.le_log_of_pow_le one_lt_two h4
        rw [rmp, min_eq_left (n1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h5) hD.le)), mul_one]
      · exact rmp_nonneg zero_le_one hD.le _
    · rw [if_neg h2, if_neg fun h3 => h2 h3.2]
  refine le_trans ?_ h1
  have h2 : m + 1 ≤ (univ.filter fun s : Fin (m+1) => 2*J ≤ s.val ∧ s.val + 2*w + 2 + J ≤ m).card + (3*J + 2*w + 2) := by
    have h3 := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin (m+1)))) fun s => 2*J ≤ s.val ∧ s.val + 2*w + 2 + J ≤ m
    rw [card_univ, Fintype.card_fin] at h3
    have h4 : (univ.filter fun s : Fin (m+1) => ¬ (2*J ≤ s.val ∧ s.val + 2*w + 2 + J ≤ m)).card ≤ (range (2*J) ∪ Ico (m + 1 - (2*w + 2 + J)) (m+1)).card :=
      card_le_card_of_injOn Fin.val (fun s hs => by
        have h5 := (mem_filter.1 (mem_coe.1 hs)).2
        have h6 := s.isLt
        rw [mem_union, mem_range, mem_Ico]
        omega) fun _ _ _ _ h => Fin.ext h
    have h5 := card_union_le (range (2*J)) (Ico (m + 1 - (2*w + 2 + J)) (m+1))
    rw [card_range, Nat.card_Ico] at h5
    omega
  have h3 : (m:ℝ) + 1 ≤ (univ.filter fun s : Fin (m+1) => 2*J ≤ s.val ∧ s.val + 2*w + 2 + J ≤ m).card + (3*J + 2*w + 2 : ℕ) := by exact_mod_cast h2
  linarith only [h3]

end LargeTrees.Place.Med

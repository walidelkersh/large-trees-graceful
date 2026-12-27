import LargeTrees.Rows.Medium.LoadsAfterEdits

/-!
# Mean load of the labels

The expected loads of labels and of lengths have equal weighted sums, so the labels miss little on average.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

variable {m J : ℕ} {q τ K ξ : ℝ} {pd : ℕ → ℝ} {w : Nm m × Nm m × Nm m → ℝ} {p : Nm m → ℝ}

theorem EL_part (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (i : Fin 3) (g : Nm m × Nm m × Nm m → Fin (m+1))
    (hg : ∀ e, (num m).IsRow e.1 e.2.1 e.2.2 → ∀ x, (i, x) ∈ tri e ↔ x = g e) :
    ∑ x, p (i, x) * EL w p (i, x) = ∑ e, (if nc e then w e else 0) * ∏ v ∈ tri e, p v := by
  unfold EL avg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : w e = 0
  · simp [h]
  · have h1 := hg e (hw e h)
    rw [sum_eq_single (g e) (fun x _ hx => by rw [if_neg fun h2 => hx ((h1 x).1 h2.1), zero_mul, mul_zero]) (fun h2 => absurd (mem_univ _) h2),
      ← mul_prod_erase (tri e) p ((h1 _).2 rfl)]
    by_cases h2 : nc e
    · rw [if_pos ⟨(h1 _).2 rfl, h2⟩, if_pos h2]; ring
    · rw [if_neg fun h3 => h2 h3.2, if_neg h2]; ring

/-- Labels and lengths carry the same expected weight. -/
theorem EL_sum (hw : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) :
    ∑ y, p (1, y) * EL w p (1, y) = ∑ d, p (2, d) * EL w p (2, d) := by
  have h1 (e : Nm m × Nm m × Nm m) (h : (num m).IsRow e.1 e.2.1 e.2.2) : e = nr e.1.2 e.2.1.2 := row_nr h
  rw [EL_part hw 1 (fun e => e.2.1.2) (fun e h x => by rw [h1 e h]; exact tri_nr1.trans eq_comm),
    EL_part hw 2 (fun e => dst e.2.1.2 e.1.2) fun e h x => by rw [h1 e h]; exact tri_nr2.trans eq_comm]

theorem sum_slope {n : ℕ} (hm : 0 < m) (hn : n + 1 ≤ m) : 0 ≤ ∑ d ∈ Icc 1 n, (1 - 2 * (d:ℝ) / m) := by
  have h1 (n : ℕ) : ∑ d ∈ Icc 1 n, (1 - 2 * (d:ℝ) / m) = n - n * (n+1) / m := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have h2 : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : (n:ℝ) + 1 ≤ m := by exact_mod_cast hn
  rw [h1, sub_nonneg, div_le_iff₀ h2]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

/-- **The labels miss little on average.** -/
theorem Marks.lab_sum {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop}
    (hM : Marks m J q τ K pd P sel) (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1) (hm1 : 1 ≤ m)
    (hJ' : 2/(τ^3)^2 ≤ (J:ℝ)) (hξ : 0 < ξ) (hJ : ξ*m ≤ J) (hBm : 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) ≤ τ^2) :
    ∑ y : Fin (m+1), (if 1 ≤ y.val then 1 - EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) (1, y) else 0) ≤ J + (11*K+23)*τ^2*m := by
  have hC := hM.cfg hq hq1 hK ht hs hm1 hJ'
  obtain ⟨t1, t2, t3⟩ := small_tau hK hs
  obtain ⟨-, hlo⟩ := hM.loads hq hq1 hK ht hs hm1 hJ' hξ hJ
  obtain ⟨w, hwd⟩ : ∃ w, w = wt m J q τ (1 + (2*K+5)*τ^2) pd := ⟨_, rfl⟩
  rw [← hwd] at hlo ⊢
  have hrow (e) (he : w e ≠ 0) : (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val := by rw [hwd] at he; exact lift_row he
  have hw0 (e) : 0 ≤ w e := by rw [hwd]; exact (hC.wt_bd hξ hJ e).1
  have hp (v : Nm m) := pr_mem P sel v
  have hEL (s : Nm m) : 0 ≤ EL w (pr P sel) s :=
    sum_nonneg fun e _ => mul_nonneg (by dsimp only; split; exact hw0 e; exact le_rfl) (prod_nonneg fun v _ => (hp v).1)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hJm : J ≤ m := hC.Jm
  have hJ1 : 1 ≤ J := hC.Jpos
  set ε := (10*K+23)*τ^2 with hε
  have hτ := sq_nonneg τ
  have hKτ := mul_nonneg hK hτ
  have hsum := EL_sum (w:=w) (p:=pr P sel) fun e he => (hrow e he).1
  -- labels
  have hl : ∑ y, pr P sel (1, y) * EL w (pr P sel) (1, y) = q * ∑ y : Fin (m+1), if 1 ≤ y.val then EL w (pr P sel) (1, y) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split
    · next hy =>
        have h1 := hM.lab 1 (by decide) y.val hy (Nat.lt_succ_iff.1 y.2)
        have h2 : (ob 1 y.val : Nm m) = (1, y) := ob_eta ((1 : Fin 3), y)
        rw [h2] at h1; rw [h1]
    · next hy =>
        have h1 : EL w (pr P sel) (1, y) = 0 := by
          unfold EL avg
          refine sum_eq_zero fun e _ => ?_
          dsimp only
          split
          · next h2 =>
              by_cases h3 : w e = 0
              · rw [h3, zero_mul]
              · obtain ⟨h4, h5⟩ := hrow e h3
                rw [row_nr h4] at h2
                have h6 := tri_nr1.1 h2.1
                exact absurd (h6 ▸ h5.2.1) hy
          · rw [zero_mul]
        rw [h1, mul_zero, mul_zero]
  -- lengths
  have hd : q * ((1 - K*τ^2) * (1 - ε) * ((m - J : ℕ) : ℝ)) ≤ ∑ d, pr P sel (2, d) * EL w (pr P sel) (2, d) := by
    have h1 : ∑ d ∈ Icc 1 (m-J), pd d * (1 - ε) ≤ ∑ d, pr P sel (2, d) * EL w (pr P sel) (2, d) := by
      have h2 : ∑ d : Fin (m+1), pr P sel (2, d) * EL w (pr P sel) (2, d) = ∑ d ∈ range (m+1), pr P sel (ob 2 d) * EL w (pr P sel) (ob 2 d) := by
        rw [← Fin.sum_univ_eq_sum_range (fun d => pr P sel (ob 2 d) * EL w (pr P sel) (ob 2 d)) (m+1)]
        refine sum_congr rfl fun d _ => ?_
        have h3 : (ob 2 d.val : Nm m) = (2, d) := ob_eta ((2 : Fin 3), d)
        rw [h3]
      rw [h2]
      refine le_trans (sum_le_sum fun d hd => ?_) (sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => mul_nonneg (hp _).1 (hEL _))
      · obtain ⟨h3, h4⟩ := mem_Icc.1 hd
        have h5 : d + J ≤ m := by omega
        rw [hM.len d h3 h5]
        refine mul_le_mul_of_nonneg_left ?_ (hC.pd_pos h3 h5).le
        have h6 := hlo d h3 h5
        linarith only [h6, hBm, hε]
      · obtain ⟨h3, h4⟩ := mem_Icc.1 hd
        exact mem_range.2 (by omega)
    refine le_trans ?_ h1
    rw [← sum_mul]
    have h2 : q * ((1 - K*τ^2) * ((m - J : ℕ) : ℝ)) ≤ ∑ d ∈ Icc 1 (m-J), pd d := by
      have h3 : ∑ d ∈ Icc 1 (m-J), (q*(1 - K*τ^2) + q*τ*(1 - 2*(d:ℝ)/m)) ≤ ∑ d ∈ Icc 1 (m-J), pd d := sum_le_sum fun d hd => by
        obtain ⟨h3, h4⟩ := mem_Icc.1 hd
        have h5 := (abs_le.1 (hM.near d h3 (by omega))).1
        linarith only [h5]
      refine le_trans ?_ h3
      rw [sum_add_distrib, ← mul_sum (Icc 1 (m-J)) (fun d : ℕ => 1 - 2*(d:ℝ)/m) (q*τ), sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      have h4 := mul_nonneg (mul_nonneg hq.le ht.le) (sum_slope (m:=m) (n:=m-J) (by omega) (by omega))
      linarith only [h4]
    have h3 : 0 ≤ 1 - ε := by
      rw [hε]; nlinarith only [hs, hKτ, mul_nonneg hK hKτ, hτ]
    calc _ = q * ((1 - K*τ^2) * ((m - J : ℕ) : ℝ)) * (1 - ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
  rw [← hsum, hl] at hd
  have h1 := le_of_mul_le_mul_left hd hq
  have h2 : ∑ y : Fin (m+1), (if 1 ≤ y.val then 1 - EL w (pr P sel) (1, y) else 0) = m - ∑ y : Fin (m+1), if 1 ≤ y.val then EL w (pr P sel) (1, y) else 0 := by
    have h3 : ∑ y : Fin (m+1), (if 1 ≤ y.val then (1:ℝ) else 0) = m := by
      rw [Fin.sum_univ_succ]; simp
    rw [← h3, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by split <;> simp
  rw [h2]
  have h3 : ((m - J : ℕ) : ℝ) = m - J := Nat.cast_sub hJm
  have h4 : (0:ℝ) ≤ m - J := by rw [← h3]; exact Nat.cast_nonneg _
  rw [h3] at h1
  have h5 : 1 - (11*K+23)*τ^2 ≤ (1 - K*τ^2) * (1 - ε) := by
    rw [hε]; nlinarith only [mul_nonneg hKτ hKτ, mul_nonneg hKτ hτ]
  have h6 := mul_le_mul_of_nonneg_right h5 h4
  have h7 : 0 ≤ (11*K+23)*τ^2 * J := by positivity
  linarith only [h1, h6, h7]

end LargeTrees.Rows

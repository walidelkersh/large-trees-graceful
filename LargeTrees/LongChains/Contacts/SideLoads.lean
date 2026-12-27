import LargeTrees.LongChains.Boundary.BundleCount

/-!
# Class 4: loads on fixed sides

Loads of rows from `shp1`, summed over all scales, with the numbers `bn` of rows. **`one_lab`**: a variable of slope `a` that lies on one side only (upper bound from the two-sided `bn_lab`).
**`con_ge`**: a variable of slope 1 at depth `t` whose tied length has deficit at least `t` (contact) supplies almost the full profile of that length.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {U m A N b T H : ℕ} {Q : ℕ → ℕ} {κ η : ℕ → ℝ} {X₀ X₁ : ℝ}

/-- **Labels on one side.** `x'` is the depth of `x` from either end. -/
theorem one_lab {a : ℕ} (ha : 1 ≤ a ∧ a ≤ A) (hA : 1 ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (k0 : ∀ j, 0 ≤ κ j) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : b ≤ T) (hH : N*b + 2*T = H)
    (hX : 6*A*X₁*b + 1 ≤ H) {x x' : ℕ} (hx : x < H) (hx' : x' = x ∨ x' = H-1-x) {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, min x (H-1-x) ≤ 3*(A*(2^j*U)) → κ j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, eta U (bn κ X₀ X₁ U b) j * labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x' ≤ y * (ulE N X₀ X₁ b T x + Real.log (6*A) / Real.log (X₁/X₀)) * (1 + 6*ϑ) / a := by
  have h2 := bn_lab (J := Unit) (m := m) (fun _ => a) (fun _ => False) (fun _ => ha) hA hU hQ0 hQ k0 h0 h1 hb hT hH hX hx hy hϑ h
  simp only [univ_unique, sum_singleton, if_false, add_zero] at h2
  have h3 : ∑ j ∈ range m, eta U (bn κ X₀ X₁ U b) j * labW a (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x' ≤ 2 * ∑ j ∈ range m, bl1 U Q (eta U (bn κ X₀ X₁ U b)) H a j x := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have e0 := eta_nn hU (bn κ X₀ X₁ U b) j
    have e1 := labW_nn a (Q j) (Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun t => wt_nn _ _ _) x
    have e2 := labW_nn a (Q j) (Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun t => wt_nn _ _ _) (H-1-x)
    unfold bl1
    rcases hx' with rfl | rfl <;> nlinarith [mul_nonneg e0 e1, mul_nonneg e0 e2]
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq (by ring))

/-- One scale from below. -/
theorem hat_lab_ge (hU : 0 < U) (j : ℕ) {q x : ℕ} (hq : 1 ≤ q) (hx : q ≤ x) : wt U j x - 2*q/((2^j*U : ℕ) : ℝ) ≤ labW 1 q (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x := by
  have e : labW 1 q (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x = labW 1 q (Ico 1 (2*(2^j*U) + x + 1)) (fun t => wt U j t) x := by
    unfold labW
    refine sum_subset (fun t ht => by rw [mem_Ico] at ht ⊢; omega) fun t ht ht' => ?_
    rw [mem_Ico] at ht ht'
    have h0 : wt U j (t : ℝ) = 0 := wt_high hU (by exact_mod_cast (by omega : 2*(2^j*U) ≤ t))
    show wt U j (t : ℝ) * _ = 0
    rw [h0, zero_mul]
  rw [e]
  have h := labW_ge (a := 1) (Q := q) (T := Ico 1 (2*(2^j*U) + x + 1)) (W := fun t => wt U j t) (x := x) (y := wt U j x - 2*q/((2^j*U : ℕ) : ℝ)) le_rfl hq (fun t => wt_nn _ _ _)
    (fun t h1 h2 => by rw [Nat.div_one] at h1 h2; rw [mem_Ico]; omega) (by rw [Nat.div_one]; omega) fun t h1 h2 => by
      rw [Nat.div_one] at h1 h2
      linarith [(wt_near hU j h1 h2).2]
  rwa [Nat.cast_one, div_one] at h

/-- All scales from below. -/
theorem scales_lab_ge (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hm : 1 ≤ m) (η0 : ∀ j, 0 ≤ η j) {x : ℕ} {z ϑ : ℝ} (hz : 0 ≤ z) (hϑ : 0 ≤ ϑ) (h2 : x ≤ 2^(m-1)*U)
    (hη : ∀ j < m, Rel U j x → (z ≤ η j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1 ≤ Q j ∧ Q j ≤ x) :
    z*(1 - 6*ϑ) ≤ ∑ j ∈ range m, η j * labW 1 (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x := by
  have h3 (j : ℕ) (hj : j ∈ range m) : z*(wt U j x - if Nea U j (Q j) x then 2*ϑ else 0) ≤ η j * labW 1 (Q j) (Ico 1 (2*(2^j*U))) (fun t => wt U j t) x := by
    have pos := labW_nn 1 (Q j) (Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun t => wt_nn _ _ _) x
    by_cases hc : Nea U j (Q j) x
    · rw [if_pos hc]
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hη j (mem_range.1 hj) (hc.rel hQ)
      by_cases hp : wt U j x - 2*ϑ ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hz hp).trans (mul_nonneg (η0 j) pos)
      push_neg at hp
      exact mul_le_mul h5 (le_trans (sub_le_sub_left (th_le hU h6) _) (hat_lab_ge hU j h7 h8)) hp.le (η0 j)
    · have hz0 : wt U j x = 0 := by
        by_cases h5 : j = 0 ∨ 2^j*U < 2*x
        · exact wt_high hU (by exact_mod_cast (by have := not_lt.1 fun h4 => hc ⟨h5, h4⟩; omega : 2*(2^j*U) ≤ x))
        · push_neg at h5; exact wt_low hU h5.1 (by exact_mod_cast h5.2)
      rw [hz0, if_neg hc, sub_zero, mul_zero]; exact mul_nonneg (η0 j) pos
  refine le_trans ?_ (sum_le_sum h3)
  rw [← mul_sum, sum_sub_distrib, sum_wt hU h2 hm, ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hz
  have h5 : (((range m).filter fun j => Nea U j (Q j) x).card : ℝ) ≤ 3 := by exact_mod_cast near_scales hU hQ
  exact (mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2*ϑ)).trans_eq (by ring)

/-- **Supply of the long lengths by contacts.** `d`: length, `t ≤ H-d`: depth of its label. -/
theorem con_ge (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hm : 1 ≤ m) (k0 : ∀ j, 0 ≤ κ j) (h0 : 1 ≤ X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : 2*T + b ≤ X₀*b) (hUb : (U:ℝ) ≤ X₀*b) (hH : N*b + 2*T = H) {d t : ℕ} (hd : d < H) (ht : t ≤ H-d) (hm' : H ≤ d + 2^(m-1)*U)
    {y ϑ ε : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 6*ϑ ≤ 1) (h : ∀ j < m, Rel U j t → (y ≤ κ j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1 ≤ Q j ∧ Q j ≤ t) :
    (y * (itp b (uwE N X₀ X₁) d - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) ≤
      ∑ j ∈ range m, eta U (bn κ X₀ X₁ U b) j * labW 1 (Q j) (Ico 1 (2*(2^j*U))) (fun s => wt U j s) t := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X00 : 0 < X₀ := by linarith
  have hh : (0:ℝ) < (H-d : ℕ) := by exact_mod_cast (by omega : 0 < H-d)
  have mn := scales_lab_ge (m := m) (η := eta U (bn κ X₀ X₁ U b)) (x := t) hU hQ hm (fun j => eta_nn hU _ j) (le_max_left 0 (y * prof X₀ X₁ ((2*(H-d : ℕ) : ℝ)/b) - ε)) hϑ (by omega) fun j hjm hr => ⟨⟨?_, (h j hjm hr).1.2.1⟩, (h j hjm hr).2⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by linarith)) mn
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hy) _
    have p2 : prof X₀ X₁ (((H-d : ℕ) : ℝ)/b) ≤ prof X₀ X₁ ((2*(H-d : ℕ) : ℝ)/b) + Real.log 2 / Real.log (X₁/X₀) := prof_cmp X00 h1 one_le_two (by positivity) (by positivity) (by rw [mul_div_assoc])
    have key : ∀ D, d/b ≤ D → D ≤ d/b+1 → uwE N X₀ X₁ D ≤ prof X₀ X₁ (((H-d : ℕ) : ℝ)/b) + Real.log (X₀+1) / Real.log (X₁/X₀) := fun D hD hD' => by
      have h4 := Nat.div_add_mod' d b
      have h5 := Nat.mul_le_mul_right b hD'
      rw [Nat.succ_mul] at h5
      have h6 : D*b ≤ d + b := by omega
      have X0b : 0 ≤ Real.log (X₀+1) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div X00).2 h1)).le
      unfold uwE
      split_ifs with hDN
      · have hd2 : dep N (N-1-D) + 1 = N - D := by unfold dep; omega
        rw [uw_eq (by omega), show ((dep N (N-1-D) : ℝ) + 1) = ((N-D : ℕ) : ℝ) by rw [← hd2]; push_cast; rfl]
        have n1 : (1:ℝ) ≤ (N-D : ℕ) := by exact_mod_cast (by omega : 1 ≤ N-D)
        refine prof_cmp X00 h1 (by linarith) (by linarith) (by positivity) ?_
        rw [div_le_iff₀ b0]
        have h7 : H - d ≤ (N-D)*b + (2*T + b) := by
          have h8 : (N-D)*b + D*b = N*b := by rw [← add_mul, Nat.sub_add_cancel hDN.le]
          omega
        have h9 : ((H-d : ℕ):ℝ) ≤ (N-D : ℕ)*b + (2*T + b) := by exact_mod_cast h7
        have h10 : X₀*b ≤ X₀*(N-D : ℕ)*b := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b0.le n1) X00.le
        linarith
      · rw [prof_one X00 h1 (by positivity)]
        · linarith
        · rw [div_le_iff₀ b0]
          have h8 := Nat.mul_le_mul_right b (not_lt.1 hDN)
          have h9 : H - d ≤ 2*T + b := by omega
          have h10 : ((H-d : ℕ):ℝ) ≤ 2*T + b := by exact_mod_cast h9
          linarith
    linarith [itp_leC hb (key _ le_rfl (Nat.le_succ _)) (key _ (Nat.le_succ _) le_rfl)]
  · obtain ⟨⟨k1, k2, k3⟩, -⟩ := h j hjm hr
    refine max_le (eta_nn hU _ j) (le_trans ?_ (bn_eta hU k0 j).2)
    refine sub_le_sub ?_ k3
    rcases hr.1 with rfl | hj
    · have e1 : prof X₀ X₁ (((2^0*U : ℕ) : ℝ)/b) = 1 := prof_one X00 h1 (by have := pow_pos' hU 0; positivity) (by rw [div_le_iff₀ b0, pow_zero, one_mul]; exact hUb)
      exact mul_le_mul k1 (prof_le.trans e1.ge) prof_nn (k0 _)
    · refine mul_le_mul k1 (prof_anti X00 h1 ?_ ?_) prof_nn (k0 _)
      · have := pow_pos' hU j
        positivity
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2^j*U ≤ 2*(H-d))) b0.le
end LargeTrees.LongChains

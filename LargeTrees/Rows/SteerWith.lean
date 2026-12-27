import LargeTrees.Rows.Charge

/-!
# Steering with a supermartingale

`steer_with`: `steer` with a separate step bound for every charge, and with one more quantity `F` (a failure probability that is still open), which
does not grow on average and ends below one.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real RandomTree.Colour

/-- One step of the exponential potential. -/
theorem exp_step {A : Type} [Fintype A] (P : Law A) {β g c S : ℝ} (β0 : 0 < β) {D : A → ℝ} (h1 : ∀ a, P.mass a ≠ 0 → c ≤ D a ∧ D a ≤ c + β)
    (h2 : mean P (fun a => D a - c) ≤ g) : mean P (fun a => exp ((D a - 2 * (S + g)) / β)) ≤ exp ((c - 2 * S) / β) := by
  let K := exp ((c - 2 * S) / β) * exp (-(2 * g / β))
  have h5 : mean P (fun a => exp ((D a - 2 * (S + g)) / β)) ≤ mean P (fun a => K * (1 + 2 / β * (D a - c))) := by
    refine sum_le_sum fun a _ => ?_
    by_cases ha : P.mass a = 0
    · rw [ha, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (P.pos a)
      obtain ⟨h6, h7⟩ := h1 a ha
      have h8 : exp ((D a - 2 * (S + g)) / β) = K * exp ((D a - c) / β) := by
        simp only [K, ← exp_add]
        congr 1
        field_simp
        ring
      dsimp only
      rw [h8]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos (exp_pos _) (exp_pos _)).le
      have h9 := exp_le_line (div_nonneg (sub_nonneg.2 h6) β0.le) ((div_le_one β0).2 (by linarith only [h7]))
      refine h9.trans (le_of_eq ?_)
      ring
  refine h5.trans ?_
  rw [RandomTree.Colour.mul, RandomTree.Colour.add, constant, RandomTree.Colour.mul]
  have h6 : 1 + 2 / β * mean P (fun a => D a - c) ≤ exp (2 * g / β) := by
    have h7 := mul_le_mul_of_nonneg_left h2 (div_pos two_pos β0).le
    have h8 := add_one_le_exp (2 * g / β)
    have h9 : 2 / β * g = 2 * g / β := by ring
    linarith only [h7, h8, h9]
  refine (mul_le_mul_of_nonneg_left h6 (mul_pos (exp_pos _) (exp_pos _)).le).trans (le_of_eq ?_)
  show _ * _ * _ = _
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Steering with a supermartingale.** -/
theorem steer_with {X St : Type} [Fintype X] {β : X → ℝ} (β0 : ∀ x, 0 < β x) (g : ℕ → X → ℝ) (C : St → X → ℝ) (F : ℕ → St → ℝ)
    (inv : ℕ → St → Prop) {s₀ : St} (h₀ : inv 0 s₀) (hC : ∀ x, C s₀ x = 0) (hF₀ : F 0 s₀ < 1/2) {T : ℕ} (hFn : ∀ i ≤ T, ∀ s, inv i s → 0 ≤ F i s)
    (step : ∀ i < T, ∀ s, inv i s → (∀ x, C s x ≤ β x * log (2 * Fintype.card X) + 2 * ∑ j ∈ range i, g j x) →
      ∃ (A : Type) (_ : Fintype A) (P : Law A) (nxt : A → St),
        (∀ a, P.mass a ≠ 0 → inv (i+1) (nxt a) ∧ ∀ x, C s x ≤ C (nxt a) x ∧ C (nxt a) x ≤ C s x + β x) ∧
        (∀ x, mean P (fun a => C (nxt a) x - C s x) ≤ g i x) ∧ mean P (fun a => F (i+1) (nxt a)) ≤ F i s) :
    ∃ s, inv T s ∧ F T s < 1 ∧ ∀ x, C s x ≤ β x * log (2 * Fintype.card X) + 2 * ∑ j ∈ range T, g j x := by
  let Φ : ℕ → St → ℝ := fun i s => ∑ x, exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β x)
  let n : ℝ := 2 * Fintype.card X
  have hn : 0 ≤ n := by positivity
  have hΦ0 (i s) : 0 ≤ Φ i s / n := div_nonneg (sum_nonneg fun x _ => (exp_pos _).le) hn
  have low {i s} (h : Φ i s / n < 1) (x : X) : C s x ≤ β x * log (2 * Fintype.card X) + 2 * ∑ j ∈ range i, g j x := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
    have hn' : 0 < n := by positivity
    have h1 : exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β x) ≤ n :=
      (single_le_sum (f:=fun x => exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β x)) (fun x _ => (exp_pos _).le) (mem_univ x)).trans
        (((div_lt_one hn').1 h).le)
    have h2 := (le_log_iff_exp_le ((exp_pos _).trans_le h1)).2 h1
    rw [div_le_iff₀ (β0 x)] at h2
    linarith only [h2]
  suffices h : ∀ i ≤ T, ∃ s, inv i s ∧ Φ i s / n + F i s < 1 by
    obtain ⟨s, h1, h2⟩ := h T le_rfl
    exact ⟨s, h1, by linarith only [h2, hΦ0 T s], low (by linarith only [h2, hFn T le_rfl s h1])⟩
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨s₀, h₀, ?_⟩
    have h1 : Φ 0 s₀ = Fintype.card X := by simp [Φ, hC]
    have h2 : Φ 0 s₀ / n ≤ 1/2 := by
      rw [h1]
      refine div_le_of_le_mul₀ hn (by norm_num) (le_of_eq ?_)
      show _ = 1/2 * (2 * _)
      ring
    linarith only [h2, hF₀]
  | succ i ih =>
    intro hi
    obtain ⟨s, hs, hΨ⟩ := ih (by omega)
    obtain ⟨A, _, P, nxt, h1, h2, h3⟩ := step i (by omega) s hs (low (by linarith only [hΨ, hFn i (by omega) s hs]))
    obtain ⟨a, ha, h4⟩ := exists_le_mean P fun a => Φ (i+1) (nxt a) / n + F (i+1) (nxt a)
    refine ⟨nxt a, (h1 a ha).1, h4.trans_lt (lt_of_le_of_lt ?_ hΨ)⟩
    rw [RandomTree.Colour.add]
    refine add_le_add ?_ h3
    have h5 : mean P (fun a => Φ (i+1) (nxt a) / n) = mean P (fun a => Φ (i+1) (nxt a)) / n := by
      have h6 := RandomTree.Colour.mul P (fun a => Φ (i+1) (nxt a)) n⁻¹
      simp only [div_eq_inv_mul]
      exact h6
    rw [h5]
    refine div_le_div_of_nonneg_right ?_ hn
    have h6 : mean P (fun a => Φ (i+1) (nxt a)) = ∑ x, mean P fun a => exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β x) :=
      mean_sum P fun a x => exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β x)
    rw [h6]
    refine sum_le_sum fun x _ => ?_
    simp only [sum_range_succ]
    exact exp_step P (β0 x) (fun a ha => (h1 a ha).2 x) (h2 x)

end LargeTrees.Rows

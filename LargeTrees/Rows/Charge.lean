import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Graceful.Patterns

/-!
# Greedy choices with many charge tests

`steer`: at each step a random move changes every test `x` by at most `β`, with mean at most `g i x`. Then moves
can be chosen so that every test ends at most `β log |X| + 2 ∑ g i x`. The bound also holds before every step, so
the lists offered by a step may rely on it. The proof keeps an exponential potential from growing.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real RandomTree.Colour

theorem exists_le_mean {A : Type} [Fintype A] (P : Law A) (F : A → ℝ) : ∃ a, P.mass a ≠ 0 ∧ F a ≤ mean P F := by
  refine Classical.byContradiction fun h => ?_
  have h1 (a) (ha : P.mass a ≠ 0) : mean P F < F a := not_le.1 fun h2 => h ⟨a, ha, h2⟩
  obtain ⟨a, _, ha⟩ : ∃ a ∈ univ, P.mass a ≠ 0 := exists_ne_zero_of_sum_ne_zero (by rw [P.total]; exact one_ne_zero)
  have h2 : ∑ a, P.mass a * mean P F < ∑ a, P.mass a * F a := by
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, mul_lt_mul_of_pos_left (h1 a ha) (lt_of_le_of_ne (P.pos a) ha.symm)⟩
    by_cases hb : P.mass b = 0
    · rw [hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h1 b hb).le (P.pos b)
  rw [← sum_mul, P.total, one_mul] at h2
  exact lt_irrefl _ h2

theorem exp_le_line {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : exp z ≤ 1 + 2*z := by
  have h := (abs_le.1 (abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg h0]))).2
  nlinarith

/-- **Steering.** -/
theorem steer {X St : Type} [Fintype X] {β : ℝ} (β0 : 0 < β) (g : ℕ → X → ℝ) (C : St → X → ℝ) (inv : ℕ → St → Prop)
    {s₀ : St} (h₀ : inv 0 s₀) (hC : ∀ x, C s₀ x = 0) {T : ℕ}
    (step : ∀ i < T, ∀ s, inv i s → (∀ x, C s x ≤ β * log (Fintype.card X) + 2 * ∑ j ∈ range i, g j x) →
      ∃ (A : Type) (_ : Fintype A) (P : Law A) (nxt : A → St),
        (∀ a, P.mass a ≠ 0 → inv (i+1) (nxt a) ∧ ∀ x, C s x ≤ C (nxt a) x ∧ C (nxt a) x ≤ C s x + β) ∧
        ∀ x, mean P (fun a => C (nxt a) x - C s x) ≤ g i x) :
    ∃ s, inv T s ∧ ∀ x, C s x ≤ β * log (Fintype.card X) + 2 * ∑ j ∈ range T, g j x := by
  let Φ : ℕ → St → ℝ := fun i s => ∑ x, exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β)
  have low {i s} (h : Φ i s ≤ Fintype.card X) (x : X) : C s x ≤ β * log (Fintype.card X) + 2 * ∑ j ∈ range i, g j x := by
    have h1 : exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β) ≤ Fintype.card X :=
      (single_le_sum (f:=fun x => exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β)) (fun x _ => (exp_pos _).le) (mem_univ x)).trans h
    have h2 := (le_log_iff_exp_le ((exp_pos _).trans_le h1)).2 h1
    rw [div_le_iff₀ β0] at h2
    linarith
  suffices h : ∀ i ≤ T, ∃ s, inv i s ∧ Φ i s ≤ Fintype.card X by
    obtain ⟨s, h1, h2⟩ := h T le_rfl
    exact ⟨s, h1, low h2⟩
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨s₀, h₀, le_of_eq ?_⟩
    simp [Φ, hC]
  | succ i ih =>
    intro hi
    obtain ⟨s, hs, hΦ⟩ := ih (by omega)
    obtain ⟨A, _, P, nxt, h1, h2⟩ := step i (by omega) s hs (low hΦ)
    obtain ⟨a, ha, h3⟩ := exists_le_mean P fun a => Φ (i+1) (nxt a)
    refine ⟨nxt a, (h1 a ha).1, h3.trans (le_trans ?_ hΦ)⟩
    have h4 : mean P (fun a => Φ (i+1) (nxt a)) = ∑ x, mean P fun a => exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β) := by
      exact mean_sum P fun a x => exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β)
    rw [h4]
    refine sum_le_sum fun x _ => ?_
    let K := exp ((C s x - 2 * ∑ j ∈ range i, g j x) / β) * exp (-(2 * g i x / β))
    have h5 : mean P (fun a => exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β)) ≤
        mean P (fun a => K * (1 + 2 / β * (C (nxt a) x - C s x))) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : P.mass a = 0
      · rw [ha, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (P.pos a)
        obtain ⟨h6, h7⟩ := (h1 a ha).2 x
        have h8 : exp ((C (nxt a) x - 2 * ∑ j ∈ range (i+1), g j x) / β) = K * exp ((C (nxt a) x - C s x) / β) := by
          simp only [K, ← exp_add]
          congr 1
          rw [sum_range_succ]
          field_simp
          ring
        dsimp only
        rw [h8]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos (exp_pos _) (exp_pos _)).le
        have h9 := exp_le_line (div_nonneg (sub_nonneg.2 h6) β0.le) ((div_le_one β0).2 (by linarith))
        refine h9.trans (le_of_eq ?_)
        ring
    refine h5.trans ?_
    rw [RandomTree.Colour.mul, RandomTree.Colour.add, constant, RandomTree.Colour.mul]
    have h6 : 1 + 2 / β * mean P (fun a => C (nxt a) x - C s x) ≤ exp (2 * g i x / β) := by
      have h7 := mul_le_mul_of_nonneg_left (h2 x) (div_pos two_pos β0).le
      have h8 := add_one_le_exp (2 * g i x / β)
      have h9 : 2 / β * g i x = 2 * g i x / β := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left h6 (mul_pos (exp_pos _) (exp_pos _)).le).trans (le_of_eq ?_)
    show _ * _ * _ = _
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end LargeTrees.Rows

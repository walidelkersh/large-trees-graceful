import LargeTrees.Rows.PathLoads

/-!
# Weights of absorbers

An absorber is given by a length `d₀`, a copy `a`, a path from the terminal label to `x₀ d₀` and a path from `x₂ a` to `w a d₀`.
`fw` is its weight without any restriction. The three lemmas `fw_*` bound sums of `fw` against a function of `(d₀, a)`,
of the first path, or of `a` and the second path.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m l : ℕ} {u : C → Fin (m+1)} {K₀ K₁ : ℕ → Fin (m+1) → C → ℝ} {ϑ : C → ℝ} {b N : ℝ}
  {W : Finset (Fin (m+1))}

/-- Weight of the path `e` if it goes from `s` to `t`. -/
def pth (u : C → Fin (m+1)) (K : ℕ → Fin (m+1) → C → ℝ) (s t : Fin (m+1)) {l : ℕ} (e : Fin l → C) : ℝ :=
  if lab u s e l = t then wtp u K s e else 0

omit [Fintype C] in
theorem pth_nonneg {K : ℕ → Fin (m+1) → C → ℝ} (hK : ∀ j x c, 0 ≤ K j x c) (s t : Fin (m+1)) (e : Fin l → C) : 0 ≤ pth u K s t e := by
  unfold pth; split; exact wtp_nonneg hK s e; exact le_rfl

/-- Choices for one absorber. -/
abbrev Cho (C : Type) (m l : ℕ) := Fin (m+1) × C × (Fin l → C) × (Fin l → C)

/-- Weight of a choice: terminal label `y`, outer label `x₀ d₀`, inner labels `w a d₀` and `x₂ a`. -/
def fw (u : C → Fin (m+1)) (K₀ K₁ : ℕ → Fin (m+1) → C → ℝ) (ϑ : C → ℝ) (N : ℝ) (W : Finset (Fin (m+1))) (y : Fin (m+1))
    (x₀ : Fin (m+1) → Fin (m+1)) (w : C → Fin (m+1) → Fin (m+1)) (x₂ : C → Fin (m+1)) (x : Cho C m l) : ℝ :=
  if x.1 ∈ W then N * (ϑ x.2.1 * (pth u K₀ y (x₀ x.1) x.2.2.1 * pth u K₁ (x₂ x.2.1) (w x.2.1 x.1) x.2.2.2)) else 0

variable {y : Fin (m+1)} {x₀ : Fin (m+1) → Fin (m+1)} {w : C → Fin (m+1) → Fin (m+1)} {x₂ : C → Fin (m+1)}

theorem sum_fw (f : Cho C m l → ℝ) : ∑ x, fw u K₀ K₁ ϑ N W y x₀ w x₂ x * f x =
    ∑ d ∈ W, ∑ a, ∑ e : Fin l → C, ∑ e' : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * f (d, a, e, e') := by
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ W) fun d _ hd => ?_]
  · refine sum_congr rfl fun d hd => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
    unfold fw
    rw [if_pos hd]
  · refine sum_eq_zero fun x _ => ?_
    unfold fw
    rw [if_neg hd, zero_mul]

omit [Fintype C] in
/-- A path with a given end among an injective family of ends. -/
theorem sum_pth_ends {K : ℕ → Fin (m+1) → C → ℝ} (hK : ∀ j x c, 0 ≤ K j x c) (s : Fin (m+1)) (e : Fin l → C)
    {f : Fin (m+1) → Fin (m+1)} (hf : Set.InjOn f W) : ∑ d ∈ W, pth u K s (f d) e ≤ wtp u K s e := by
  unfold pth
  by_cases h : ∃ d ∈ W, lab u s e l = f d
  · obtain ⟨d, hd, h1⟩ := h
    rw [sum_eq_single d (fun d' hd' hne => if_neg fun h2 => hne (hf hd' hd (h2.symm.trans h1))) (fun h2 => absurd hd h2)]
    exact (if_pos h1).le
  · rw [sum_eq_zero fun d hd => if_neg fun h2 => h ⟨d, hd, h2⟩]
    exact wtp_nonneg hK s e

variable (h₀ : ∀ j x c, 0 ≤ K₀ j x c) (h₁ : ∀ j x c, 0 ≤ K₁ j x c) (hϑ : ∀ a, 0 ≤ ϑ a) (hN : 0 ≤ N)
  (hb₀ : ∀ s t, flow u K₀ (dl s) l t ≤ b) (hb₁ : ∀ s t, flow u K₁ (dl s) l t ≤ b)
include h₀ h₁ hϑ hN hb₀ hb₁

omit [Fintype C] hb₀ hb₁ in
theorem fw_nonneg (x : Cho C m l) : 0 ≤ fw u K₀ K₁ ϑ N W y x₀ w x₂ x := by
  unfold fw
  split
  · exact mul_nonneg hN (mul_nonneg (hϑ _) (mul_nonneg (pth_nonneg h₀ _ _ _) (pth_nonneg h₁ _ _ _)))
  · exact le_rfl

omit h₀ h₁ hϑ hN hb₁ in
theorem sum_pth₀ (s t : Fin (m+1)) : ∑ e : Fin l → C, pth u K₀ s t e ≤ b := (path_sum K₀ s l t).le.trans (hb₀ s t)

omit h₀ h₁ hϑ hN hb₀ in
theorem sum_pth₁ (s t : Fin (m+1)) : ∑ e : Fin l → C, pth u K₁ s t e ≤ b := (path_sum K₁ s l t).le.trans (hb₁ s t)

omit h₁ hϑ hN hb₁ in
theorem b_nonneg : 0 ≤ b := (sum_nonneg fun e _ => pth_nonneg h₀ 0 0 e).trans (sum_pth₀ hb₀ 0 0)

/-- Sums against a function of the outer choices. -/
theorem fw_outer {φ : Fin (m+1) → C → ℝ} (hφ : ∀ d a, 0 ≤ φ d a) :
    ∑ x : Cho C m l, fw u K₀ K₁ ϑ N W y x₀ w x₂ x * φ x.1 x.2.1 ≤ N * b * b * ∑ d ∈ W, ∑ a, ϑ a * φ d a := by
  have hb := b_nonneg (u:=u) (l:=l) h₀ hb₀
  rw [sum_fw, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h2 : ∑ e : Fin l → C, ∑ e' : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * φ d a =
      N * (ϑ a * φ d a) * ((∑ e : Fin l → C, pth u K₀ y (x₀ d) e) * ∑ e' : Fin l → C, pth u K₁ (x₂ a) (w a d) e') := by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e' _ => by ring
  simp only
  rw [h2]
  have h3 := mul_le_mul (sum_pth₀ (l:=l) hb₀ y (x₀ d)) (sum_pth₁ (l:=l) hb₁ (x₂ a) (w a d))
    (sum_nonneg fun e _ => pth_nonneg h₁ _ _ e) hb
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hN (mul_nonneg (hϑ a) (hφ d a)))).trans (le_of_eq ?_)
  ring

omit h₁ in
/-- Sums against a function of the first path. -/
theorem fw_first (hx : Set.InjOn x₀ W) {ψ : (Fin l → C) → ℝ} (hψ : ∀ e, 0 ≤ ψ e) (h1 : ∑ a, ϑ a ≤ 1) :
    ∑ x : Cho C m l, fw u K₀ K₁ ϑ N W y x₀ w x₂ x * ψ x.2.2.1 ≤ N * b * ∑ e, wtp u K₀ y e * ψ e := by
  have hb := b_nonneg (u:=u) (l:=l) h₀ hb₀
  rw [sum_fw]
  have h2 (d a) : ∑ e : Fin l → C, ∑ e' : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * ψ e ≤
      ϑ a * (N * b * ∑ e, pth u K₀ y (x₀ d) e * ψ e) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h3 : ∑ e' : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * ψ e =
        N * ϑ a * (pth u K₀ y (x₀ d) e * ψ e) * ∑ e' : Fin l → C, pth u K₁ (x₂ a) (w a d) e' := by
      rw [mul_sum]; exact sum_congr rfl fun e' _ => by ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_left (sum_pth₁ (l:=l) hb₁ _ _)
      (mul_nonneg (mul_nonneg hN (hϑ a)) (mul_nonneg (pth_nonneg h₀ _ _ _) (hψ e)))).trans (le_of_eq ?_)
    ring
  simp only
  calc _ ≤ ∑ d ∈ W, ∑ a, ϑ a * (N * b * ∑ e, pth u K₀ y (x₀ d) e * ψ e) := sum_le_sum fun d _ => sum_le_sum fun a _ => h2 d a
    _ ≤ ∑ d ∈ W, 1 * (N * b * ∑ e, pth u K₀ y (x₀ d) e * ψ e) := sum_le_sum fun d _ => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hN hb) (sum_nonneg fun e _ => mul_nonneg (pth_nonneg h₀ _ _ _) (hψ e)))
    _ = N * b * ∑ e, (∑ d ∈ W, pth u K₀ y (x₀ d) e) * ψ e := by
        simp only [one_mul]
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun e _ => by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (sum_pth_ends h₀ y e hx) (hψ e)) (mul_nonneg hN hb)

omit hb₁ in
/-- Sums against a function of the second path. -/
theorem fw_second (hw : ∀ a, ϑ a ≠ 0 → Set.InjOn (w a) W) {ψ : C → (Fin l → C) → ℝ} (hψ : ∀ a e, 0 ≤ ψ a e) :
    ∑ x : Cho C m l, fw u K₀ K₁ ϑ N W y x₀ w x₂ x * ψ x.2.1 x.2.2.2 ≤ N * b * ∑ a, ϑ a * ∑ e, wtp u K₁ (x₂ a) e * ψ a e := by
  have hb := b_nonneg (u:=u) (l:=l) h₀ hb₀
  rw [sum_fw]
  have h2 (d a) : ∑ e : Fin l → C, ∑ e' : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * ψ a e' ≤
      N * b * (ϑ a * ∑ e', pth u K₁ (x₂ a) (w a d) e' * ψ a e') := by
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun e' _ => ?_
    have h3 : ∑ e : Fin l → C, N * (ϑ a * (pth u K₀ y (x₀ d) e * pth u K₁ (x₂ a) (w a d) e')) * ψ a e' =
        N * ϑ a * (pth u K₁ (x₂ a) (w a d) e' * ψ a e') * ∑ e : Fin l → C, pth u K₀ y (x₀ d) e := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_left (sum_pth₀ (l:=l) hb₀ _ _)
      (mul_nonneg (mul_nonneg hN (hϑ a)) (mul_nonneg (pth_nonneg h₁ _ _ _) (hψ a e')))).trans (le_of_eq ?_)
    ring
  simp only
  calc _ ≤ ∑ d ∈ W, ∑ a, N * b * (ϑ a * ∑ e', pth u K₁ (x₂ a) (w a d) e' * ψ a e') := sum_le_sum fun d _ => sum_le_sum fun a _ => h2 d a
    _ = N * b * ∑ a, ϑ a * ∑ e', (∑ d ∈ W, pth u K₁ (x₂ a) (w a d) e') * ψ a e' := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← mul_sum, sum_comm]
        congr 2
        exact sum_congr rfl fun e _ => by rw [sum_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (mul_nonneg hN hb)
        by_cases ha : ϑ a = 0
        · rw [ha, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (sum_pth_ends h₁ _ e (hw a ha)) (hψ a e)) (hϑ a)

end LargeTrees.Rows

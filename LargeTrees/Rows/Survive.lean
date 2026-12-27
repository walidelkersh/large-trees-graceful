import LargeTrees.Rows.NearPaths

/-!
# Paths survive the colours
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ : ℝ}

/-- Weight of a boxed path along the targets `f`. -/
def bw (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (r : ℕ) {l : ℕ} (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) : ℝ :=
  pw u (ker θ G u (bx m (ez f) (rr l r))) (f 0) (f (Fin.last l)) e

/-- Separated targets with ends of equal parity. -/
def Tg (X : Finset ℤ) (lo hi Δ : ℤ) {l : ℕ} (f : Fin (l+1) → Fin (m+1)) : Prop :=
  Spaced (fun i => (ez f i : ℤ)) X lo hi Δ l ∧ (f 0).val % 2 = (f (Fin.last l)).val % 2

theorem ez_zero {l : ℕ} (f : Fin (l+1) → Fin (m+1)) : ez f 0 = (f 0).val := dif_pos (by omega)
theorem ez_last {l : ℕ} (f : Fin (l+1) → Fin (m+1)) : ez f l = (f (Fin.last l)).val := dif_pos (by omega)

variable {𝒜 : Type} [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) {lo hi Δ : ℤ} {α : ℝ}

theorem survive_mean (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) {f : Fin (l+1) → Fin (m+1)}
    (hf : Tg {0} lo hi Δ f) (hΔ : 8 * ((l * r : ℕ) : ℤ) < Δ) (hlo : (m : ℤ) < 3 * (lo - 2 * (l*r : ℕ)))
    (hhi : hi + 2 * (l*r : ℕ) < 2 * (lo - 2 * (l*r : ℕ))) (hm : 10 * (hi + 2 * (l*r : ℕ)) ≤ 7 * m) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hα : ∀ v : Nm m, v.1 ≠ 0 → 1 ≤ v.2.val → 10 * v.2.val ≤ 7 * m → α ≤ pr P sel v) :
    (∀ e : Fin l → C, bw u θ (fun j => G (i+j)) r f e ≠ 0 → Apart (pat u (f 0) e)) ∧
      α^(2*l) * c₀ ≤ avg (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) (pr P sel) := by
  have hcl {e : Fin l → C} (he : bw u θ (fun j => G (i+j)) r f e ≠ 0) := clean he (ez_zero f).symm.symm (ez_last f) hf.1 hΔ
  have hok {e : Fin l → C} (he : bw u θ (fun j => G (i+j)) r f e ≠ 0) (j : Fin l) := ((pw_ne he).2 j).1
  refine ⟨fun e he => (hcl he).apart (hok he) hlo hhi, ?_⟩
  have hK (j x c) : 0 ≤ ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c := ker_nonneg h.nn j x c
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hs : c₀ ≤ ∑ e : Fin l → C, bw u θ (fun j => G (i+j)) r f e := by
    unfold bw
    rw [sum_pw]
    have h2 := h.low i hi' (ez f) (by rw [ez_zero, ez_last]; exact hf.2) (fun k hk1 hk2 => by
      have := hf.1.mem k hk1 hk2
      simp only at this
      constructor <;> omega) (f 0) (f (Fin.last l)) (ez_zero f) (ez_last f)
    have h3 := mul_le_mul_of_nonneg_left h2 hN.le
    rwa [mul_div_cancel₀ _ hN.ne'] at h3
  refine (mul_le_mul_of_nonneg_left hs (pow_nonneg h0 _)).trans ?_
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases he : bw u θ (fun j => G (i+j)) r f e = 0
  · rw [he, mul_zero, zero_mul]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pw_nonneg hK _ _ e)
  calc α^(2*l) ≤ α^(pat u (f 0) e).card := pow_le_pow_of_le_one h0 h1 (card_pat _ e)
    _ = ∏ v ∈ pat u (f 0) e, α := by rw [prod_const]
    _ ≤ _ := prod_le_prod (fun _ _ => h0) fun v hv => ?_
  have hc := hcl he
  rcases mem_union.1 hv with hv | hv
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    have h2 := hc.mem j (mem_filter.1 hj).2 j.2
    exact hα _ (show (1 : Fin 3) ≠ 0 by decide) (by simp only; omega) (by simp only; omega)
  · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
    refine hα _ (show (2 : Fin 3) ≠ 0 by decide) (hc.pos j (mem_singleton_self _)) ?_
    have h2 : 2 * ((dst (lab u (f 0) e j) (u (e j))).val : ℤ) = |((lab u (f 0) e (j+1)).val : ℤ) - (lab u (f 0) e j).val| :=
      two_dst _ j.2 e (hok he j)
    have a1 := (lab u (f 0) e j).2
    have a2 := (lab u (f 0) e (j+1)).2
    simp only
    rcases abs_cases (((lab u (f 0) e (j+1)).val : ℤ) - (lab u (f 0) e j).val) with ⟨h8, _⟩ | ⟨h8, _⟩ <;> rw [h8] at h2 <;> omega

/-- **Paths survive the colours**, for all targets at once. -/
theorem survive (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hl1 : 1 ≤ l) (hε : 0 < ε)
    (hΔ : 8 * ((l * r : ℕ) : ℤ) < Δ) (hlo : (m : ℤ) < 3 * (lo - 2 * (l*r : ℕ)))
    (hhi : hi + 2 * (l*r : ℕ) < 2 * (lo - 2 * (l*r : ℕ))) (hm : 10 * (hi + 2 * (l*r : ℕ)) ≤ 7 * m) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hα : ∀ v : Nm m, v.1 ≠ 0 → 1 ≤ v.2.val → 10 * v.2.val ≤ 7 * m → α ≤ pr P sel v) {η : ℝ} (hη : 0 ≤ η) :
    prob (product P) (fun y => ¬ ∀ f : Fin (l+1) → Fin (m+1), Tg {0} lo hi Δ f →
      α^(2*l) * c₀ - η ≤ val (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) (drawn sel y)) ≤
      ((m+1 : ℕ) : ℝ)^(l+1) * (2 * exp (-(η^2 / (6*(l*(9*ε))*(2*l : ℕ)*3)))) := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl1
  let b (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) : ℝ := if Tg {0} lo hi Δ f then bw u θ (fun j => G (i+j)) r f e else 0
  have hK (f : Fin (l+1) → Fin (m+1)) (j x c) : 0 ≤ ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c := ker_nonneg h.nn j x c
  have hK' (f : Fin (l+1) → Fin (m+1)) (j x c) : ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c ≤
    if c ∈ G (i+j) then θ c else 0 := ker_le h.nn j x c
  have hb (f e) : 0 ≤ b f e := by simp only [b]; split; exact pw_nonneg (hK f) _ _ e; exact le_rfl
  have hb' (f) (hf : Tg {0} lo hi Δ f) : b f = bw u θ (fun j => G (i+j)) r f := funext fun e => if_pos hf
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have key := typical_sq P sel (fun (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) => pat u (f 0) e) b (ρ:=l*(9*ε)) (D:=3) (K:=2*l)
    (by positivity) (by norm_num) (by omega) hb (fun f e he => by
      have hf : Tg {0} lo hi Δ f := Classical.byContradiction fun hf => he (if_neg hf)
      rw [hb' f hf] at he
      exact (survive_mean P sel h hi' hf hΔ hlo hhi hm h0 h1 hα).1 e he) (fun f e => card_pat _ e) (fun f => by
      by_cases hf : Tg {0} lo hi Δ f
      · rw [hb' f hf]
        unfold bw
        rw [sum_pw]
        have h2 := mul_le_mul_of_nonneg_left (h.spread (hK f) (hK' f) hi' (by omega) (f 0) (f (Fin.last l))) hN.le
        rwa [mul_div_cancel₀ _ hN.ne'] at h2
      · rw [sum_eq_zero fun e _ => if_neg hf]; norm_num) (fun f v => by
      by_cases hf : Tg {0} lo hi Δ f
      · rw [hb' f hf]
        exact h.infl_le (hK f) (hK' f) hi' hl hl1 _ _ v
      · unfold infl
        rw [sum_eq_zero fun e _ => by rw [show b f e = 0 from if_neg hf, ite_self]]
        positivity) hη
  refine le_trans ?_ (key.trans (le_of_eq ?_))
  · simp only [Place.prob_eq]
    refine mono _ fun y => ?_
    split
    next h2 =>
      rw [if_pos fun h3 => h2 fun f hf => ?_]
      have h4 := (abs_le.1 (h3 f)).1
      rw [hb' f hf] at h4
      have h5 := (survive_mean P sel h hi' hf hΔ hlo hhi hm h0 h1 hα).2
      linarith
    next => split <;> norm_num
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

end LargeTrees.Rows

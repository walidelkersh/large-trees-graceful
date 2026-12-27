import LargeTrees.Rows.Available
import LargeTrees.Rows.GadgetWeight

/-!
# Every job has many allowed absorbers
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ c₁ c₂ τ : ℝ}
  {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}

/-- Unrestricted kernel of the groups from `i` on. -/
abbrev fk (θ : C → ℝ) (G : ℕ → Finset C) (u : C → Fin (m+1)) (i : ℕ) : ℕ → Fin (m+1) → C → ℝ := ker θ (fun j => G (i+j)) u (allb m)

omit [Fintype C] in
theorem bw_le (hθ : ∀ c, 0 ≤ θ c) (i : ℕ) (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) :
    bw u θ (fun j => G (i+j)) r f e ≤ ((m+1 : ℕ) : ℝ) * pth u (fk θ G u i) (f 0) (f (Fin.last l)) e := by
  unfold bw pw pth
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  split
  · refine prod_le_prod (fun j _ => ?_) fun j _ => ?_
    · split; exact ker_nonneg hθ _ _ _; exact le_rfl
    · split; exact ker_full hθ _ _ _; exact le_rfl
  · exact le_rfl

/-- Weight of the allowed paths along the targets `f`. -/
theorem Centres.path_lower {As : Finset (Nm m)} (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hτ : 0 ≤ τ)
    (hY : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ As Y) (hAY : Y ⊆ As) (hT : ∀ x, ((1 : Fin 3), x) ∈ Y \ X → StepTest u θ G L X Uc τ x)
    (hc : c₂ + l * (6*τ) ≤ c₁) {s t : Fin (m+1)} {f : Fin (l+1) → Fin (m+1)} (hs : f 0 = s) (ht : f (Fin.last l) = t)
    (hf : Tg {0} lo hi Δ f) (hsY : ((1 : Fin 3), s) ∈ Y \ X) (htY : ((1 : Fin 3), t) ∈ Y \ X) :
    c₂ / ((m+1 : ℕ) : ℝ) ≤ ∑ e : Fin l → C, if bw u θ (fun j => G (i+j)) r f e ≠ 0 ∧ Use u Y X Uc s e then pth u (fk θ G u i) s t e else 0 := by
  subst hs ht
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have h1 := h.available hi' hl hτ hY hAY hT hf hsY htY
  rw [div_le_iff₀ hN, sum_mul]
  refine (show c₂ ≤ c₁ - l * (6*τ) by linarith).trans (h1.trans (sum_le_sum fun e _ => ?_))
  by_cases h2 : Use u Y X Uc (f 0) e
  · by_cases h3 : bw u θ (fun j => G (i+j)) r f e = 0
    · rw [if_pos h2, h3, if_neg fun h4 => h4.1 rfl, zero_mul]
    · rw [if_pos h2, if_pos ⟨h3, h2⟩, mul_comm]
      exact bw_le h.nn i f e
  · rw [if_neg h2, if_neg fun h4 => h2 h4.2, zero_mul]

/-- Allowed outer choices of a job, and allowed paths for each of them. -/
theorem sum_allowed {K₀ K₁ : ℕ → Fin (m+1) → C → ℝ} {ϑ : C → ℝ} {W : Finset (Fin (m+1))} {y : Fin (m+1)} {x₀ : Fin (m+1) → Fin (m+1)}
    {w : C → Fin (m+1) → Fin (m+1)} {x₂ : C → Fin (m+1)} (hϑ : ∀ a, 0 ≤ ϑ a)
    {D : Finset (Fin (m+1))} (hD : D ⊆ W) {A : Fin (m+1) → C → Prop} {E E' : Fin (m+1) → C → (Fin l → C) → Prop} {cd ca : ℝ}
    (hcd : cd * ((m+1 : ℕ) : ℝ) ≤ D.card) (hca : ∀ d ∈ D, ca ≤ ∑ a, if A d a then ϑ a else 0) (hca0 : 0 ≤ ca) (hc₂ : 0 ≤ c₂)
    (hE : ∀ d ∈ D, ∀ a, A d a → ϑ a ≠ 0 → c₂ / ((m+1 : ℕ) : ℝ) ≤ ∑ e, if E d a e then pth u K₀ y (x₀ d) e else 0)
    (hE' : ∀ d ∈ D, ∀ a, A d a → ϑ a ≠ 0 → c₂ / ((m+1 : ℕ) : ℝ) ≤ ∑ e, if E' d a e then pth u K₁ (x₂ a) (w a d) e else 0) :
    cd * ca * c₂^2 ≤ ∑ x : Cho C m l, if x.1 ∈ D ∧ A x.1 x.2.1 ∧ E x.1 x.2.1 x.2.2.1 ∧ E' x.1 x.2.1 x.2.2.2 then
      fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W y x₀ w x₂ x else 0 := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have h1 : ∑ x : Cho C m l, (if x.1 ∈ D ∧ A x.1 x.2.1 ∧ E x.1 x.2.1 x.2.2.1 ∧ E' x.1 x.2.1 x.2.2.2 then
      fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W y x₀ w x₂ x else 0) = ∑ d ∈ D, ∑ a, (if A d a then ((m+1 : ℕ) : ℝ) * (ϑ a *
        ((∑ e, if E d a e then pth u K₀ y (x₀ d) e else 0) * ∑ e, if E' d a e then pth u K₁ (x₂ a) (w a d) e else 0)) else 0) := by
    rw [Fintype.sum_prod_type, ← sum_subset (subset_univ D) fun d _ hd => sum_eq_zero fun x _ => if_neg fun h => hd h.1]
    refine sum_congr rfl fun d hd => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : A d a
    · rw [if_pos ha, Fintype.sum_prod_type, sum_mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun e' _ => ?_
      unfold fw
      simp only [hd, hD hd, ha, true_and, if_true]
      by_cases h2 : E d a e <;> by_cases h3 : E' d a e' <;> simp [h2, h3]
    · rw [if_neg ha]
      exact sum_eq_zero fun x _ => if_neg fun h => ha h.2.1
  rw [h1]
  have hc : 0 ≤ c₂ / ((m+1 : ℕ) : ℝ) := by positivity
  calc cd * ca * c₂^2 = (cd * ((m+1 : ℕ) : ℝ)) * (ca * (((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ))))) := by field_simp; ring
    _ ≤ D.card * (ca * (((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ))))) := mul_le_mul_of_nonneg_right hcd (by positivity)
    _ = ∑ d ∈ D, ca * (((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ)))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun d hd => ?_
  refine (mul_le_mul_of_nonneg_right (hca d hd) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : A d a
  · rw [if_pos ha, if_pos ha]
    by_cases h0 : ϑ a = 0
    · rw [h0]; simp
    · have h2 := mul_le_mul (hE d hd a ha h0) (hE' d hd a ha h0) hc (hc.trans (hE d hd a ha h0))
      calc _ = ((m+1 : ℕ) : ℝ) * (ϑ a * (c₂ / ((m+1 : ℕ) : ℝ) * (c₂ / ((m+1 : ℕ) : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hϑ a)) hN.le
  · rw [if_neg ha, if_neg ha, zero_mul]

theorem Keeps.mono {G' : ℕ → Finset C} {As Y' : Finset (Nm m)} (hθ : ∀ c, 0 ≤ θ c) (h : Keeps u θ G' l r lo hi Δ c₁ As Y) (hY : Y ⊆ Y') :
    Keeps u θ G' l r lo hi Δ c₁ As Y' := fun f hf h1 h2 => (h f hf h1 h2).trans (sum_le_sum fun e _ => by
  have h0 : 0 ≤ bw u θ G' r f e := pw_nonneg (ker_nonneg hθ) _ _ e
  by_cases h1 : pat u (f 0) e ⊆ Y
  · rw [if_pos h1, if_pos (h1.trans hY)]
  · rw [if_neg h1]; split; exact h0; exact le_rfl)

theorem StepTest.mono {X' : Finset (Nm m)} (hθ : ∀ c, 0 ≤ θ c) {x : Fin (m+1)} (h : StepTest u θ G L X Uc τ x) (hX : X' ⊆ X) :
    StepTest u θ G L X' Uc τ x := fun j hj => (sum_le_sum fun c _ => by
  by_cases h1 : c ∈ G j ∧ ok x (u c) ∧ Stop u (fun y => ((1 : Fin 3), y) ∉ X') (fun d => ((2 : Fin 3), d) ∉ X') Uc x c
  · have h2 : c ∈ G j ∧ ok x (u c) ∧ Stop u (fun y => ((1 : Fin 3), y) ∉ X) (fun d => ((2 : Fin 3), d) ∉ X) Uc x c := by
      refine ⟨h1.1, h1.2.1, ?_⟩
      rcases h1.2.2 with h3 | h3 | h3
      · exact .inl fun h4 => h3 fun h5 => h4 (hX h5)
      · exact .inr (.inl fun h4 => h3 fun h5 => h4 (hX h5))
      · exact .inr (.inr h3)
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]; split; exact hθ c; exact le_rfl).trans (h j hj)

/-- `path_lower` from a label that is itself not available but passes the one-step test. -/
theorem Centres.path_lower' {As : Finset (Nm m)} {s : Fin (m+1)} (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hτ : 0 ≤ τ)
    (hY : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ As Y) (hAY : Y ⊆ As) (hAs : ((1 : Fin 3), s) ∈ As) (hT : ∀ x, ((1 : Fin 3), x) ∈ Y \ X → StepTest u θ G L X Uc τ x)
    (hc : c₂ + l * (6*τ) ≤ c₁) {t : Fin (m+1)} {f : Fin (l+1) → Fin (m+1)} (hs : f 0 = s) (ht : f (Fin.last l) = t)
    (hf : Tg {0} lo hi Δ f) (hsT : StepTest u θ G L X Uc τ s) (htY : ((1 : Fin 3), t) ∈ Y \ X) :
    c₂ / ((m+1 : ℕ) : ℝ) ≤ ∑ e : Fin l → C, if bw u θ (fun j => G (i+j)) r f e ≠ 0 ∧
      Use u (insert ((1 : Fin 3), s) Y) (X.erase ((1 : Fin 3), s)) Uc s e then pth u (fk θ G u i) s t e else 0 := by
  have hsub : X.erase ((1 : Fin 3), s) ⊆ X := erase_subset _ _
  refine h.path_lower hi' hl hτ (hY.mono h.nn (subset_insert _ _)) (insert_subset hAs hAY) (fun x hx => ?_) hc hs ht hf
    (mem_sdiff.2 ⟨mem_insert_self _ _, fun h1 => (mem_erase.1 h1).1 rfl⟩)
    (mem_sdiff.2 ⟨mem_insert_of_mem (mem_sdiff.1 htY).1, fun h1 => (mem_sdiff.1 htY).2 (hsub h1)⟩)
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
  by_cases h3 : x = s
  · rw [h3]; exact hsT.mono h.nn hsub
  · have h4 : ((1 : Fin 3), x) ≠ (1, s) := fun h5 => h3 (Prod.ext_iff.1 h5).2
    exact (hT x (mem_sdiff.2 ⟨(mem_insert.1 h1).resolve_left h4, fun h5 => h2 (mem_erase.2 ⟨h4, h5⟩)⟩)).mono h.nn hsub

end LargeTrees.Rows

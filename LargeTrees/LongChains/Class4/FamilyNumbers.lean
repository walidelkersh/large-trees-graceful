import LargeTrees.LongChains.Class4.Windows
import LargeTrees.LongChains.Colouring.AllFamilies

/-!
# Class 4: `FamNum` for the chosen scales
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}

theorem qT_half {U j₀ : ℕ} {ϑ₁ ϑ₀ : ℝ} (h1 : 0 ≤ ϑ₁) (h0 : 0 ≤ ϑ₀) (d1 : 2 ≤ ϑ₁*U) (d0 : 2 ≤ ϑ₀*(2^j₀*U : ℕ)) (j : ℕ) : tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ) ≤ 2*qT U j₀ ϑ₁ ϑ₀ j := by
  have h2 : tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ) < qT U j₀ ϑ₁ ϑ₀ j + 1 := Nat.lt_floor_add_one _
  have h3 : 2 ≤ tier j₀ ϑ₁ ϑ₀ j * ((2^j*U : ℕ) : ℝ) := by
    unfold tier; split_ifs with h
    · exact d1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_mul_of_pos_left U (Nat.two_pow_pos j)) h1)
    · exact d0.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast pwm (not_lt.1 h)) h0)
  linarith only [h2, h3]

omit [DecidableEq J₀] [DecidableEq St] in
/-- **`FamNum` for the two tiers.** -/
theorem fam_ok4 {ne re n r u b I σ q L U mJ j₀ s₁ Nb Ne Nl : ℕ} {k₁ k₂ ϑ₁ ϑ₀ ce pe c p₀ : ℝ} {P₀ P₁ : Law (Fin (20*(u*b)))}
    (ne1 : 1 ≤ ne) (nn : ne ≤ n) (rr : re ≤ r) (cc : ce ≤ c) (pp : p₀ ≤ pe) (re1 : 128 + 16*s₁ ≤ re) (ce1 : 1 ≤ ce) (m0 : ∀ x, P₀.mass x ≤ 1/b) (m1 : ∀ x, P₁.mass x ≤ 1/b)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (cR : (Fintype.card R : ℝ) ≤ r*b) (cu : 160*u ≤ r) (cS : 10*(2*2^L)^Fintype.card St ≤ c) (cQ : Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1)))) ≤ r)
    (k12 : k₁ ≤ k₂) (k2 : k₂ ≤ 3/8) (t0 : 0 ≤ ϑ₀) (t01 : ϑ₀ ≤ ϑ₁) (σU : σ ≤ s₁*U) (d1 : 2 ≤ ϑ₁*U) (d0 : 2 ≤ ϑ₀*(2^j₀*U : ℕ)) (c1 : 2 ≤ ce*ϑ₁) (c0 : 2 ≤ c*ϑ₀) (N1 : Ne ≤ ne) (N2 : Nl ≤ n) (N3 : Nb ≤ n) :
    FamNum Z pathB.bun ne re n r u b I σ q L U 2 mJ j₀ s₁ Nb (nwT (j₀+4) Ne Nl) (qT U j₀ ϑ₁ ϑ₀) (fun j => 2*tier (j₀+4) k₁ k₂ j) (tier j₀ pe p₀) ce pe c p₀ P₀ P₁ := by
  have t1 := t0.trans t01
  have c00 : 0 ≤ c := (zero_le_one.trans ce1).trans cc
  have k3 : ∀ j, 2*(2*tier (j₀+4) k₁ k₂ j) ≤ 2 := fun j => by
    have : tier (j₀+4) k₁ k₂ j ≤ 3/8 := by unfold tier; split_ifs; exacts [k12.trans k2, k2]
    linarith only [this]
  have re2 : (2:ℝ) ≤ re := by exact_mod_cast (by omega : 2 ≤ re)
  have hf := qT_half (U := U) (j₀ := j₀) t1 t0 d1 d0
  refine ⟨ne1, nn, rr, cc, pp, by omega, ce1, m0, m1, hinj, cR, cu, cS, cQ, fun j _ => (k3 j).trans re2, fun j => (k3 j).trans (re2.trans (by exact_mod_cast rr)), σU, by omega, ?_, fun j hj => ?_, fun j => ?_, fun j hj => (tier_lt hj).ge, fun j => by unfold tier; split_ifs; exacts [pp, le_rfl], fun j hj => ?_, fun j => ?_, N3⟩
  · show Fintype.card (Option Bool) + Fintype.card Bool ≤ re
    simp only [Fintype.card_option, Fintype.card_bool]; omega
  · have h1 := hf j
    rw [tier_lt hj] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans ce1)
    have h3 := mul_le_mul_of_nonneg_right c1 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    linarith only [h2, h3]
  · have h1 := (mul_le_mul_of_nonneg_right (show ϑ₀ ≤ tier j₀ ϑ₁ ϑ₀ j by unfold tier; split_ifs; exacts [t01, le_rfl]) (Nat.cast_nonneg (α := ℝ) (2^j*U))).trans (hf j)
    have h2 := mul_le_mul_of_nonneg_left h1 c00
    have h3 := mul_le_mul_of_nonneg_right c0 (Nat.cast_nonneg (α := ℝ) (2^j*U))
    linarith only [h2, h3]
  · rw [show nwT (j₀+4) Ne Nl j = Ne from if_pos (by omega)]; exact N1
  · unfold nwT; split_ifs; exacts [N1.trans nn, N2]

end LargeTrees.LongChains

import LargeTrees.LongChains.Boundary.BundleCount
import LargeTrees.LongChains.Rows.FittingStrings

/-!
# Class 4: the balance for general boundary loads

`Bnd`: what `stage` uses about the boundary rows, for families with arbitrary loads `ls j` and allowances `ff j`. `GenNum`: the numerical conditions.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place LargeTrees.Completion
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Loads of the boundary families. -/
structure Bnd (u b T H mJ Nc : ℕ) (X₀ X₁ : ℝ) (ls : ℕ → Fin 4 × Fin H → ℝ) (ff : ℕ → ℝ) (ζL ζD la lo p₀ pe : ℝ) : Prop where
  nn : ∀ j z, 0 ≤ ls j z
  f0 : ∀ j, 0 ≤ ff j
  fe : ∀ j, ff j ≤ pe
  c1 : ∀ j x, ls j (1, x) = 0
  c2 : ∀ j x, ls j (2, x) = 0
  cnt : ∀ z, ((range mJ).filter fun j => 0 < ls j z).card ≤ Nc
  lab : ∀ x : Fin H, T ≤ x.1 → x.1 < T + 20*(u*b) → ∑ j ∈ range mJ, ls j (0, x) ≤ ζL * ulE (20*u) X₀ X₁ b T x + ζL*la
  labf : ∀ j, ∀ x : Fin H, T ≤ x.1 → x.1 < T + 20*(u*b) → ls j (0, x) ≠ 0 → ff j ≤ p₀
  out : ∀ x : Fin H, ¬ (T ≤ x.1 ∧ x.1 < T + 20*(u*b)) → ∑ j ∈ range mJ, ls j (0, x) ≤ lo
  len : ∀ d : Fin H, d.1 < 20*(u*b) → ∑ j ∈ range mJ, ls j (3, d) ≤ ζD * itp b (uwE (20*u) X₀ X₁) d + ζD*la
  lenf : ∀ j, ∀ d : Fin H, d.1 < 20*(u*b) → ls j (3, d) ≠ 0 → ff j ≤ p₀
  lng : ∀ d : Fin H, 20*(u*b) ≤ d.1 → ∃ f : ℝ, 0 ≤ f ∧ (∀ j, ls j (3, d) ≠ 0 → ff j ≤ f) ∧ ∑ j ∈ range mJ, ls j (3, d) + Nc*f + p₀ ≤ 1

structure GenNum (Z : Bulk R J₀ E₀ St) (u b T H m q L g Nc : ℕ) (θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ) : Prop where
  ρe : ρ₀ = (Nc+1)*p₀
  v₀e : v₀ = ζL*la + 808*q' + r₀ + 4*ρ₀
  v₁e : v₁ = ζD*la + 896*q' + ρ₀
  εe : ε = ζD*la + ρ₀ + 2*Fintype.card Z.Ed/b^2
  sLe : sL = 8*(q'*H) + ζL*(b*(2*X₁+3)/2) + (ζL*la + r₀ + 4*ρ₀)*(20*(u*b) : ℕ)
  sDe : sD = 7*(q'*H) + (ζD*la + ρ₀)*(16*(u*b) : ℕ)
  bal : BalNum Z u b q L g θ X₀ X₁ Ae Ce τ e₃ α G κ e p₁ ζL v₀ sL K ε ζD v₁ sD C₀
  fit : ∀ nd, Z.Ok → Z.LBal g → Z.Nod nd u b g θ ω X₀ X₁ Θ Ξ → Z.Fit nd u b m T H θ X₀ X₁ Ae Ce τ e₃ κ e
  p0 : 0 ≤ p₀
  pe0 : p₀ ≤ pe
  r0 : 0 ≤ r₀
  r1 : 0 ≤ r₁
  la0 : 0 ≤ la
  L0 : 0 ≤ ζL
  D0 : 0 ≤ ζD
  X1 : 1 ≤ X₀
  X2 : X₀ < X₁
  H20 : 20 ≤ H
  q0 : 0 < q'
  q1 : q' < 1/10000
  out : lo + 808*q' + r₁ + 4*((Nc+1)*pe) ≤ 1
  o2 : v₁ ≤ 1
  o3 : ε + ζD ≤ 1
  ce : Fintype.card (Z.V 1) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) + pe ≤ 0.001

/-- Allotments of the boundary families. -/
def alG {H : ℕ} (ls : ℕ → Fin 4 × Fin H → ℝ) (ff : ℕ → ℝ) (j : ℕ) (z : Fin 4 × Fin H) : ℝ := if 0 < ls j z then ls j z + ff j else 0

theorem alG_sum {H mJ Nc : ℕ} {ls : ℕ → Fin 4 × Fin H → ℝ} {ff : ℕ → ℝ} {z : Fin 4 × Fin H} (nn : ∀ j, 0 ≤ ls j z) (cnt : ((range mJ).filter fun j => 0 < ls j z).card ≤ Nc) {f : ℝ} (f0 : 0 ≤ f) (h : ∀ j, ls j z ≠ 0 → ff j ≤ f) :
    ∑ j ∈ range mJ, alG ls ff j z ≤ ∑ j ∈ range mJ, ls j z + Nc*f := by
  have h1 : ∑ j ∈ range mJ, alG ls ff j z ≤ ∑ j ∈ range mJ, (ls j z + if 0 < ls j z then f else 0) := sum_le_sum fun j _ => by
    unfold alG; split_ifs with h2
    · linarith [h j h2.ne']
    · linarith [nn j]
  refine h1.trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) f0) _

variable {H u b T m q L g Nc mJ : ℕ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {Z : Bulk R J₀ E₀ St} {P₀ P₁ : Law (Fin (20*(u*b)))} {ls : ℕ → Fin 4 × Fin H → ℝ} {ff : ℕ → ℝ}

end LargeTrees.LongChains

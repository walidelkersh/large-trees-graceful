import LargeTrees.LongChains.Contacts.PathLoads
import LargeTrees.LongChains.Stage.Stage

/-!
# Class 4: labelling side = numbers + tree data

`Sup4Num`: constants of the supply. `tga`: every shallow high label is tied, `un`: few deficits have no tied label.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

/-- Constants of the supply. -/
structure Sup4Num (U σ T I mJ Te T₀ : ℕ) (Qf : ℕ → ℕ) (kf : ℕ → ℝ) (X₀ X₁ ζ κs κt : ℝ) : Prop where
  Te2 : Te ≤ 2*T
  T0 : 2*σ + 4*(2*(Qf 0 + 1)) ≤ T₀
  top : I ≤ 2^(mJ-1)*U
  s0 : 0 ≤ κs
  t0 : 0 ≤ κt
  early : ∃ y ϑ ι ε : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 16*ϑ ≤ 1 ∧ 4*ι ≤ 1) ∧ (∀ j < mJ, (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) ∧
    1 - κs ≤ (y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * pathB.bun.len (-ι) + (2*y * (1 - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ)
  late : ∃ y ϑ ι ε : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 16*ϑ ≤ 1 ∧ 4*ι ≤ 1) ∧ (∀ j < mJ, T₀ < 6*(2*(2^j*U)) + 2*σ + 2 → (y ≤ kf j ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Qf j : ℝ) ≤ ι) ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ζ*w - κt ≤ (y * (w - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * pathB.bun.len (-ι) + (2*y * (w - Real.log (X₀+1) / Real.log (X₁/X₀) - Real.log 2 / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ)

variable {V 𝓛 Γ Ix : Type} [Fintype V] [Fintype 𝓛] [Fintype Γ] [Fintype Ix] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}
  {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {Z : Bulk R J₀ E₀ St}
  {ne re n r U₀ T₁ mJ j₀ j₁ s₁ Nb sb X yc Te T₀ m' nW Wr nF G₀ nT nS kB : ℕ} {Nw sw Qf : ℕ → ℕ} {ce εe c₁ ρ c εD εB εq δe δl ηe ηl κs κt κu Eu e₀ : ℝ}
  {X₂ y₂ Wb I σ u b' T m q L g U U₁ : ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {P₀ P₁ : Law (Fin (20*(u*b')))}

end LargeTrees.LongChains

import LargeTrees.LongChains.Boundary.Families
import LargeTrees.LongChains.Rows.MainRowLoads

/-!
# Class 4: all families at once

`keyP`, `keyC`: colours of main rows and paths, and of contacts.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

def keyP (mJ : ℕ) : Option (Fin mJ) → Option (Option (Fin (mJ+mJ)))
  | none => none
  | some j => some (some (Fin.castAdd mJ j))

def keyC (mJ : ℕ) (j : Fin mJ) : Option (Option (Fin (mJ+mJ))) := some (some (Fin.natAdd mJ j))

theorem keyP_inj (mJ : ℕ) : Function.Injective (keyP mJ) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · have h1 := congrArg Fin.val (Option.some.inj (Option.some.inj h)); exact congrArg some (Fin.ext h1)
theorem keyC_inj (mJ : ℕ) : Function.Injective (keyC mJ) := fun i j h => by
  have h1 := congrArg Fin.val (Option.some.inj (Option.some.inj h)); rw [Fin.coe_natAdd, Fin.coe_natAdd] at h1; exact Fin.ext (by omega)
theorem keyPC (mJ : ℕ) (k j) : keyP mJ k ≠ keyC mJ j := by
  rcases k with _ | i
  · exact fun h => by cases h
  · intro h
    have h1 := congrArg Fin.val (Option.some.inj (Option.some.inj h)); rw [Fin.coe_natAdd, Fin.coe_castAdd] at h1; have := i.2; omega

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {ne re n r N mJ j₀ s₁ Nb Rk U₀ T₁ : ℕ} {Nw : ℕ → ℕ} {sw : ℕ → ℕ} {sb : ℕ} {ce εe c₁ ρ c εD εq : ℝ}
  {H I σ u b T m q L g U A : ℕ} {Qf : ℕ → ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {Z : Bulk R J₀ E₀ St} {B : Bun J E} {P₀ P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

end LargeTrees.LongChains

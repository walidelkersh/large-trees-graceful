import LargeTrees.LongChains.Colouring.Palette

/-!
# Class 4: placing the contacts

A contact family asks for one high label per row and for nothing else; the length of the contact is tied to the label by `tg` (length ↦ label).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {Kc A : Type} [Fintype A] {H n r : ℕ} {c p₀ : ℝ} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc} {al : Fin 4 × Fin H → Kc → ℝ} {cut : ℕ} {qp : ℝ}
  {mm : ℕ} {Bc : Fin mm → ℝ} {ι : Fin mm → Kc} {y : Tr2 H → A} {e : Fin mm → ℝ}

/-- Window `i` of the deficits, on the tied labels. -/
def winT {H : ℕ} (tg : Fin H → Option (Fin H)) (N s : ℕ) {n : ℕ} (i : Fin n) (z : Fin 4 × Fin H) : Prop := i.1 < N ∧ z.1 = 0 ∧ ∃ d, tg d = some z.2 ∧ i.1*s ≤ H - d.1 ∧ H - d.1 < (i.1+1)*s

end LargeTrees.LongChains

import Mathlib

/-!
# Class 2, large sites: the refill gadget

A core uses at a position `x` some of the ranks `x`, `P - x` and equally many of the lengths `x`, `P - x`.
Leaves at seven sites (`t`, and `P - s` for `s = s₁, s₂, s₁+s₂, s₁+s₂-t, s₁+s₂+t, ψ`) complete this: together
with the core they use each of the 14 columns `col` exactly once as a rank and once as a length.
Replaces the mirror triples, the optional cycles and the surplus cycles of the paper.
-/

namespace LargeTrees.ManyLeaves

open Multiset

/-- The 14 columns filled at the position `x`. -/
def col (P t s₁ s₂ ψ x : ℤ) : Fin 14 → ℤ :=
  ![x, P - x, x - s₂, P - x - s₁, x + t - s₂, P - x - s₁ - t, x - s₂ - t, P - x - s₁ + t,
    x + t, P - x - t - ψ, x + s₁, P - x - s₁ - ψ, x + s₁ + t, P - x - s₁ - t - ψ]

/-- The seven sites. -/
def site7 (P t s₁ s₂ ψ : ℤ) : Fin 7 → ℤ :=
  ![t, P - s₁, P - s₂, P - (s₁ + s₂), P - (s₁ + s₂ - t), P - (s₁ + s₂ + t), P - ψ]

/-- Possible leaves `(site, rank, length)`; ranks and lengths are given by their columns. -/
def leaf7 : List (Fin 7 × Fin 14 × Fin 14) :=
  [(1, 0, 3), (2, 1, 2), (1, 3, 0), (2, 2, 1), (3, 5, 4), (3, 4, 5), (3, 3, 2), (3, 2, 3),
    (0, 3, 5), (4, 4, 3), (5, 2, 5), (0, 4, 2), (3, 6, 7), (3, 7, 6), (6, 8, 9), (6, 9, 8),
    (6, 10, 11), (6, 11, 10), (6, 12, 13), (6, 13, 12)]

/-- The leaves used when the core has the ranks `x` (`a`), `P - x` (`b`) and the lengths `x` (`c`), `P - x` (`d`). -/
def fill (a b c d : Bool) : List (Fin 7 × Fin 14 × Fin 14) :=
  let L : List (Fin 7 × Fin 14 × Fin 14) := if a then [] else [(1, 0, 3)]
  let L₂ : List (Fin 7 × Fin 14 × Fin 14) := if b then [] else [(2, 1, 2)]
  let L₃ : List (Fin 7 × Fin 14 × Fin 14) := if c then [] else [(1, 3, 0)]
  let L₄ : List (Fin 7 × Fin 14 × Fin 14) := if d then [] else [(2, 2, 1)]
  let M : List (Fin 7 × Fin 14 × Fin 14) :=
    match a, b, c, d with
    | true, true, true, true => [(3, 3, 2), (3, 2, 3), (3, 5, 4), (3, 4, 5)]
    | true, false, false, true => [(3, 2, 3), (3, 5, 4), (3, 4, 5)]
    | false, true, true, false => [(3, 3, 2), (3, 5, 4), (3, 4, 5)]
    | true, false, true, false => [(0, 3, 5), (3, 5, 4), (4, 4, 3)]
    | false, true, false, true => [(5, 2, 5), (3, 5, 4), (0, 4, 2)]
    | _, _, _, _ => [(3, 5, 4), (3, 4, 5)]
  L ++ L₂ ++ L₃ ++ L₄ ++ M ++ [(3, 6, 7), (3, 7, 6), (6, 8, 9), (6, 9, 8), (6, 10, 11), (6, 11, 10),
    (6, 12, 13), (6, 13, 12)]

theorem fill_sub (a b c d : Bool) : ∀ l ∈ fill a b c d, l ∈ leaf7 := by
  have h : (fill a b c d).all (fun l => leaf7.elem l) = true := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact fun l hl => List.elem_iff.1 (List.all_eq_true.1 h l hl)

/-- The listed lengths are the actual edge differences. -/
theorem leaf7_len {P t s₁ s₂ ψ x : ℤ} (ht : 0 < t) (h1 : 0 < s₁) (h2 : 0 < s₂) (hψ : 0 < ψ)
    (hx : s₂ + t < x) (hP : 2 * x + 2 * (s₁ + s₂ + t + ψ) < P) :
    ∀ l ∈ leaf7, |col P t s₁ s₂ ψ x l.2.1 - site7 P t s₁ s₂ ψ l.1| = col P t s₁ s₂ ψ x l.2.2 := by
  intro l hl
  simp only [leaf7, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [col, site7, Matrix.cons_val]
    rw [abs_eq (by linarith)]
    first
      | left; ring1
      | right; ring1

end LargeTrees.ManyLeaves

import LargeTrees.LongChains.Shapes.LinearRows

/-!
# Class 4: rows with slopes on fixed sides

`shp1`: the law `shp` of `LongChains/Shapes/LinearRows.lean` without the random reflection: variable `j` always lies on the side `sd j`. Same loads, on one side only: **`shp1_lab`**, **`shp1_len`**.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {H Q : ℕ} (hH : 0 < H) (hQ : 0 < Q) {a : J → ℕ} (ha : ∀ j, 0 < a j) (sd : J → Bool)
  {T : Finset ℕ} {W : ℕ → ℝ} (hW : ∀ t ∈ T, 0 ≤ W t) (hS : 0 < ∑ t ∈ T, W t)

/-- Law of the base. -/
def base1 : Law T where
  mass z := W z / ∑ t ∈ T, W t
  pos z := div_nonneg (hW _ z.2) hS.le
  total := by rw [← sum_div, sum_coe_sort T W]; exact div_self hS.ne'

theorem mean_base1 (F : ℕ → ℝ) : mean (base1 hW hS) (fun z => F z) = (∑ t ∈ T, W t * F t) / ∑ t ∈ T, W t := by
  show ∑ z : T, W z / (∑ t ∈ T, W t) * F z = _
  rw [sum_div, ← sum_coe_sort T fun t => W t * F t / ∑ t ∈ T, W t]
  exact sum_congr rfl fun t _ => by ring

/-- Law of a row with slopes and fixed sides. -/
def shp1 : Law (J → Fin H) := mixP (base1 hW hS) fun z j => ofs hH (ha j) hQ (sd j) z.1

theorem shp1_spread (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) : Spread 1 (1/Q) (shp1 hH hQ ha sd hW hS) :=
  Spread.mix fun z j x => ofs_atom hH (ha j) hQ _ (hT _ z.2 j) x

/-- **Label load.** -/
theorem shp1_lab (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) (j : J) (x : Fin H) :
    pr (shp1 hH hQ ha sd hW hS) (fun ω => ω j = x) = labW (a j) Q T W (if sd j then H-1-x else x) / ∑ t ∈ T, W t := by
  unfold pr shp1
  rw [mean_mixP]
  rw [show (fun z : T => mean (product fun j => ofs hH (ha j) hQ (sd j) z.1) fun ω => ch (ω j = x)) =
      fun z : T => (fun t : ℕ => (∑ c ∈ range (a j*Q), ch (endLab H (sd j) (a j*t+c) = x)) / (a j*Q : ℕ)) z from funext fun z => by
    rw [mean_coord (fun j => ofs hH (ha j) hQ (sd j) z.1) j fun y => ch (y = x)]
    rw [show (fun y : Fin H => ch (y = x)) = fun y : Fin H => ch ((y:ℕ) = x) from funext fun y => by simp only [Fin.ext_iff]]
    exact mean_ofs hH (ha j) hQ _ (hT _ z.2 j) fun y => ch (y = x)]
  refine (mean_base1 hW hS fun t : ℕ => (∑ c ∈ range (a j*Q), ch (endLab H (sd j) (a j*t+c) = x)) / (a j*Q : ℕ)).trans ?_
  congr 1
  unfold labW
  refine sum_congr rfl fun t ht => ?_
  have h2 : a j*(t+Q) = a j*t + a j*Q := by ring
  have h3 := hT t ht j
  have hx := x.2
  congr 2
  · rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    have h4 : endLab H (sd j) (a j*t+c) = x ↔ a j*t + c = if sd j then H-1-x.1 else x.1 := by unfold endLab; split_ifs <;> omega
    unfold ch
    by_cases h5 : a j*t + c = if sd j then H-1-x.1 else x.1
    · rw [if_pos (h4.2 h5), if_pos h5, Nat.cast_one]
    · rw [if_neg fun h => h5 (h4.1 h), if_neg h5, Nat.cast_zero]
  · push_cast; ring

/-- **Length load.** -/
theorem shp1_len (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) (hT1 : ∀ t ∈ T, 1 ≤ t) {i j : J} (hij : i ≠ j) (hL : ∀ t ∈ T, (a i + a j)*(t+Q) ≤ H) {σ τ : Option Bool}
    (hs : (sd j ^^ decide (τ ≠ none)) = !(sd i ^^ decide (σ ≠ none))) (d : ℕ) :
    pr (shp1 hH hQ ha sd hW hS) (fun ω => ln i j σ τ ω = d) = lenW (a i) (a j) Q T W (dfc H σ τ (sd i ^^ decide (σ ≠ none)) d) / ∑ t ∈ T, W t := by
  unfold pr shp1
  rw [mean_mixP]
  let f (x y : ℕ) : ℝ := ch ((vl H σ x - vl H τ y).natAbs = d)
  let g (t : ℕ) : ℝ := (∑ c ∈ range (a i*Q), (∑ c' ∈ range (a j*Q), f (endLab H (sd i) (a i*t+c)) (endLab H (sd j) (a j*t+c'))) / (a j*Q : ℕ)) / (a i*Q : ℕ)
  have h1 (z : T) : mean (product fun j => ofs hH (ha j) hQ (sd j) z.1) (fun ω => ch (ln i j σ τ ω = d)) = g z := by
    refine (mean_edge (fun j => ofs hH (ha j) hQ (sd j) z.1) hij fun x y : Fin H => f x y).trans ?_
    rw [show (fun x : Fin H => mean (ofs hH (ha j) hQ (sd j) z.1) fun y : Fin H => f x y) =
      fun x : Fin H => (fun x : ℕ => (∑ c' ∈ range (a j*Q), f x (endLab H (sd j) (a j*z.1+c'))) / (a j*Q : ℕ)) x from funext fun x => mean_ofs hH (ha j) hQ _ (hT _ z.2 j) fun y => f x y]
    exact mean_ofs hH (ha i) hQ _ (hT _ z.2 i) fun x => (∑ c' ∈ range (a j*Q), f x (endLab H (sd j) (a j*z.1+c'))) / (a j*Q : ℕ)
  simp only [h1]
  refine (mean_base1 hW hS g).trans ?_
  congr 1
  unfold lenW
  refine sum_congr rfl fun t ht => congrArg _ ?_
  rw [← edge_count (ha i) (ha j) (hT1 t ht) (hL t ht) σ τ (sd i ^^ decide (σ ≠ none)) d, ← hs]
  have e : ∀ u v : Bool, ((u ^^ v) ^^ v) = u := by decide
  rw [e, e]
end LargeTrees.LongChains

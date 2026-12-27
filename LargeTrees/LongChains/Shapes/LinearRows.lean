import LargeTrees.LongChains.Rows.IndependentParts
import LargeTrees.LongChains.Shapes.VertexEdgeLoads

/-!
# Classes 3/4: rows whose depths grow linearly with a base

Variable `j` has a slope `a j` and a side `sd j`; the row has a base `t` (weight `W t`), a random reflection `s` and offsets `c j` uniform below `a j * Q`.
Its depth is `a j * t + c j`, counted from the low end or from the high end. Loads in terms of `labW`, `lenW` (`LongChains/Shapes/VertexEdgeLoads.lean`).
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

/-- Label of depth `δ` at the low (`false`) or high (`true`) end. -/
def endLab (H : ℕ) (β : Bool) (δ : ℕ) : ℕ := if β then H-1-δ else δ

/-- Label with uniform offset. -/
noncomputable def ofs {H : ℕ} (hH : 0 < H) {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (β : Bool) (t : ℕ) : Law (Fin H) :=
  push (fun c : Fin (a*Q) => ⟨min (endLab H β (a*t+c)) (H-1), by omega⟩) (Place.unif (a*Q) (Nat.mul_pos ha hQ))

theorem mean_ofs {H : ℕ} (hH : 0 < H) {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (β : Bool) {t : ℕ} (ht : a*(t+Q) ≤ H) (F : ℕ → ℝ) :
    mean (ofs hH ha hQ β t) (fun x => F x) = (∑ c ∈ range (a*Q), F (endLab H β (a*t+c))) / (a*Q : ℕ) := by
  unfold ofs
  rw [mean_push, ← mean_unif (Nat.mul_pos ha hQ) fun c => F (endLab H β (a*t+c))]
  refine congrArg _ (funext fun c => congrArg F ?_)
  have h1 := c.2
  have h2 : a*(t+Q) = a*t + a*Q := by ring
  show min (endLab H β (a*t+c)) (H-1) = _
  unfold endLab; split_ifs <;> omega

theorem ofs_atom {H : ℕ} (hH : 0 < H) {a Q : ℕ} (ha : 0 < a) (hQ : 0 < Q) (β : Bool) {t : ℕ} (ht : a*(t+Q) ≤ H) (x : Fin H) : (ofs hH ha hQ β t).mass x ≤ 1/Q := by
  have q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  rw [mass_eq]
  show mean _ (fun y : Fin H => ch (y = x)) ≤ _
  rw [show (fun y : Fin H => ch (y = x)) = fun y : Fin H => ch ((y:ℕ) = x) from funext fun y => by simp only [Fin.ext_iff], mean_ofs hH ha hQ β ht fun y => ch (y = x)]
  have h1 : ∑ c ∈ range (a*Q), ch (endLab H β (a*t+c) = x) ≤ 1 := by
    have h2 : a*(t+Q) = a*t + a*Q := by ring
    rw [show ∑ c ∈ range (a*Q), ch (endLab H β (a*t+c) = x) = (((range (a*Q)).filter fun c => endLab H β (a*t+c) = x).card : ℝ) by
      rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun c _ => by unfold ch; split_ifs <;> simp]
    refine (Nat.cast_le (α := ℝ)).2 (card_le_one.2 fun c hc c' hc' => ?_) |>.trans_eq Nat.cast_one
    obtain ⟨c1, c2⟩ := mem_filter.1 hc; obtain ⟨c3, c4⟩ := mem_filter.1 hc'
    rw [mem_range] at c1 c3; unfold endLab at c2 c4; split_ifs at c2 c4 <;> omega
  rw [Nat.cast_mul]
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans (one_div_le_one_div_of_le q0 ?_)
  nlinarith

section shape
variable {J : Type} [Fintype J] [DecidableEq J] {H Q : ℕ} (hH : 0 < H) (hQ : 0 < Q) {a : J → ℕ} (ha : ∀ j, 0 < a j) (sd : J → Bool)
  {T : Finset ℕ} {W : ℕ → ℝ} (hW : ∀ t ∈ T, 0 ≤ W t) (hS : 0 < ∑ t ∈ T, W t)

/-- Law of the base and of the reflection. -/
noncomputable def baseL : Law (T × Bool) where
  mass z := W z.1 / (2 * ∑ t ∈ T, W t)
  pos z := div_nonneg (hW _ z.1.2) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [← mul_sum, ← sum_div, sum_coe_sort T W]; push_cast; field_simp

theorem mean_baseL (F : ℕ → Bool → ℝ) : mean (baseL hW hS) (fun z => F z.1 z.2) = (∑ t ∈ T, W t * (F t false + F t true)) / (2 * ∑ t ∈ T, W t) := by
  show ∑ z : T × Bool, W z.1 / (2 * ∑ t ∈ T, W t) * F z.1 z.2 = _
  rw [Fintype.sum_prod_type, sum_div, ← sum_coe_sort T fun t => W t * (F t false + F t true) / (2 * ∑ t ∈ T, W t)]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool]; ring

/-- Law of a row with slopes. -/
noncomputable def shp : Law (J → Fin H) := mixP (baseL hW hS) fun z j => ofs hH (ha j) hQ (sd j ^^ z.2) z.1

theorem shp_spread (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) : Spread 1 (1/Q) (shp hH hQ ha sd hW hS) :=
  Spread.mix fun z j x => ofs_atom hH (ha j) hQ _ (hT _ z.1.2 j) x

/-- **Label load.** -/
theorem shp_lab (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) (j : J) (x : Fin H) :
    pr (shp hH hQ ha sd hW hS) (fun ω => ω j = x) = (labW (a j) Q T W x + labW (a j) Q T W (H-1-x)) / (2 * ∑ t ∈ T, W t) := by
  unfold pr shp
  rw [mean_mixP]
  rw [show (fun z : T × Bool => mean (product fun j => ofs hH (ha j) hQ (sd j ^^ z.2) z.1.1) fun ω => ch (ω j = x)) =
      fun z => (fun (t : ℕ) (s : Bool) => (∑ c ∈ range (a j*Q), ch (endLab H (sd j ^^ s) (a j*t+c) = x)) / (a j*Q : ℕ)) z.1 z.2 from funext fun z => by
    rw [mean_coord (fun j => ofs hH (ha j) hQ (sd j ^^ z.2) z.1.1) j fun y => ch (y = x)]
    rw [show (fun y : Fin H => ch (y = x)) = fun y : Fin H => ch ((y:ℕ) = x) from funext fun y => by simp only [Fin.ext_iff]]
    exact mean_ofs hH (ha j) hQ _ (hT _ z.1.2 j) fun y => ch (y = x)]
  refine (mean_baseL hW hS fun (t : ℕ) (s : Bool) => (∑ c ∈ range (a j*Q), ch (endLab H (sd j ^^ s) (a j*t+c) = x)) / (a j*Q : ℕ)).trans ?_
  congr 1
  unfold labW
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_add]; congr 1
  have h2 : a j*(t+Q) = a j*t + a j*Q := by ring
  have h3 := hT t ht j
  have hx := x.2
  have e (β : Bool) (y : ℕ) (hy : y = if β then H-1-x.1 else x.1) : ∑ c ∈ range (a j*Q), ch (endLab H β (a j*t+c) = x) = (((range (a j*Q)).filter fun c => a j*t + c = y).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    have h4 : endLab H β (a j*t+c) = x ↔ a j*t + c = y := by unfold endLab; rw [hy]; split_ifs <;> omega
    unfold ch
    by_cases h5 : a j*t + c = y
    · rw [if_pos (h4.2 h5), if_pos h5, Nat.cast_one]
    · rw [if_neg fun h => h5 (h4.1 h), if_neg h5, Nat.cast_zero]
  rw [Nat.cast_mul]
  cases h : sd j
  · rw [e (false ^^ false) x.1 rfl, e (false ^^ true) (H-1-x.1) rfl]
  · rw [e (true ^^ false) (H-1-x.1) rfl, e (true ^^ true) x.1 rfl, add_comm]

/-- Shift by the upper side of a gadget. -/
def shR (σ : Option Bool) : ℕ := if σ = some true then 1 else 0

theorem vl_end {H : ℕ} (σ : Option Bool) (β : Bool) {δ : ℕ} (hδ : δ < H) : vl H σ (endLab H (β ^^ decide (σ ≠ none)) δ) = (if β then (H:ℤ)-1-δ else δ) + shR σ := by
  rcases σ with _ | _ | _ <;> cases β <;> simp [vl, endLab, shR] <;> omega

/-- Deficit of the edge seen from the low (alse) or high (	rue) side of its first end. -/
def dfc (H : ℕ) (σ τ : Option Bool) (β : Bool) (d : ℕ) : ℕ := if β then H-1-d + shR σ - shR τ else H-1-d + shR τ - shR σ

theorem edge_count {H Q a a' t : ℕ} (ha : 0 < a) (ha' : 0 < a') (ht : 1 ≤ t) (hL : (a+a')*(t+Q) ≤ H) (σ τ : Option Bool) (β : Bool) (d : ℕ) :
    (∑ c ∈ range (a*Q), (∑ c' ∈ range (a'*Q), ch ((vl H σ (endLab H (β ^^ decide (σ ≠ none)) (a*t+c)) - vl H τ (endLab H (!β ^^ decide (τ ≠ none)) (a'*t+c'))).natAbs = d)) / (a'*Q : ℕ)) / (a*Q : ℕ) =
      (((range (a*Q) ×ˢ range (a'*Q)).filter fun c => (a+a')*t + (c.1+c.2) = dfc H σ τ β d).card : ℝ) / ((a*Q)*(a'*Q)) := by
  rw [← sum_div, div_div, card_filter, Nat.cast_sum, sum_product]
  congr 1
  · refine sum_congr rfl fun c hc => sum_congr rfl fun c' hc' => ?_
    rw [mem_range] at hc hc'
    have h1 : (a+a')*(t+Q) = a*t + a'*t + a*Q + a'*Q := by ring
    have h2 : (a+a')*t = a*t + a'*t := by ring
    have h3 : 0 < a*t := Nat.mul_pos ha ht
    have h4 : 0 < a'*t := Nat.mul_pos ha' ht
    have h5 : (vl H σ (endLab H (β ^^ decide (σ ≠ none)) (a*t+c)) - vl H τ (endLab H (!β ^^ decide (τ ≠ none)) (a'*t+c'))).natAbs = d ↔ (a+a')*t + (c+c') = dfc H σ τ β d := by
      rw [vl_end σ β (by omega), vl_end τ (!β) (by omega), h2]
      have s1 : shR σ ≤ 1 := by unfold shR; split_ifs <;> omega
      have s2 : shR τ ≤ 1 := by unfold shR; split_ifs <;> omega
      unfold dfc
      cases β <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> omega
    unfold ch
    by_cases h6 : (a+a')*t + (c+c') = dfc H σ τ β d
    · rw [if_pos (h5.2 h6), if_pos h6, Nat.cast_one]
    · rw [if_neg fun h => h6 (h5.1 h), if_neg h6, Nat.cast_zero]
  · push_cast; ring

/-- **Length load.** -/
theorem shp_len (hT : ∀ t ∈ T, ∀ j, a j*(t+Q) ≤ H) (hT1 : ∀ t ∈ T, 1 ≤ t) {i j : J} (hij : i ≠ j) (hL : ∀ t ∈ T, (a i + a j)*(t+Q) ≤ H) {σ τ : Option Bool}
    (hs : (sd j ^^ decide (τ ≠ none)) = !(sd i ^^ decide (σ ≠ none))) (d : ℕ) :
    pr (shp hH hQ ha sd hW hS) (fun ω => ln i j σ τ ω = d) = (lenW (a i) (a j) Q T W (dfc H σ τ false d) + lenW (a i) (a j) Q T W (dfc H σ τ true d)) / (2 * ∑ t ∈ T, W t) := by
  unfold pr shp
  rw [mean_mixP]
  let f (x y : ℕ) : ℝ := ch ((vl H σ x - vl H τ y).natAbs = d)
  let g (t : ℕ) (s : Bool) : ℝ := (∑ c ∈ range (a i*Q), (∑ c' ∈ range (a j*Q), f (endLab H (sd i ^^ s) (a i*t+c)) (endLab H (sd j ^^ s) (a j*t+c'))) / (a j*Q : ℕ)) / (a i*Q : ℕ)
  have h1 (z : T × Bool) : mean (product fun j => ofs hH (ha j) hQ (sd j ^^ z.2) z.1.1) (fun ω => ch (ln i j σ τ ω = d)) = g z.1 z.2 := by
    refine (mean_edge (fun j => ofs hH (ha j) hQ (sd j ^^ z.2) z.1.1) hij fun x y : Fin H => f x y).trans ?_
    rw [show (fun x : Fin H => mean (ofs hH (ha j) hQ (sd j ^^ z.2) z.1.1) fun y : Fin H => f x y) =
      fun x : Fin H => (fun x : ℕ => (∑ c' ∈ range (a j*Q), f x (endLab H (sd j ^^ z.2) (a j*z.1.1+c'))) / (a j*Q : ℕ)) x from funext fun x => mean_ofs hH (ha j) hQ _ (hT _ z.1.2 j) fun y => f x y]
    exact mean_ofs hH (ha i) hQ _ (hT _ z.1.2 i) fun x => (∑ c' ∈ range (a j*Q), f x (endLab H (sd j ^^ z.2) (a j*z.1.1+c'))) / (a j*Q : ℕ)
  simp only [h1]
  refine (mean_baseL hW hS g).trans ?_
  congr 1
  unfold lenW
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_add]; congr 1
  have h2 (β s : Bool) (h : (sd i ^^ s) = (β ^^ decide (σ ≠ none))) : g t s = (((range (a i*Q) ×ˢ range (a j*Q)).filter fun c => (a i+a j)*t + (c.1+c.2) = dfc H σ τ β d).card : ℝ) / ((a i*Q)*(a j*Q)) := by
    rw [← edge_count (ha i) (ha j) (hT1 t ht) (hL t ht) σ τ β d]
    have h3 : (sd j ^^ s) = (!β ^^ decide (τ ≠ none)) := by
      revert h hs; generalize decide (σ ≠ none) = u; generalize decide (τ ≠ none) = v; generalize sd i = p; generalize sd j = q; revert u v p q β s; decide
    show (∑ c ∈ range (a i*Q), (∑ c' ∈ range (a j*Q), f (endLab H (sd i ^^ s) (a i*t+c)) (endLab H (sd j ^^ s) (a j*t+c'))) / (a j*Q : ℕ)) / (a i*Q : ℕ) = _
    rw [h, h3]
  cases h : (sd i ^^ decide (σ ≠ none))
  · rw [h2 false false (by revert h; cases sd i <;> cases decide (σ ≠ none) <;> decide), h2 true true (by revert h; cases sd i <;> cases decide (σ ≠ none) <;> decide)]
  · rw [h2 true false (by revert h; cases sd i <;> cases decide (σ ≠ none) <;> decide), h2 false true (by revert h; cases sd i <;> cases decide (σ ≠ none) <;> decide), add_comm]

end shape
end LargeTrees.LongChains

import Mathlib.Data.Complex.ExponentialBounds
import Graceful.Incidence
import Graceful.Transfer

/-!
# Independent blocks: products of availabilities

Each token `v` has a normalised availability `X v` (indicator over probability) depending on a small
set `β v` of independent blocks; tokens of one edge use disjoint sets. `poly` is a weighted sum over
edges of products of availabilities; it has the expected mean and small influences.
-/

noncomputable section

namespace LargeTrees.Round
open Finset Real Function RandomTree.Rounding RandomTree.Colour
open scoped Classical

variable {V E I A : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [DecidableEq I]
  [Fintype A] {P : I → Law A} {X : V → (I → A) → ℝ} {β : V → Finset I}

theorem mean_mul_indep (P : I → Law A) {F G : (I → A) → ℝ} {a b : Finset I} (hF : Depends a F)
    (hG : Depends b G) (hd : Disjoint a b) :
    mean (product P) (fun y => F y * G y) = mean (product P) F * mean (product P) G := by
  induction a using Finset.induction_on generalizing F with
  | empty =>
    by_cases hne : Nonempty (I → A)
    · obtain ⟨y0⟩ := hne
      have : F = fun _ => F y0 := funext fun y => hF y y0 (by simp)
      rw [this, constant]
      exact RandomTree.Colour.mul _ _ _
    · have := not_nonempty_iff.1 hne
      simp [mean]
  | @insert i a hi ih =>
    have hib : i ∉ b := fun h => disjoint_left.1 hd (mem_insert_self _ _) h
    rw [← resample P i (fun y => F y * G y), ← resample P i F]
    have : (fun x => mean (P i) fun c => F (update x i c) * G (update x i c)) =
        fun x => smooth P i F x * G x := funext fun x => by
      have hg (c : A) : G (update x i c) = G x := hG _ _ fun j hj =>
        update_of_ne (by rintro rfl; exact hib hj) _ _
      simp only [hg]
      unfold smooth mean
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [this]
    exact ih (smooth_depends P hF) (hd.mono_left (subset_insert _ _))

omit [Fintype V] in
theorem mean_prod (hX : ∀ v, Depends (β v) (X v)) (h1 : ∀ v, mean (product P) (X v) = 1)
    {S : Finset V} (hd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (β u) (β v)) :
    mean (product P) (fun y => ∏ v ∈ S, X v y) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact constant _ _
  | @insert u S hu ih =>
    simp only [prod_insert hu]
    have hdep : Depends (S.biUnion β) (fun y => ∏ v ∈ S, X v y) := fun x y h =>
      prod_congr rfl fun v hv => hX v x y fun i hi => h i (mem_biUnion.2 ⟨v, hv, hi⟩)
    rw [mean_mul_indep P (hX u) hdep, h1, one_mul]
    · exact ih fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    · rw [disjoint_biUnion_right]
      exact fun v hv => hd u (mem_insert_self _ _) v (mem_insert_of_mem hv)
        (by rintro rfl; exact hu hv)

/-- Weighted sum over edges of products of availabilities. -/
def poly (a : E → ℝ) (S : E → Finset V) (X : V → (I → A) → ℝ) (y : I → A) : ℝ :=
  ∑ e, a e * ∏ v ∈ S e, X v y

omit [Fintype V] in
theorem poly_mean (hX : ∀ v, Depends (β v) (X v)) (h1 : ∀ v, mean (product P) (X v) = 1)
    (a : E → ℝ) {S : E → Finset V}
    (hd : ∀ e, ∀ u ∈ S e, ∀ v ∈ S e, u ≠ v → Disjoint (β u) (β v)) :
    mean (product P) (poly a S X) = ∑ e, a e := by
  unfold poly
  rw [mean_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [RandomTree.Colour.mul, mean_prod hX h1 (hd e), mul_one]

/-- Mass of `z` on the tokens that block `i` influences. -/
def infl (β : V → Finset I) (z : V → ℝ) (i : I) : ℝ := ∑ v, if i ∈ β v then z v else 0

omit [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I] [Fintype A] in
omit [Fintype E] in
theorem prod_mem {p : ℝ} {r : ℕ} (hp : 1 ≤ p) (h0 : ∀ v y, 0 ≤ X v y) (hl : ∀ v y, X v y ≤ p)
    {S : Finset V} (hS : S.card ≤ r) (y : I → A) :
    0 ≤ ∏ v ∈ S, X v y ∧ ∏ v ∈ S, X v y ≤ p^r :=
  ⟨prod_nonneg fun v _ => h0 v y,
    (prod_le_prod (fun v _ => h0 v y) fun v _ => hl v y).trans
      (by rw [prod_const]; exact pow_le_pow_right₀ hp hS)⟩

omit [Fintype I] [Fintype A] in
theorem poly_changes {p : ℝ} {r : ℕ} (hp : 1 ≤ p) (h0 : ∀ v y, 0 ≤ X v y)
    (hl : ∀ v y, X v y ≤ p) (hX : ∀ v, Depends (β v) (X v)) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    {S : E → Finset V} (hS : ∀ e, (S e).card ≤ r) :
    Changes (poly a S X) (fun i => p^r * infl β (load S a) i) := by
  intro i y c d
  have hpr : 0 ≤ p^r := by positivity
  have key (e : E) : |a e * ∏ v ∈ S e, X v (update y i c) - a e * ∏ v ∈ S e, X v (update y i d)| ≤
      ∑ v, p^r*(if i ∈ β v then a e*inc S v e else 0) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (ha e)]
    have hnn (v : V) (_ : v ∈ univ) : 0 ≤ p^r*(if i ∈ β v then a e*inc S v e else 0) := by
      split
      · exact mul_nonneg hpr (mul_nonneg (ha e) (inc_nn _ _ _))
      · simp
    by_cases h : ∃ v ∈ S e, i ∈ β v
    · obtain ⟨v, hv, hi⟩ := h
      refine le_trans ?_ (single_le_sum hnn (mem_univ v))
      have h1 := prod_mem hp h0 hl (hS e) (update y i c)
      have h2 := prod_mem hp h0 hl (hS e) (update y i d)
      have h3 : |∏ v ∈ S e, X v (update y i c) - ∏ v ∈ S e, X v (update y i d)| ≤ p^r :=
        abs_le.2 ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
      rw [if_pos hi, inc, if_pos hv, mul_one, mul_comm (p^r)]
      exact mul_le_mul_of_nonneg_left h3 (ha e)
    · have h4 : ∏ v ∈ S e, X v (update y i c) = ∏ v ∈ S e, X v (update y i d) :=
        prod_congr rfl fun v hv => hX v _ _ fun j hj => by
          have hne : j ≠ i := by rintro rfl; exact h ⟨v, hv, hj⟩
          rw [update_of_ne hne, update_of_ne hne]
      rw [h4, sub_self, abs_zero, mul_zero]
      exact sum_nonneg hnn
  rw [poly, poly, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => key e).trans (le_of_eq ?_))
  show _ = p^r * ∑ v, if i ∈ β v then load S a v else 0
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum]
  congr 1
  split
  · rfl
  · simp

omit [Fintype I] in
omit [DecidableEq V] [Fintype E] [Fintype A] in
theorem infl_nn {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (i : I) : 0 ≤ infl β z i :=
  sum_nonneg fun v _ => by split <;> simp [hz]

omit [DecidableEq V] [Fintype E] [Fintype A] in
/-- Squared influences: maximum times sum. -/
theorem infl_sq {R H Z : ℝ} (hR : 0 ≤ R) (hsm : ∀ v, ((β v).card : ℝ) ≤ R)
    (hfew : ∀ i, ((univ.filter fun v => i ∈ β v).card : ℝ) ≤ R) {z : V → ℝ}
    (hz : ∀ v, 0 ≤ z v) (hH : ∀ v, z v ≤ H) (hH0 : 0 ≤ H) (hZ : ∑ v, z v ≤ Z) :
    ∑ i, (infl β z i)^2 ≤ (R*H)*(R*Z) := by
  have h1 (i : I) : infl β z i ≤ R*H := by
    unfold infl
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ H fun v _ => hH v).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hfew i) hH0
  have h2 : ∑ i, infl β z i ≤ R*Z := by
    unfold infl
    rw [sum_comm]
    refine le_trans (sum_le_sum (g:=fun v => R*z v) fun v _ => ?_)
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hZ hR)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hsm v) (hz v)
  calc ∑ i, (infl β z i)^2 ≤ ∑ i, (R*H)*infl β z i := sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h1 i) (infl_nn hz i)
    _ = (R*H)*∑ i, infl β z i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hR hH0)

/-- Bounded differences, as a tail bound with the optimal parameter. -/
theorem tail (P : I → Law A) {F : (I → A) → ℝ} {c : I → ℝ} (h : Changes F c) {G b : ℝ} (hG : 0 < G)
    (hc : ∑ i, (c i)^2 ≤ G) (hb : 0 ≤ b) :
    prob (product P) (fun y => b ≤ |F y - mean (product P) F|) ≤ 2*exp (-(b^2/(2*G))) := by
  have h1 := two_sided P h (div_nonneg hb hG.le) b
  unfold prob
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · exact congrArg _ (funext fun y => by congr)
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) zero_le_two
    have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (b/G))
    have h3 : (b/G)^2*G/2 - b/G*b = -(b^2/(2*G)) := by field_simp; ring
    linarith only [h2, h3]

/-- Mean absolute deviation from bounded differences. -/
theorem mean_abs_le (P : I → Law A) {F : (I → A) → ℝ} {c : I → ℝ} (h : Changes F c) {G t : ℝ}
    (hc : ∑ i, (c i)^2 ≤ G) (ht : 0 < t) (hs : t^2*G ≤ 1) :
    mean (product P) (fun y => |F y - mean (product P) F|) ≤ 6/t := by
  have h1 := mgf P h t
  have h2 := mgf P h (-t)
  have h3 : exp (t^2*(∑ i, (c i)^2)/2) ≤ 3 := by
    refine le_trans (exp_le_exp.2 (?_ : _ ≤ (1:ℝ))) (Real.exp_one_lt_d9.le.trans (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t), hs]
  rw [neg_sq] at h2
  have h4 : mean (product P) (fun y => |F y - mean (product P) F|) ≤ mean (product P) (fun y =>
      t⁻¹*(exp (t*(F y - mean (product P) F)) + exp (-t*(F y - mean (product P) F)))) := by
    refine RandomTree.Colour.mono _ fun y => ?_
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    generalize F y - mean (product P) F = x
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx]
    · linarith only [add_one_le_exp (t*x), exp_pos (-t*x)]
    · linarith only [add_one_le_exp (-t*x), exp_pos (t*x)]
  rw [RandomTree.Colour.mul, RandomTree.Colour.add] at h4
  refine h4.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (inv_pos.2 ht).le

end LargeTrees.Round

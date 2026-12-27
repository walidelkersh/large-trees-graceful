import LargeTrees.Completion.Kernel

/-! D.3 §2. Identify the score and forecast of the common two-site
kernel. The prescribed site itself is absent. In the label test the
omitted diagonal has zero weight on every actual draw. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour

def labelEnd (q : ℝ) (ω : Colouring n) (x : Fin n) :=
  ∑ a ∈ initE ω, boundaryMass x * lengthFactor q ω (gap a x)
def lengthEnd (q : ℝ) (ω : Colouring n) (d : Fin n) :=
  ∑ a ∈ initE ω, ∑ x ∈ neighbours a d, boundaryMass x * labelFactor q ω x

variable {p : Pair n} {t : Draw n} {q ε : ℝ} {ω : Colouring n} {d : Fin n}

theorem sum_label_links (F : Pair n → ℝ) (x : Fin n) :
    ∑ p ∈ links (false,x), F p =
      ∑ a ∈ centralSet n, if a ≠ x then F (a,x) else 0 := by
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem x (mem_univ _) ?_]
  · simp [boundaryIndex]
  intro y _ hy
  simp [boundaryIndex,hy]

theorem sum_length_links (F : Pair n → ℝ) (hd : 0 < d.val) :
    ∑ p ∈ links (true,d), F p =
      ∑ a ∈ centralSet n, ∑ x ∈ neighbours a d, F (a,x) := by
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [neighbours,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : a = x
  · subst x
    have he : gap a a ≠ d := by
      intro h
      rw [← h] at hd
      simp [gap,RandomTree.Placement.length,RandomTree.distLabel] at hd
    simp [boundaryIndex,he]
  simp [boundaryIndex,h]

theorem kernel_score (q : ℝ) (ω : Colouring n) (t : Draw n) :
    score (kernelTest q t) ω =
      ∑ p ∈ links t, if ω (false,p.1) = 0 then
        boundaryMass p.2 * factor q ω (partner t p) else 0 := by
  conv_lhs => simp only [score,kernelTest,ite_mul,zero_mul,← sum_filter,filter_univ_mem]
  refine sum_congr rfl fun p hp => ?_
  have he := (link_ne hp).symm
  have hm : (false,p.1) = endSite p := rfl
  rw [hm]
  by_cases h : ω (endSite p) = 0 <;> by_cases h' : ω (partner t p) = 1 <;>
    simp [hit,he,h,h',factor]

theorem kernel_forecast (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (t : Draw n) :
    forecast (poolLaw q) (kernelTest q t) =
      ∑ p ∈ links t, boundaryMass p.2 * uProb q p.1 := by
  simp only [forecast,kernelTest,ite_mul,zero_mul,← sum_filter,filter_univ_mem]
  refine sum_congr rfl fun p hp => ?_
  have hf := feasible hn hq hq'
  have hpos : 0 < secondMass q (partner t p) :=
    lt_of_lt_of_le (by positivity) (mass_lower hn hq (partner_admissible hp))
  rw [prod_pair (link_ne hp),if_pos rfl,if_neg (link_ne hp).symm,
    mass_zero hf,mass_one hf,invMass]
  change _ * _ * (uProb q p.1 * _) = _
  rw [mul_assoc,mul_left_comm _ (uProb q p.1),inv_mul_cancel₀ hpos.ne',mul_one]

theorem self_factor (q : ℝ) (ω : Colouring n) (x : Fin n) : lengthFactor q ω (gap x x) = 0 := by
  apply lengthFactor_zero
  intro h
  have hp := (mem_filter.mp (mem_filter.mp h).1).2.1
  simp [gap,RandomTree.Placement.length,RandomTree.distLabel] at hp

theorem score_label (q : ℝ) (ω : Colouring n) (x : Fin n) :
    score (kernelTest q (false,x)) ω = labelEnd q ω x := by
  rw [kernel_score,sum_label_links,labelEnd,initE,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : a = x
  · subst a
    simp [self_factor]
  rw [if_pos he]
  rfl

theorem score_length (q : ℝ) (ω : Colouring n) (hd : 0 < d.val) :
    score (kernelTest q (true,d)) ω = lengthEnd q ω d := by
  rw [kernel_score,sum_length_links _ hd,lengthEnd,initE,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : ω (false,a) = 0
  · simp only [if_pos he]
    rfl
  simp [he]

theorem forecast_length (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (hd : 0 < d.val) :
    forecast (poolLaw q) (kernelTest q (true,d)) = 2*(q*n)*endMarginal 0 d := by
  rw [kernel_forecast hn hq hq',sum_length_links _ hd,endMarginal,← mul_div_assoc,
    mul_sum]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro a ha
  simp only [boundaryMass,uProb,if_pos ha,← sum_mul,boundary_disintegration]
  ring

theorem forecast_label (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (x : Fin n) :
    forecast (poolLaw q) (kernelTest q (false,x)) + boundaryMass x * uProb q x =
      2*(q*n)*boundaryMass x := by
  rw [kernel_forecast hn hq hq',sum_label_links]
  have hdiag : boundaryMass x * uProb q x =
      ∑ a ∈ centralSet n, if a = x then boundaryMass x * uProb q a else 0 := by
    rw [sum_ite_eq']
    by_cases h : x ∈ centralSet n <;> simp [h,uProb]
  conv_lhs => rhs;rw [hdiag]
  rw [← sum_add_distrib]
  have h (a) (ha : a ∈ centralSet n) :
      (if a ≠ x then boundaryMass x * uProb q a else 0) +
      (if a = x then boundaryMass x * uProb q a else 0) =
        boundaryMass x * (2*(q*n)/(centralSet n).card) := by
    rw [uProb,if_pos ha]
    by_cases he : a = x <;> simp [he]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  have hc := central_pos hn
  field_simp
  ring

end LargeTrees.Completion

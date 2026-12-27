import LargeTrees.Completion.Volume

/-! D.3 §§2–3. Inverse-probability weights for requests on the
interior and length sites. Each requested site costs at most one
factor of the reciprocal support bound. See Graceful/Patterns for
the forecast and exposure and Graceful/Frames.check for list tests. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour

def admissible (i : Draw n) := i.1 = true → i.2 ∈ lengthSet n
def cap (q : ℝ) := (q/20^5)⁻¹
def weightCap (q : ℝ) := cap q ^ 16
def invMass (q : ℝ) (i : Draw n) := (secondMass q i)⁻¹
def factor (q : ℝ) (ω : Colouring n) (i : Draw n) :=
  if ω i = 1 then invMass q i else 0
def invWeight (q : ℝ) (S : Finset (Draw n)) := ∏ i ∈ S, invMass q i
def sampleWeight (q : ℝ) (ω : Colouring n) (S : Finset (Draw n)) :=
  ∏ i ∈ S, factor q ω i

variable {q : ℝ} {i : Draw n} {ω : Colouring n} {S : Finset (Draw n)}

theorem cap_pos (hq : 0 < q) : 0 < cap q := by unfold cap; positivity

theorem one_le_cap (hq : 0 < q) (hq' : q < 1/10000) : 1 ≤ cap q := by
  rw [cap,one_le_inv₀ (by positivity)]
  linarith

theorem weightCap_pos (hq : 0 < q) : 0 < weightCap q := by have := cap_pos hq;unfold weightCap;positivity

theorem mass_lower (hn : 20 ≤ n) (hq : 0 < q) (hi : admissible i) :
    q/20^5 ≤ secondMass q i := by
  rcases i with ⟨_|_,j⟩
  · exact (pProb_bounds hn hq j).1
  exact (dProb_bounds hn hq (hi rfl)).1

theorem invMass_bounds (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) (hi : admissible i) :
    1 ≤ invMass q i ∧ invMass q i ≤ cap q := by
  have hm := mass_lower hn hq hi
  have hp : 0 < q/20^5 := by positivity
  have hf := (feasible hn hq hq').fit i
  rw [invMass,cap,one_le_inv₀ (hp.trans_le hm),inv_le_inv₀ (hp.trans_le hm) hp]
  exact ⟨by linarith only [hf.1,hf.2.2],hm⟩

theorem factor_unsupported (i : Draw n) (hi : ¬ admissible i) (q : ℝ) (ω : Colouring n) :
    factor q ω i = 0 := by
  unfold admissible at hi
  push_neg at hi
  simp [factor,invMass,secondMass,hi.1,dProb,hi.2]

theorem factor_bounds (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) :
    0 ≤ factor q ω i ∧ factor q ω i ≤ cap q := by
  by_cases h : admissible i
  · obtain ⟨ha,hb⟩ := invMass_bounds hn hq hq' h
    unfold factor
    split
    · exact ⟨zero_le_one.trans ha,hb⟩
    exact ⟨le_rfl,(cap_pos hq).le⟩
  rw [factor_unsupported _ h]
  exact ⟨le_rfl,(cap_pos hq).le⟩

theorem invWeight_bounds (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (h : ∀ i ∈ S, admissible i) (hs : S.card ≤ 16) :
    1 ≤ invWeight q S ∧ invWeight q S ≤ weightCap q := by
  have hh (i) (hi : i ∈ S) := invMass_bounds hn hq hq' (h i hi)
  constructor
  · simpa using prod_le_prod (f:=fun _ => (1:ℝ)) (s:=S)
      (fun _ _ => zero_le_one) (fun i hi => (hh i hi).1)
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_cap hq hq') hs)
  rw [← prod_const]
  exact prod_le_prod (fun i hi => zero_le_one.trans (hh i hi).1)
    (fun i hi => (hh i hi).2)

theorem sampleWeight_eq (q : ℝ) (ω : Colouring n) (S : Finset (Draw n)) :
    sampleWeight q ω S = invWeight q S * hit S (fun _ => 1) ω := by
  unfold hit sampleWeight invWeight
  split
  next h =>
    rw [mul_one]
    exact prod_congr rfl fun i hi => by simp [factor,h i hi]
  next h =>
    push_neg at h
    obtain ⟨i,hi,h'⟩ := h
    rw [mul_zero]
    exact prod_eq_zero hi (by simp [factor,h'])

theorem invWeight_cancel (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (h : ∀ i ∈ S, admissible i) :
    invWeight q S * (∏ i ∈ S, (poolLaw q i).mass 1) = 1 := by
  unfold invWeight
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  have hp : 0 < secondMass q i := lt_of_lt_of_le (by positivity) (mass_lower hn hq (h _ hi))
  rw [mass_one (feasible hn hq hq'),invMass,inv_mul_cancel₀ hp.ne']

theorem sampleWeight_bounds (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (h : ∀ i ∈ S, admissible i) (hs : S.card ≤ 16) :
    0 ≤ sampleWeight q ω S ∧ sampleWeight q ω S ≤ weightCap q := by
  rw [sampleWeight_eq]
  unfold hit
  split
  · rw [mul_one]
    obtain ⟨ha,hb⟩ := invWeight_bounds hn hq hq' h hs
    exact ⟨zero_le_one.trans ha,hb⟩
  rw [mul_zero]
  exact ⟨le_rfl,(weightCap_pos hq).le⟩

end LargeTrees.Completion

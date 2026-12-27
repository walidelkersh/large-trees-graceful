import LargeTrees.Completion.Weights

/-! D.3 §§2–3. List estimates from Dumas's colour tests. A list item
asks for colour one at its distinct numerical sites. Scaling by the
inverse mass and n^b leaves cardinality divided by n^b in the forecast.
The validity check is deterministic and independent of the draw. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour Filter

structure Query (n : ℕ) (X : Type) where
  domain : Finset X
  need : X → Finset (Draw n)
  degree : ℕ

variable {X : Type} [Fintype X]
def BoundedQuery (T : Query n X) (b : ℕ) :=
  0 < T.degree ∧
  (∀ x ∈ T.domain, (∀ i ∈ T.need x, admissible i) ∧ (T.need x).card ≤ 16) ∧
  ∀ i : Draw n, (T.domain.filter fun x => i ∈ T.need x).card ≤ b*n^(T.degree-1)

def observed (q : ℝ) (ω : Colouring n) (T : Query n X) :=
  ∑ x ∈ T.domain, sampleWeight q ω (T.need x)

def Estimate (q δ : ℝ) (ω : Colouring n) (T : Query n X) :=
  |observed q ω T - T.domain.card| ≤ δ * (n:ℝ)^T.degree

def queryTest (q : ℝ) (T : Query n X) : Survey n X where
  slots := T.need
  want _ _ := 1
  weight x := if x ∈ T.domain then invWeight q (T.need x) / (n:ℝ)^T.degree else 0

def validTest (q : ℝ) (T : Query n X) (b : ℕ) : Survey n X :=
  if BoundedQuery T b then queryTest q T else ⟨fun _ => ∅,fun _ _ => 1,fun _ => 0⟩

variable {T : Query n X} {q δ C : ℝ} {b : ℕ} {ω : Colouring n}

theorem query_score (q : ℝ) (ω : Colouring n) (T : Query n X) :
    score (queryTest q T) ω = observed q ω T / (n:ℝ)^T.degree := by
  simp only [score,queryTest,ite_mul,zero_mul,← sum_filter,filter_univ_mem,observed,
    sampleWeight_eq,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem BoundedQuery.prediction (h : BoundedQuery T b) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) :
    forecast (poolLaw q) (queryTest q T) = (T.domain.card:ℝ)/(n:ℝ)^T.degree := by
  simp only [forecast,queryTest,ite_mul,zero_mul,← sum_filter,filter_univ_mem]
  have he (x) (hx : x ∈ T.domain) :
      invWeight q (T.need x)/(n:ℝ)^T.degree * (∏ i ∈ T.need x, (poolLaw q i).mass 1)
        = 1/(n:ℝ)^T.degree := by
    rw [div_mul_eq_mul_div,invWeight_cancel hn hq hq' (h.2.1 x hx).1]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem query_exposure (q : ℝ) (T : Query n X) (i : Draw n) :
    exposure (queryTest q T) i =
      ∑ x ∈ T.domain.filter (fun x => i ∈ T.need x),
        |invWeight q (T.need x)/(n:ℝ)^T.degree| := by
  simp only [exposure,queryTest,sum_filter]
  conv_rhs => rw [← filter_univ_mem T.domain,sum_filter]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem BoundedQuery.weak (h : BoundedQuery T b) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) :
    WeakInfluence (queryTest q T) (b * weightCap q) := by
  intro i
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (n:ℝ)^T.degree := by positivity
  have hw := weightCap_pos hq
  let R := T.domain.filter fun x => i ∈ T.need x
  have hh (x) (hx : x ∈ R) :
      |invWeight q (T.need x)/(n:ℝ)^T.degree| ≤ weightCap q/(n:ℝ)^T.degree := by
    obtain ⟨ha,hs⟩ := h.2.1 x (mem_filter.mp hx).1
    obtain ⟨h₁,h₂⟩ := invWeight_bounds hn hq hq' ha hs
    rw [abs_of_nonneg (div_nonneg (zero_le_one.trans h₁) hp.le)]
    exact div_le_div_of_nonneg_right h₂ hp.le
  rw [query_exposure]
  refine (sum_le_card_nsmul R _ _ hh).trans ?_
  rw [nsmul_eq_mul]
  have hR : (R.card:ℝ) ≤ b*(n:ℝ)^(T.degree-1) := by exact_mod_cast h.2.2 i
  refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans ?_
  have ht : (n:ℝ)^T.degree = (n:ℝ)^(T.degree-1)*n := by
    rw [← pow_succ,Nat.sub_add_cancel h.1]
  apply le_of_eq
  rw [ht]
  field_simp
  ring

theorem valid_weak (T : Query n X) (b : ℕ) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000) :
    WeakInfluence (validTest q T b) (b * weightCap q) := by
  unfold validTest
  split
  next h => exact h.weak hn hq hq'
  intro i
  have := weightCap_pos hq
  simp [exposure]
  positivity

theorem BoundedQuery.estimate (h : BoundedQuery T b) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (he : |score (validTest q T b) ω - forecast (poolLaw q) (validTest q T b)| ≤ δ) :
    Estimate q δ ω T := by
  rw [validTest,if_pos h,query_score,h.prediction hn hq hq',← sub_div,abs_div] at he
  have hp : (0:ℝ) < (n:ℝ)^T.degree := by
    have : 0 < n := by omega
    positivity
  rw [abs_of_pos hp,div_le_iff₀ hp] at he
  exact he

theorem secure_queries {Y I : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Fintype (I n)]
    (Q : ∀ n, I n → Query n (Y n)) (d : ℕ)
    (hq : 0 < q) (hq' : q < 1/10000) (hd : 0 < δ) (hb : 0 < b)
    (hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ C*(n:ℝ)^d) :
    Secure q (fun n ω => ∀ i, BoundedQuery (Q n i) b → Estimate q δ ω (Q n i)) := by
  have := weightCap_pos hq
  have hw : ∀ᶠ n : ℕ in atTop, ∀ i, WeakInfluence (validTest q (Q n i) b)
      (b * weightCap q) := by
    filter_upwards [eventually_ge_atTop 20] with n hn
    exact fun i => valid_weak (Q n i) b hn hq hq'
  apply (secure_surveys q (fun n i => validTest q (Q n i) b) d (by positivity) hd hs hw).mono
  filter_upwards [eventually_ge_atTop 20] with n hn
  exact fun _ he i h => h.estimate hn hq hq' (he i)

end LargeTrees.Completion

import LargeTrees.Completion.Bounds
import LargeTrees.Completion.Disposal

/-! D.3 §2, endpoint pool size. Adapt Graceful/ColourCounts.sample,
sample_cost and sample_error to the non-identical pool laws. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour Filter

def countSurvey (n : ℕ) : Survey n (Fin n) where
  slots x := {(false,x)}
  want _ _ := 0
  weight x := if x ∈ centralSet n then 1/(n:ℝ) else 0

def CountOK (q δ : ℝ) : Goal := fun n U =>
  |(rows (profile U):ℝ) - q*n| ≤ δ*n

variable {q δ : ℝ} {ω : Colouring n} {A : Finset (Pair n)}

theorem mass_zero (h : Feasible n q) (i : Draw n) : (poolLaw q i).mass 0 = firstMass q i := by simp [poolLaw,h.fit i,threeWay]

theorem mass_one (h : Feasible n q) (i : Draw n) : (poolLaw q i).mass 1 = secondMass q i := by simp [poolLaw,h.fit i,threeWay]

theorem count_weak (n : ℕ) : WeakInfluence (countSurvey n) 1 := by
  rintro ⟨b,x⟩
  cases b <;> simp [exposure,countSurvey]
  all_goals split_ifs <;> first | positivity | exact le_rfl | simp [abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)]

theorem count_score (ω : Colouring n) : score (countSurvey n) ω = (initE ω).card/(n:ℝ) := by
  simp only [score,countSurvey,ite_mul,zero_mul,← sum_filter,filter_univ_mem,← mul_sum]
  simp [hit,initE,div_eq_mul_inv,mul_comm]

theorem count_forecast (hn : 20 ≤ n) (h : Feasible n q) :
    forecast (poolLaw q) (countSurvey n) = 2*q := by
  simp only [forecast,countSurvey,prod_singleton,mass_zero h,ite_mul,zero_mul,← sum_filter,
    filter_univ_mem,← mul_sum]
  have he (i : Fin n) (hi : i ∈ centralSet n) :
      firstMass q (false,i) = 2*(q*n)/(centralSet n).card := by simp [firstMass,uProb,hi]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hc := central_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

theorem count_error (hn : 20 ≤ n) (h : Feasible n q) (ha : IsPairing (initE ω) A)
    (he : |score (countSurvey n) ω - forecast (poolLaw q) (countSurvey n)| ≤ 2*δ) :
    |(A.card:ℝ) - q*n| ≤ δ*n := by
  rw [count_score,count_forecast hn h,ha.card,Nat.cast_mul,Nat.cast_ofNat] at he
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [abs_le] at he ⊢
  have hh := (le_div_iff₀ hn').mp (le_sub_iff_add_le.mp he.1)
  have hh' := (div_le_iff₀ hn').mp (sub_le_iff_le_add.mp he.2)
  constructor <;> linarith only [hh,hh']

theorem secure_count (hq : 0 < q) (hq' : q < 1/10000) (hd : 0 < δ) :
    Secure q (OnPools (CountOK q δ)) := by
  have hs := secure_surveys (I:=fun _ => Unit) q (fun n _ => countSurvey n)
    0 zero_lt_one (show 0 < 2*δ by positivity)
    (C:=1) (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun n _ => count_weak n)
  apply hs.mono
  filter_upwards [eventually_ge_atTop 20] with n hn
  intro ω hw A ha
  unfold CountOK
  rw [rows_resources]
  exact count_error hn (feasible hn hq hq') ha (hw ())

theorem secure_enough (hq : 0 < q) (hq' : q < 1/10000) : Secure q (OnPools (Enough q)) := by
  apply (secure_count hq hq' (show 0 < q/4 by positivity)).mono
  filter_upwards with n
  intro ω hw A ha
  have h := (abs_le.mp (hw A ha)).1
  unfold Enough
  linarith only [h]

end LargeTrees.Completion

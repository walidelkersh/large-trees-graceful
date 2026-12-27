import LargeTrees.Completion.Reduction

/-! D.3 §2. Transfer of polynomially many normalized tests to all nearby
colourings. We use Graceful/Tests.failure_tests, Graceful/Patterns.edits,
and the exponential limit argument of Graceful/GoodDraw.thinning_limit. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour Filter
open scoped Topology

abbrev Colouring (n : ℕ) := Draw n → Hue
abbrev Survey (n : ℕ) (X : Type) := Test (Draw n) Hue X

def Near (ρ : ℝ) (ω σ : Colouring n) :=
  ∃ D : Finset (Draw n), (D.card:ℝ) ≤ ρ*n ∧ ∀ i ∉ D, ω i = σ i

def Reliable {X : Type} [Fintype X] (q ρ δ : ℝ) (ω : Colouring n) (T : Survey n X) :=
  ∀ σ, Near ρ ω σ → |score T σ - forecast (poolLaw q) T| ≤ δ

def WeakInfluence {X : Type} [Fintype X] (T : Survey n X) (B : ℝ) :=
  ∀ i, exposure T i ≤ B / n

def radius (δ B : ℝ) := δ / (2*B)

variable {B C δ ε q ρ ρ' : ℝ} {ω σ τ : Colouring n}
  {X J : Type} [Fintype X] [Fintype J] {T : Survey n X}

theorem Near.mono (h : Near ρ ω σ) (he : ρ ≤ ρ') : Near ρ' ω σ := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D,hD.trans (mul_le_mul_of_nonneg_right he (by positivity)),h⟩

theorem radius_pos (hd : 0 < δ) (hb : 0 < B) : 0 < radius δ B := by unfold radius; positivity

theorem WeakInfluence.reliable (h : WeakInfluence T B) (hn : 0 < n) (hb : 0 < B)
    (he : |score T ω - forecast (poolLaw q) T| < δ/2) : Reliable q (radius δ B) δ ω T := by
  intro σ hs
  obtain ⟨D,hD,heq⟩ := hs
  have hm := (edits (changes_score T) ω σ D heq).trans
    (sum_le_card_nsmul D _ _ (fun i _ => h i))
  rw [nsmul_eq_mul] at hm
  have ha := hm.trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show radius δ B * n * (B/n) = δ/2 by unfold radius;field_simp;ring] at ha
  exact (abs_sub_le _ (score T ω) _).trans (by linarith only [ha,he])

theorem survey_failure (q : ℝ) (S : J → Survey n X) (hn : 0 < n)
    (hb : 0 < B) (hd : 0 < δ) (h : ∀ j, WeakInfluence (S j) B) :
    prob (poolProd n q) (fun ω => ¬ ∀ j, Reliable q (radius δ B) δ ω (S j)) ≤
      Fintype.card J * 2 * Real.exp (-((δ/2)^2) * (2*n) / (2*(2*B)^2)) := by
  have hs : (Fintype.card (Draw n):ℝ) ≤ 2*n := by simp [Draw,RandomTree.Placement.Draw]
  have hh : ∀ j i, exposure (S j) i ≤ (2*B)/(2*n) := by
    intro j i
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact h j i
  refine le_trans ?_ (RandomTree.Restricted.failure_tests (poolLaw q) S
    (by positivity) hs (by positivity) hh (by positivity : 0 < δ/2))
  apply RandomTree.Screen.prob_le
  intro ω hbad ha
  exact hbad (fun j => (h j).reliable hn hb (ha j))

theorem survey_limit (C : ℝ) (d : ℕ) (hb : 0 < B) (hd : 0 < δ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^d * 2 * Real.exp (-((δ/2)^2)*(2*n)/(2*(2*B)^2)))
      atTop (𝓝 0) := by
  let c := (δ/2)^2*2/(2*(2*B)^2)
  have hc : 0 < c := by unfold c; positivity
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (C*2/c^d)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [comp_apply,mul_pow c]
  rw [show -((δ/2)^2)*(2*n)/(2*(2*B)^2) = -(c*n) by unfold c;ring]
  field_simp
  ring

theorem highProb_surveys {Y I : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Fintype (I n)]
    (q : ℝ) (S : ∀ n, I n → Survey n (Y n)) (d : ℕ)
    (hb : 0 < B) (hd : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ C*(n:ℝ)^d)
    (h : ∀ᶠ n : ℕ in atTop, ∀ j, WeakInfluence (S n j) B) :
    HighProb q (fun n ω => ∀ j, Reliable q (radius δ B) δ ω (S n j)) := by
  unfold HighProb
  apply squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _ _) _
    (survey_limit C d hb hd)
  filter_upwards [hs,h,eventually_ge_atTop 1] with n hn hh hn'
  apply (survey_failure q (S n) hn' hb hd hh).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by norm_num))
    (Real.exp_pos _).le

end LargeTrees.Completion

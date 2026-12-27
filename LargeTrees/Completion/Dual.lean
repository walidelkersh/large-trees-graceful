import Graceful.Trimming
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! D.3 §4. Dual form of the diffuse correction. Use Dumas's loads and
box from Graceful/Separation. A direction-wise bound suffices to find
one simultaneous correction by finite-dimensional separation. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function
open scoped Classical
variable {n : ℕ}
open RandomTree.Fractional
variable {I E : Type} [Fintype I] [Fintype E]
def dot {J : Type} [Fintype J] (p y : J → ℝ) : ℝ := ∑ i, y i * p i
def value (A : E → I → ℝ) (p : I → ℝ) (e : E) := dot p (A e)
def variation (A : E → I → ℝ) (p : I → ℝ) := ∑ e, |value A p e|

variable {A : E → I → ℝ} {y p : I → ℝ} {w : E → ℝ} {B r δ : ℝ}

theorem dot_sub (p y z : I → ℝ) : dot p (y-z) = dot p y - dot p z := by simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem sub_dot (p q y : I → ℝ) : dot (p-q) y = dot p y - dot q y := by simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_loads (A : E → I → ℝ) (p : I → ℝ) (w : E → ℝ) :
    dot p (loads A w) = ∑ e, w e * value A p e := by
  simp only [dot,value,load_eq,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem functional_dot (f : (I → ℝ) →L[ℝ] ℝ) : ∃ p, ∀ x, f x = dot p x := by
  refine ⟨fun i => f (basis i),?_⟩
  intro x
  have hh : (∑ i, x i • (basis i : I → ℝ)) = x := by
    funext j
    simp [sum_apply,basis]
  calc
    f x = f (∑ i, x i • (basis i : I → ℝ)) := congrArg f hh.symm
    _ = _ := by simp [dot,map_sum]

theorem box_of_support (h : ∀ p : I → ℝ, ∃ w ∈ box E B, dot p y ≤ dot p (loads A w)) :
    ∃ w ∈ box E B, loads A w = y := by
  let S := (loads A) '' (box E B)
  have hc : Convex ℝ S := (convex_Icc _ _).linear_image (loads A)
  have hs : IsClosed S :=
    (isCompact_Icc.image (loads A).continuous_of_finiteDimensional).isClosed
  suffices y ∈ S from this
  by_contra hy
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hc hs hy
  obtain ⟨p,hp⟩ := functional_dot f
  obtain ⟨w,hw,he⟩ := h p
  have hlt := (hf _ ⟨w,hw,rfl⟩).trans hb
  rw [hp,hp] at hlt
  exact (not_lt_of_ge he) hlt

theorem correct_in_box (hw : ∀ e, r ≤ w e ∧ w e + r ≤ B) (hr : 0 ≤ r)
    (hc : ∀ p, |dot p (y - loads A w)| ≤ r * variation A p) :
    ∃ u ∈ box E B, loads A u = y := by
  apply box_of_support
  intro p
  let u := fun e => w e + (if 0 ≤ value A p e then r else -r)
  have hu : u ∈ box E B := by
    constructor
    · intro e
      change 0 ≤ u e
      unfold u
      split <;> linarith [(hw e).1]
    intro e
    change u e ≤ B
    unfold u
    split <;> linarith [(hw e).2]
  refine ⟨u,hu,?_⟩
  have ht : dot p (loads A u) = dot p (loads A w) + r * variation A p := by
    rw [dot_loads,dot_loads,variation,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    unfold u
    split
    next h => rw [abs_of_nonneg h,add_mul]
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hh := (abs_le.mp (hc p)).2
  rw [dot_sub] at hh
  linarith

theorem dot_abs (h : ∀ i, |y i| ≤ δ) (p : I → ℝ) : |dot p y| ≤ δ * ∑ i, |p i| := by
  rw [dot,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem correct_modulo (hw : ∀ e, r ≤ w e ∧ w e + r ≤ B) (hr : 0 ≤ r)
    (he : ∀ i, |(y - loads A w) i| ≤ δ)
    (hp : ∀ p, ∃ p' : I → ℝ, dot p' (y - loads A w) = 0 ∧
      δ * ∑ i, |p i - p' i| ≤ r * variation A p) :
    ∃ u ∈ box E B, loads A u = y := by
  apply correct_in_box hw hr
  intro p
  obtain ⟨p',h₀,h₁⟩ := hp p
  have h := dot_abs he (p-p')
  rw [sub_dot,h₀,sub_zero] at h
  exact h.trans h₁

end LargeTrees.Completion

import LargeTrees.Rows.Paths
import LargeTrees.Rows.Smooth

/-!
# Copies of sites

Copies `c` of a site `σ c` share its centre. A flow over copies is the walk over sites with the summed weights.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] {m : ℕ}

/-- Kernel of a group of copies with centres in a box. -/
def ker (θ : C → ℝ) (G : ℕ → Finset C) (u : C → Fin (m+1)) (b : ℕ → Finset (Fin (m+1))) (j : ℕ) (_ : Fin (m+1)) (c : C) : ℝ :=
  if c ∈ G j ∧ u c ∈ b j then θ c else 0

variable {θ : C → ℝ} {σ : C → I} {a : I → Fin (m+1)} {G : ℕ → Finset I} {b : ℕ → Finset (Fin (m+1))}

/-- Copies of the sites in a group. -/
def cps (σ : C → I) (G : Finset I) : Finset C := univ.filter fun c => σ c ∈ G

/-- Total weight of the copies of a site. -/
def tw (θ : C → ℝ) (σ : C → I) (i : I) : ℝ := ∑ c, if σ c = i then θ c else 0

omit [Fintype I] in
theorem sum_tw (G : Finset I) (f : I → ℝ) : ∑ i ∈ G, tw θ σ i * f i = ∑ c ∈ cps σ G, θ c * f (σ c) := by
  unfold tw cps
  simp only [sum_mul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : σ c ∈ G
  · rw [if_pos h, sum_eq_single (σ c) (fun i _ hi => by rw [if_neg hi.symm, zero_mul]) (fun h' => absurd h h'), if_pos rfl]
  · rw [if_neg h]
    exact sum_eq_zero fun i hi => by rw [if_neg (fun he => h (by rw [he]; exact hi) : σ c ≠ i), zero_mul]

omit [Fintype I] in
theorem flow_run (s : Fin (m+1)) (j : ℕ) :
    flow (fun c => a (σ c)) (ker θ (fun j => cps σ (G j)) (fun c => a (σ c)) b) (dl s) j = run (tw θ σ) G b a s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext y
    show adv _ _ (flow _ _ (dl s) j) y = push (tw θ σ) (G j) (b j) a (run (tw θ σ) G b a s j) y
    rw [ih]
    unfold push lin
    rw [sum_tw (G j) (fun i => src (b j) (run (tw θ σ) G b a s j) y (a i))]
    unfold adv src ker
    simp only [mul_sum]
    rw [sum_comm]
    unfold cps
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : σ c ∈ G j
    · rw [if_pos h]
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : a (σ c) ∈ b j <;> by_cases h2 : x.val + y.val = 2 * (a (σ c)).val <;> simp [h, h1, h2, mul_comm]
    · rw [if_neg h]
      exact sum_eq_zero fun x _ => by simp [h]
end LargeTrees.Rows

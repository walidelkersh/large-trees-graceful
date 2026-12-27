import LargeTrees.Completion.Model

/-!
D.3 §1. The product distribution is specified by the paper, not an input.
The two probabilities of a label are coordinates of the same three-colour draw.
A non-admissible parameter has a total default law. Eventual admissibility is
part of the conclusion of the completion theorem.
-/

noncomputable section
namespace LargeTrees.Completion
open Finset RandomTree.Colour
open scoped Classical

def centralSet (n : ℕ) : Finset (Fin n) :=
  univ.filter fun x => 45*n ≤ 100*x.val ∧ 100*x.val ≤ 55*n

def lengthSet (n : ℕ) : Finset (Fin n) :=
  univ.filter fun j => 0 < j.val ∧ 5*j.val ≤ 4*n

/-- Repetitions are allowed here. Positivity is a condition on the length pool. -/
def Omega (n : ℕ) : Finset (Inside n) :=
  univ.filter fun x => ∀ i : Fin 5, 5*(gap (x i.castSucc) (x i.succ)).val ≤ 4*n

variable {n : ℕ}
def uProb (q : ℝ) (x : Fin n) : ℝ :=
  if x ∈ centralSet n then 2 * (q * n) / (centralSet n).card else 0

def marginal (f : Inside n → Fin n) (j : Fin n) : ℝ :=
  (((Omega n).filter fun x => f x = j).card : ℝ) / (Omega n).card

def pProb (q : ℝ) (x : Fin n) : ℝ :=
  (q * n) * ∑ i : Fin 6, marginal (fun w => w i) x

def endMarginal (i : Fin 6) (j : Fin n) : ℝ :=
  (∑ a ∈ centralSet n, marginal (fun w => gap a (w i)) j) / (centralSet n).card

def dProb (q : ℝ) (j : Fin n) : ℝ :=
  if j ∈ lengthSet n then
    (q * n) * (endMarginal 0 j + endMarginal 5 j +
      ∑ i : Fin 5, marginal (fun w => gap (w i.castSucc) (w i.succ)) j)
  else 0

def firstMass (q : ℝ) (i : Draw n) := if i.1 then 0 else uProb q i.2
def secondMass (q : ℝ) (i : Draw n) := if i.1 then dProb q i.2 else pProb q i.2
def Fits (a b : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1

structure Feasible (n : ℕ) (q : ℝ) : Prop where
  central : (centralSet n).Nonempty
  tuples : (Omega n).Nonempty
  fit : ∀ i : Draw n, Fits (firstMass q i) (secondMass q i)

/-- Site-dependent variant of RandomTree.Placement.law (Graceful/Trials). -/
def threeWay (a b : ℝ) (h : Fits a b) : Law Hue where
  mass c := if c = 0 then a else if c = 1 then b else 1 - (a+b)
  pos c := by
    split
    · exact h.1
    split
    · exact h.2.1
    exact sub_nonneg_of_le h.2.2
  total := by simp [Hue, RandomTree.Placement.Hue, Fin.sum_univ_succ]; ring

def poolLaw (q : ℝ) (i : Draw n) : Law Hue :=
  if h : Fits (firstMass q i) (secondMass q i) then threeWay _ _ h
  else threeWay 0 0 ⟨le_rfl, le_rfl, by norm_num⟩

def poolProd (n : ℕ) (q : ℝ) : Law (Draw n → Hue) :=
  product (poolLaw q)

def initE (ω : Draw n → Hue) := (centralSet n).filter fun x => ω (false,x) = 0
def initP (ω : Draw n → Hue) := univ.filter fun x => ω (false,x) = 1
def initD (ω : Draw n → Hue) := (lengthSet n).filter fun j => ω (true,j) = 1

def editCost (S T : Finset (Fin n)) : ℕ := ((S \ T) ∪ (T \ S)).card

structure Permitted (ω : Draw n → Hue) (ρ : ℝ) (E P D : Finset (Fin n)) : Prop where
  endpoint : E ⊆ centralSet n
  lengths : D ⊆ lengthSet n
  apart : Disjoint E P
  editE : (editCost (initE ω) E : ℝ) ≤ ρ * n
  editP : (editCost (initP ω) P : ℝ) ≤ ρ * n
  editD : (editCost (initD ω) D : ℝ) ≤ ρ * n

/-- Both adversarial choices are inside the event, after the draw. -/
def CompletionGood (ρ : ℝ) (ω : Draw n → Hue) : Prop :=
  ∀ (E P D : Finset (Fin n)) (A : Finset (Pair n)),
    Permitted ω ρ E P D → IsPairing E A → BalancedParity E A P D →
      Tiled (demand A P D)

end LargeTrees.Completion

import Mathlib.Tactic.DeriveFintype
import Graceful.Trials

/-!
Younso D.3 §§1 and 3. Seven edges with two prescribed ends.
The multiplicity model follows Dumas, Graceful/Tiling.lean, Slot through Tiled.
The bounded distance, coordinate type and colours are Dumas's declarations in
Graceful/Pairs.lean and Graceful/Trials.lean. The endpoint pair is one resource.
-/

noncomputable section
namespace LargeTrees.Completion
open Finset
open scoped Classical

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Inside (n : ℕ) := Fin 6 → Fin n
abbrev Draw := RandomTree.Placement.Draw
abbrev Hue := RandomTree.Placement.Hue
abbrev gap {n : ℕ} := @RandomTree.Placement.length n

inductive Slot (n : ℕ)
  | pair : Pair n → Slot n
  | pos : Fin n → Slot n
  | diff : Fin n → Slot n
  deriving DecidableEq, Fintype

abbrev Bag (n : ℕ) := Slot n → ℕ
variable {n : ℕ}

/-- Read the endpoints as vertices zero and seven. -/
def vertices (p : Pair n) (x : Inside n) : Fin 8 → Fin n :=
  ![p.1, x 0, x 1, x 2, x 3, x 4, x 5, p.2]

/-- The seven *actual* lengths in order, including both boundaries. -/
def edge (p : Pair n) (x : Inside n) (i : Fin 7) : Fin n :=
  gap (vertices p x i.castSucc) (vertices p x i.succ)

def unitSlot (s : Slot n) : Bag n := fun t => if s = t then 1 else 0

def pathBag (p : Pair n) (x : Inside n) : Bag n :=
  unitSlot (.pair p) + (∑ i, unitSlot (.pos (x i))) +
    (∑ i, unitSlot (.diff (edge p x i)))

def demand (A : Finset (Pair n)) (P D : Finset (Fin n)) : Bag n
  | .pair p => if p ∈ A then 1 else 0
  | .pos x => if x ∈ P then 1 else 0
  | .diff d => if d ∈ D then 1 else 0

inductive Tiled : Bag n → Prop
  | empty : Tiled 0
  | path (p : Pair n) (x : Inside n) : Tiled (pathBag p x)
  | add {H K : Bag n} : Tiled H → Tiled K → Tiled (H + K)

structure IsPairing (E : Finset (Fin n)) (A : Finset (Pair n)) : Prop where
  distinct : ∀ p ∈ A, p.1 ≠ p.2
  apart : (A : Set (Pair n)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset (Fin n)))
  cover : A.biUnion (fun p => {p.1, p.2}) = E

structure BalancedParity (E : Finset (Fin n)) (A : Finset (Pair n))
    (P D : Finset (Fin n)) : Prop where
  positions : P.card = 6 * A.card
  lengths : D.card = 7 * A.card
  parity : (∑ d ∈ D, d.val) % 2 = (∑ a ∈ E, a.val) % 2

/-- A stronger-looking, vertex-level interpretation for clients of the tiling. -/
def Covers7 (A : Finset (Pair n)) (P D : Finset (Fin n)) : Prop :=
  ∃ X : Pair n → Inside n,
    (∀ p ∈ A, Function.Injective (vertices p (X p))) ∧
    Set.BijOn (fun z : Pair n × Fin 6 => X z.1 z.2)
      (↑A ×ˢ Set.univ) ↑P ∧
    Set.BijOn (fun z : Pair n × Fin 7 => edge z.1 (X z.1) z.2)
      (↑A ×ˢ Set.univ) ↑D

end LargeTrees.Completion

import LargeTrees.Completion.Model

/-! D.3 equations (1). The bag and sum lemmas adapt Graceful/Profiles.bag_apply,
bag_of_disjoint and Graceful/Tiling.Tiled.sum. Since all lengths here are Fin n,
the sums range over a finite type. The modulo-two invariant is new for seven edges. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def tally (w : Slot n → ℕ) (B : Bag n) := ∑ s, B s * w s

def pairCount (f : Pair n → ℕ) : Slot n → ℕ
  | .pair p => f p
  | _ => 0

def posCount (f : Fin n → ℕ) : Slot n → ℕ
  | .pos x => f x
  | _ => 0

def diffCount (f : Fin n → ℕ) : Slot n → ℕ
  | .diff d => f d
  | _ => 0

def oddPair (p : Pair n) := (p.1.val + p.2.val) % 2
def oddLen (d : Fin n) := d.val % 2
def bag (S : Finset (Slot n)) : Bag n := ∑ s ∈ S, unitSlot s
def resources (A : Finset (Pair n)) (P D : Finset (Fin n)) :=
  (A.image pair ∪ P.image pos) ∪ D.image diff

theorem bag_apply (S : Finset (Slot n)) (s : Slot n) : bag S s = if s ∈ S then 1 else 0 := by
  simp only [bag, sum_apply, unitSlot, sum_ite_eq']

theorem bag_of_disjoint {S T : Finset (Slot n)} (h : Disjoint S T) : bag (S ∪ T) = bag S + bag T := sum_union h

theorem bag_resources (A : Finset (Pair n)) (P D : Finset (Fin n)) : bag (resources A P D) = demand A P D := by
  funext s
  cases s <;> simp [bag_apply, resources, demand]

theorem tally_zero (w : Slot n → ℕ) : tally w 0 = 0 := by simp [tally]

theorem tally_add (w : Slot n → ℕ) (B C : Bag n) : tally w (B+C) = tally w B + tally w C := by simp only [tally, Pi.add_apply, add_mul, sum_add_distrib]

theorem tally_sum {I : Type} (w : Slot n → ℕ) (S : Finset I) (f : I → Bag n) : tally w (∑ i ∈ S, f i) = ∑ i ∈ S, tally w (f i) := by
  simp only [tally, sum_apply, sum_mul]
  exact sum_comm

theorem tally_unit (w : Slot n → ℕ) (s : Slot n) : tally w (unitSlot s) = w s := by
  simp [tally, unitSlot, ite_mul]

theorem tally_bag (w : Slot n → ℕ) (S : Finset (Slot n)) : tally w (bag S) = ∑ s ∈ S, w s := by
  simp only [bag, tally_sum, tally_unit]

theorem tally_path (w : Slot n → ℕ) (p : Pair n) (x : Inside n) : tally w (pathBag p x) = w (.pair p) + (∑ i, w (.pos (x i))) + (∑ i, w (.diff (edge p x i))) := by
  simp only [pathBag, tally_add, tally_sum, tally_unit]

theorem Tiled.sum {I : Type} {s : Finset I} {t : I → Bag n} (h : ∀ i ∈ s, Tiled (t i)) : Tiled (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem gap_parity (a b : Fin n) : oddLen (gap a b) = (a.val+b.val) % 2 := by
  change ((a.val : ℤ) - b.val).natAbs % 2 = _
  omega

theorem edge_parity (p : Pair n) (x : Inside n) : (∑ i, oddLen (edge p x i)) % 2 = oddPair p := by
  let v := vertices p x
  have h (i : Fin 7) : oddLen (edge p x i) =
      ((v i.castSucc).val + (v i.succ).val) % 2 := gap_parity _ _
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, h]
  change (((v 0).val + (v 1).val) % 2 + (((v 1).val + (v 2).val) % 2 +
    (((v 2).val + (v 3).val) % 2 + (((v 3).val + (v 4).val) % 2 +
    (((v 4).val + (v 5).val) % 2 + (((v 5).val + (v 6).val) % 2 +
    ((v 6).val + (v 7).val) % 2)))))) % 2 = ((v 0).val + (v 7).val) % 2
  omega

theorem Tiled.parity {B : Bag n} (h : Tiled B) : tally (diffCount oddLen) B % 2 = tally (pairCount oddPair) B % 2 := by
  induction h with
  | empty => simp [tally_zero]
  | path p x =>
    simpa [tally_path, pairCount, diffCount, oddPair, Nat.mod_mod] using edge_parity p x
  | add _ _ ih ik =>
    rw [tally_add, tally_add]
    exact Nat.ModEq.add ih ik

theorem Tiled.shape {B : Bag n} (h : Tiled B) : ∃ l, tally (pairCount (fun _ => 1)) B = l ∧ tally (posCount (fun _ => 1)) B = 6*l ∧ tally (diffCount (fun _ => 1)) B = 7*l := by
  induction h with
  | empty => exact ⟨0, by simp [tally_zero]⟩
  | path p x => exact ⟨1, by simp [tally_path, pairCount, posCount, diffCount]⟩
  | add _ _ ih ik =>
    obtain ⟨i,h₁,h₂,h₃⟩ := ih
    obtain ⟨j,k₁,k₂,k₃⟩ := ik
    exact ⟨i+j, by simp only [tally_add,h₁,h₂,h₃,k₁,k₂,k₃,mul_add,and_self]⟩

theorem IsPairing.card {E : Finset (Fin n)} {A : Finset (Pair n)} (ha : IsPairing E A) : E.card = 2*A.card := by
  rw [← ha.cover, card_biUnion ha.apart]
  exact (sum_congr rfl (fun p hp => card_pair (ha.distinct p hp))).trans
    (by simp [Nat.mul_comm])

theorem IsPairing.total {E : Finset (Fin n)} {A : Finset (Pair n)} (ha : IsPairing E A) : (∑ a ∈ E, a.val) = ∑ p ∈ A, (p.1.val + p.2.val) := by
  rw [← ha.cover, sum_biUnion ha.apart]
  exact sum_congr rfl (fun p hp => sum_pair (ha.distinct p hp))

theorem demand_eq (A : Finset (Pair n)) (P D : Finset (Fin n)) : demand A P D = (∑ p ∈ A, unitSlot (.pair p)) + (∑ x ∈ P, unitSlot (.pos x)) + (∑ d ∈ D, unitSlot (.diff d)) := by
  funext s
  cases s <;> simp [sum_apply, demand, unitSlot, sum_ite_eq']

theorem sum_mod_two {I : Type} (s : Finset I) (f : I → ℕ) : (∑ i ∈ s, f i % 2) % 2 = (∑ i ∈ s, f i) % 2 :=
  (sum_nat_mod s 2 f).symm

theorem Tiled.balanced {E P D : Finset (Fin n)} {A : Finset (Pair n)} (ha : IsPairing E A) (ht : Tiled (demand A P D)) : BalancedParity E A P D := by
  obtain ⟨l,h₁,h₂,h₃⟩ := ht.shape
  have h := ht.parity
  simp only [demand_eq, tally_add, tally_sum, tally_unit, pairCount, posCount, diffCount,
    sum_const_zero, add_zero, zero_add, sum_const, smul_eq_mul, mul_one] at h₁ h₂ h₃ h
  refine ⟨h₂.trans (by rw [h₁]), h₃.trans (by rw [h₁]), ?_⟩
  rw [ha.total]
  simpa only [oddLen, oddPair, sum_mod_two] using h

end LargeTrees.Completion

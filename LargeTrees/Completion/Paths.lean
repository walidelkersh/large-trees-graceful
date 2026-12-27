import LargeTrees.Completion.Install
import LargeTrees.Completion.Cover
import Graceful.Rounding

/-! D.3 §§2 and 5, the 14-uniform hypergraph for the actual instance.
Adapted from Dumas, Graceful/PathFamily, entry through block,
and Graceful/PathPacking, covered and packed. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Rounding

abbrev Row (n : ℕ) := Pair n × Inside n
abbrev Pin := Fin 6 ⊕ Fin 7
abbrev Role := Unit ⊕ Pin
def num (z : Row n) : Pin → Slot n
  | .inl i => pos (z.2 i)
  | .inr i => diff (edge z.1 z.2 i)
def entry (z : Row n) : Role → Slot n := Sum.elim (fun _ => pair z.1) (num z)
def face (z : Row n) := univ.image (entry z)
def paths (U : Finset (Slot n)) : Finset (Row n) :=
  univ.filter fun z => face z ⊆ U ∧ Injective (entry z)
abbrev PathIn (U : Finset (Slot n)) := ↥(paths U)
def block (U : Finset (Slot n)) (z : PathIn U) := within U (face z.val)
def covered (U : Finset (Slot n)) (M : Finset (PathIn U)) :=
  M.biUnion fun z => face z.val

def Separated (U : Finset (Slot n)) : Prop :=
  ∀ p, pair p ∈ U → ∀ r, pair r ∈ U → p.1 = r.1 ∨ p.2 = r.2 → p = r

variable {U V : Finset (Slot n)}

theorem role_card : Fintype.card Role = 14 := rfl

theorem entry_sum (z : Row n) : (∑ i, unitSlot (entry z i)) = pathBag z.1 z.2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  exact (add_assoc _ _ _).symm

theorem face_bag (z : Row n) (hi : Injective (entry z)) : bag (face z) = pathBag z.1 z.2 := by
  rw [bag,face,sum_image hi.injOn,entry_sum]

theorem legal (z : PathIn U) : face z.val ⊆ U ∧ Injective (entry z.val) := (mem_filter.mp z.property).2

theorem tiled_path (z : PathIn U) : Tiled (bag (face z.val)) := by
  rw [face_bag _ (legal z).2]
  exact .path _ _

theorem path_size (z : PathIn U) : (face z.val).card = 14 := by
  rw [face,card_image_of_injective _ (legal z).2,card_univ,role_card]

theorem block_size (z : PathIn U) : (block U z).card = 14 := (within_card (legal z).1).trans (path_size z)

theorem entry_mem (z : PathIn U) (r : Role) : entry z.val r ∈ U := (legal z).1 (mem_image_of_mem _ (mem_univ r))

theorem pair_mem (z : PathIn U) : pair z.val.1 ∈ U := entry_mem z (.inl ())

theorem Separated.mono (h : Separated U) (hv : V ⊆ U) : Separated V := fun p hp r hr => h p (hv hp) r (hv hr)

theorem IsPairing.separated {E P D : Finset (Fin n)} {A : Finset (Pair n)} (h : IsPairing E A) :
    Separated (resources A P D) := by
  intro p hp r hr he
  simp [resources] at hp hr
  by_contra hne
  have hd := disjoint_left.mp (h.apart hp hr hne)
  rcases he with he|he
  · exact hd (mem_insert_self _ _) (by simp [he])
  exact hd (mem_insert_of_mem (mem_singleton_self _)) (by simp [he])

/-- Disjoint paths cover a tiled set with `14` slots for each path. -/
theorem packed {M : Finset (PathIn U)} (h : Matching (block U) M) :
    covered U M ⊆ U ∧ Tiled (bag (covered U M)) ∧ (covered U M).card = 14*M.card := by
  have apart : ∀ z ∈ M, ∀ y ∈ M, z ≠ y → Disjoint (face z.val) (face y.val) := fun z hz y hy ne => disjoint_left.2 fun i iz iy =>
    disjoint_left.1 (h z hz y hy ne) (mem_filter.2 ⟨mem_univ (⟨i, (legal z).1 iz⟩ : ↥U), iz⟩) (mem_filter.2 ⟨mem_univ _, iy⟩)
  refine ⟨biUnion_subset.2 fun z _ => (legal z).1, ?_, ?_⟩
  · have e : bag (covered U M) = ∑ z ∈ M, bag (face z.val) := sum_biUnion apart
    exact e ▸ Tiled.sum fun z _ => tiled_path z
  · rw [covered, card_biUnion apart, sum_congr rfl fun z _ => path_size z, sum_const, smul_eq_mul, mul_comm]

theorem size_resources {A : Finset (Pair n)} {P D E : Finset (Fin n)} (ha : IsPairing E A)
    (h : U ⊆ resources A P D) : U.card ≤ 3*n := by
  have hz := card_le_card h
  rw [card_resources] at hz
  have hE : E.card ≤ n := by simpa using card_le_univ E
  have hP : P.card ≤ n := by simpa using card_le_univ P
  have hD : D.card ≤ n := by simpa using card_le_univ D
  rw [ha.card] at hE
  omega

theorem companion_of_path (z : PathIn U) {s : Slot n} (hs : s ∈ face z.val) : Companion s ((face z.val).erase s) := by
  refine ⟨by rw [card_erase_of_mem hs,path_size],not_mem_erase _ _,?_⟩
  rw [add_comm,bag_erase hs]
  exact tiled_path z

theorem edges_injective (z : Row n) (hi : Injective (entry z)) : Injective (fun i => edge z.1 z.2 i) := by
  intro i j h
  exact Sum.inr.inj (Sum.inr.inj
    (hi (a₁:=.inr (.inr i)) (a₂:=.inr (.inr j)) (congrArg diff h)))

theorem positions_injective (z : Row n) (hi : Injective (entry z)) : Injective z.2 := by
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj
    (hi (a₁:=.inr (.inl i)) (a₂:=.inr (.inl j)) (congrArg pos h)))

end LargeTrees.Completion

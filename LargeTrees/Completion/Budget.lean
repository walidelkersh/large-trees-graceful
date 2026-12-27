import LargeTrees.Completion.Classes

/-! D.3 §§4–5. Encode the integral correction as a nonnegative
supplement to the amount already spent. In the two-class regime we
only require rows of types (0,0), (0,2), (1,1), as in the paper. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

inductive Form
  | e0 | e2 | o1 | o3
  deriving DecidableEq, Fintype

inductive Mode
  | even | both | odd
  deriving DecidableEq, Fintype

def active : Mode → Form → Bool
  | .even, .e0 | .even, .e2 => true
  | .both, .e0 | .both, .e2 | .both, .o1 => true
  | .odd, .o1 | .odd, .o3 => true
  | _, _ => false

def live : Mode → Part → Bool
  | .even, .op | .odd, .ep => false
  | _, _ => true

def Supported (m : Mode) (v : Inventory) : Prop :=
  ∀ j, live m j = false → v j = 0

abbrev Plan := Form → ℕ
def plan (a b c d : ℕ) : Plan
  | .e0 => a | .e2 => b | .o1 => c | .o3 => d

def combine (a b c d : ℕ) : Inventory
  | .ep => a+b
  | .op => c+d
  | .label => 6*(a+b+c+d)
  | .ed => 7*a+5*b+6*c+4*d
  | .od => 2*b+c+3*d

def typeVec : Form → Inventory
  | .e0 => combine 1 0 0 0
  | .e2 => combine 0 1 0 0
  | .o1 => combine 0 0 1 0
  | .o3 => combine 0 0 0 1

def expand (p : Plan) := combine (p .e0) (p .e2) (p .o1) (p .o3)
def copies (m : Mode) (L : ℕ) : Plan := fun i => if active m i then L else 0
def budget (m : Mode) (L : ℕ) := expand (copies m L)
def jobs (p : Plan) : Finset (Form × ℕ) :=
  univ.biUnion fun t => (range (p t)).image fun i => (t,i)

variable {m : Mode} {L : ℕ} {v w : Inventory}

theorem Supported.mono (h : Supported m v) (hw : w ≤ v) : Supported m w := by
  intro j hj
  exact Nat.eq_zero_of_le_zero ((hw j).trans (h j hj).le)

theorem budget_balanced (m : Mode) (L : ℕ) : Balanced (budget m L) := by
  cases m <;> constructor <;> simp [budget,expand,copies,active,combine,rows] <;> omega

theorem budget_total (m : Mode) (L : ℕ) : total (budget m L) ≤ 42*L := by
  rw [(budget_balanced m L).total]
  cases m <;> simp [rows,budget,expand,copies,active,combine] <;> omega

theorem budget_le (m : Mode) (L : ℕ) (j : Part) : budget m L j ≤ 42*L := by
  apply le_trans _ (budget_total m L)
  unfold total rows
  cases j <;> omega

theorem budget_supported (m : Mode) (L : ℕ) : Supported m (budget m L) := by
  intro j
  cases m <;> cases j <;> simp [live,budget,expand,copies,active,combine]

theorem type_total (t : Form) : total (typeVec t) = 14 := by
  cases t <;> decide

theorem type_exists (m : Mode) (j : Part) (hj : live m j) :
    ∃ t, active m t ∧ 0 < typeVec t j := by
  cases m <;> cases j <;>
    first | contradiction | exact ⟨.e0,by decide⟩ | exact ⟨.e2,by decide⟩ |
      exact ⟨.o1,by decide⟩

theorem sum_forms {α : Type} [AddCommMonoid α] (f : Form → α) :
    (∑ t, f t) = f .e0 + f .e2 + f .o1 + f .o3 := by
  rw [show (univ : Finset Form) = {.e0,.e2,.o1,.o3} by decide]
  simp [add_assoc]

theorem expand_eq (p : Plan) : expand p = ∑ t, p t • typeVec t := by
  rw [sum_forms]
  funext j
  cases j <;> simp [expand,typeVec,combine,smul_eq_mul] <;> ring

theorem job_groups (p : Plan) :
    (↑(univ : Finset Form) : Set Form).PairwiseDisjoint
      (fun t => (range (p t)).image fun i => (t,i)) := by
  intro s _ t _ h
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hx'
  exact h (Prod.mk.inj he).1.symm

theorem card_jobs (p : Plan) : (jobs p).card = p .e0 + p .e2 + p .o1 + p .o3 := by
  rw [jobs, card_biUnion (job_groups p), sum_forms]
  have hi (t : Form) : Injective (fun i : ℕ => (t,i)) := fun _ _ h => (Prod.mk.inj h).2
  simp only [card_image_of_injective _ (hi _),card_range]

theorem jobs_sum (p : Plan) : (∑ i ∈ jobs p, typeVec i.1) = expand p := by
  rw [jobs,sum_biUnion (job_groups p),expand_eq]
  apply sum_congr rfl
  intro t _
  rw [sum_image (show Set.InjOn (fun i : ℕ => (t,i)) _ from fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp

theorem job_pos (p : Plan) {i : Form × ℕ} (hi : i ∈ jobs p) : 0 < p i.1 := by
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hi
  obtain ⟨i,hmem,rfl⟩ := mem_image.mp ht
  exact lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hmem)

theorem supplement (hv : Balanced v) (hm : Supported m v) (hl : 7*rows v ≤ L) :
    ∃ p : Plan, (∀ t, p t ≤ 2*L) ∧ (∀ t, 0 < p t → active m t) ∧
      v + expand p = budget m L := by
  obtain ⟨hp,hd,he⟩ := hv
  unfold rows at hp hd hl
  let u := (v .od + 2*L - v .op)/2
  have hu : 2*u + v .op = v .od + 2*L := by unfold u; omega
  cases m with
  | even =>
    have ho := hm .op rfl
    refine ⟨plan (u-v .ep) (2*L-u) 0 0,?_,?_,?_⟩
    · intro t; cases t <;> simp [plan]; omega
    · intro t; cases t <;> simp [plan,active]
    funext j
    cases j <;> simp [expand,plan,budget,copies,combine,active] <;> omega
  | both =>
    refine ⟨plan (u-v .ep) (2*L-u) (L-v .op) 0,?_,?_,?_⟩
    · intro t; cases t <;> simp [plan] <;> omega
    · intro t; cases t <;> simp [plan,active]
    funext j
    cases j <;> simp [expand,plan,budget,copies,combine,active] <;> omega
  | odd =>
    have ho := hm .ep rfl
    refine ⟨plan 0 0 (u-v .op) (2*L-u),?_,?_,?_⟩
    · intro t; cases t <;> simp [plan]; omega
    · intro t; cases t <;> simp [plan,active]
    funext j
    cases j <;> simp [expand,plan,budget,copies,combine,active] <;> omega

theorem supplement_jobs (hv : Balanced v) (hm : Supported m v) (hl : 7*rows v ≤ L) :
    ∃ S : Finset (Form × ℕ), S.card ≤ 8*L ∧ (∀ i ∈ S, active m i.1) ∧
      v + (∑ i ∈ S, typeVec i.1) = budget m L := by
  obtain ⟨p,hp,ha,h⟩ := supplement hv hm hl
  refine ⟨jobs p,?_,fun i hi => ha _ (job_pos p hi),by rwa [jobs_sum]⟩
  rw [card_jobs]
  have := hp .e0
  have := hp .e2
  have := hp .o1
  have := hp .o3
  omega

end LargeTrees.Completion

import LargeTrees.Completion.Bands
import LargeTrees.Completion.PoolParts

/-! D.3 §3. Match the two unused boundary distances by parity.
The four boundary slots are drawn without replacement. The arithmetic
of compensating paths is the one used in Completion.Switches. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def opposite (j : Fin 2) : Fin 2 := ⟨1-j.val,by omega⟩

def endBits (p : Pair n) (i : Fin 6) :=
  if i = 5 then opposite (bit p.2) else bit p.1

def twins (d e : Fin n) : Fin 2 → Slot n := ![diff d,diff e]

variable {U : Finset (Slot n)} {p r : Pair n} {x : Inside n}

theorem opposite_ne (j : Fin 2) : opposite j ≠ j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [opposite] at h'
  omega

theorem ends_different (hv : ∀ i, bit (x i) = endBits p i) :
    oddLen (gap p.1 (x 0)) ≠ oddLen (gap (x 5) p.2) := by
  have h₀ : bit p.1 = bit (x 0) := by simpa [endBits] using (hv 0).symm
  have h₅ : bit (x 5) ≠ bit p.2 := by
    rw [hv 5,endBits,if_pos rfl]
    exact opposite_ne _
  rw [gap_even _ _ h₀,gap_odd _ _ h₅]
  decide

theorem twins_eq (d e : Fin n) : extras (twins d e) = unitSlot (diff d) + unitSlot (diff e) := by rw [extras,Fin.sum_univ_two]; rfl

theorem twins_grade {d e u v : Fin n} (h₁ : oddLen d = oddLen u) (h₂ : oddLen e = oddLen v) :
    ∀ i, part (twins d e i) = part (twins u v i) ∧ grade (part (twins d e i)) + 1 = 2 := by
  intro i
  fin_cases i
  · exact ⟨diff_part_of_parity h₁,congrArg Nat.succ (diff_grade d)⟩
  exact ⟨diff_part_of_parity h₂,congrArg Nat.succ (diff_grade e)⟩

theorem ends_extras (hp : oddPair p = oddPair r) (hv : ∀ i, bit (x i) = endBits p i) :
    ∃ f g : Fin 2 → Slot n, ends r x = extras f ∧ ends p x = extras g ∧
      ∀ i, part (f i) = part (g i) ∧ grade (part (f i)) + 1 = 2 := by
  rcases ends_match p r x hp (ends_different hv) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨_,_,(twins_eq _ _).symm,(twins_eq _ _).symm,twins_grade h₁.symm h₂.symm⟩
  refine ⟨_,_,(twins_eq _ _).symm,?_,twins_grade h₂.symm h₁.symm⟩
  rw [twins_eq,ends,add_comm]

theorem pair_patch (hp : oddPair p = oddPair r) (hv : ∀ i, bit (x i) = endBits p i)
    (hc : middle x + ends p x + ends r x + unitSlot (pair p) + unitSlot (pair r) ≤ bag U) :
    Patch U 2 2 (pair p) (pair r) (p,x) (r,x) (middle x + ends p x + ends r x) := by
  obtain ⟨f,g,hf,hg,hm⟩ := ends_extras hp hv
  have hj : middle x + extras g + extras f ≤ bag U := by
    rw [← hf,← hg]
    exact le_trans le_self_add (le_trans le_self_add hc)
  refine ⟨hc,f,g,?_,?_,fun i => ⟨(hm i).1,(hm i).2,(extras_distinct hj i i).symm⟩⟩
  · change _ = pathBag p x + extras f
    rw [path_ends,← hf]
    ac_rfl
  change _ = pathBag r x + extras g
  rw [path_ends,← hg]
  ac_rfl

end LargeTrees.Completion

import LargeTrees.Completion.LabelPatch

/-! D.3 §3, the four labels for a length half. Taking the free
parameter in a short band from n/20 keeps every sum in range.
Lengths are Dumas's Graceful/Pairs.length. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def halfway (s v : Fin n) : Fin n := ⟨(s.val+v.val)/2,by omega⟩
def halfGap (s v : Fin n) : Fin n := ⟨(gap s v).val/2,by omega⟩
def rise (p d : Fin n) := asIndex p (p.val+d.val)
def lowBand (n : ℕ) := band n (n/20) 0

structure LengthShape (s v p z y w : Fin n) : Prop where
  left : gap p z = s
  right : gap p y = v
  mid : z.val + y.val = 2*w.val
  height : gap z w = halfGap s v
  zy : z ≠ y
  zp : z ≠ p
  zw : z ≠ w
  yp : y ≠ p
  yw : y ≠ w
  pw : p ≠ w

variable {s v p d : Fin n}

theorem halfGap_val (s v : Fin n) : (halfGap s v).val = ((s.val:ℤ)-v.val).natAbs/2 := rfl

theorem halfway_mem (hs : s ∈ lengthSet n) (hv : v ∈ lengthSet n) :
    halfway s v ∈ lengthSet n := by
  have h := (mem_filter.mp hs).2
  have h' := (mem_filter.mp hv).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [halfway]
  omega

theorem rise_val (hp : p ∈ lowBand n) (hd : d ∈ lengthSet n) :
    (rise p d).val = p.val + d.val := by
  have hb := band_spec hp
  have hd' := (mem_filter.mp hd).2
  exact asIndex_val p (by omega)

theorem length_shape (hs : s ∈ lengthSet n) (hv : v ∈ lengthSet n) (hne : s ≠ v)
    (he : oddLen s = oddLen v) (hp : p ∈ lowBand n) :
    LengthShape s v p (rise p s) (rise p v) (rise p (halfway s v)) := by
  have h₁ := rise_val hp hs
  have h₂ := rise_val hp hv
  have h₃ := rise_val hp (halfway_mem hs hv)
  change (rise p (halfway s v)).val = p.val + (s.val+v.val)/2 at h₃
  have hs' := (mem_filter.mp hs).2.1
  have hv' := (mem_filter.mp hv).2.1
  unfold oddLen at he
  refine ⟨offset_gap _ _ _ h₁.symm,offset_gap _ _ _ h₂.symm,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Fin.ext
    rw [halfGap_val]
    change (((rise p s).val:ℤ) - (rise p (halfway s v)).val).natAbs = _
    rw [h₁,h₃]
    omega
  all_goals omega

theorem light_rise (hd : d ∈ lengthSet n) :
    Light (lowBand n) (fun p => (false,rise p d)) := by
  apply light_of_inj
  intro p hp q hq he
  have h : rise p d = rise q d := congrArg Prod.snd he
  have h₁ := rise_val hp hd
  have h₂ := rise_val hq hd
  rw [h] at h₁
  exact Fin.ext (by omega)

end LargeTrees.Completion

import LargeTrees.Completion.FanLaw
import LargeTrees.Completion.TypeLists

/-! D.3 §3. Hold positions two and four of the six interior
positions fixed. The remaining pair and three free labels can be
decoded from either state. Compare the projection method of
Graceful/Pairs.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

structure Outer (n : ℕ) where
  pair : Pair n
  first : Fin n
  fifth : Fin n
  last : Fin n

def Outer.shell (b : Outer n) (z w : Fin n) :=
  frame b.pair b.first z w b.fifth b.last

def Outer.row (b : Outer n) (z s w : Fin n) : Row n :=
  (b.pair, ![b.first,z,s,w,b.fifth,b.last])

abbrev HalfKey (n : ℕ) := Fin n × Outer n

def readKey (r : Row n) : HalfKey n :=
  (r.2 1,⟨r.1,r.2 0,r.2 4,r.2 5⟩)

def writeRow (middle right : Fin n → Fin n) (i : HalfKey n) : Row n :=
  i.2.row i.1 (middle i.1) (right i.1)

variable {H : Bag n} {a : ℝ} {z w : Fin n} {p : Pair n}
  {ω : Colouring n} {A : Finset (Pair n)}

theorem read_write (middle right : Fin n → Fin n) : LeftInverse readKey (writeRow middle right) :=
  congrFun rfl

theorem writeRow_injective (middle right : Fin n → Fin n) : Injective (writeRow middle right) :=
  (read_write middle right).injective

theorem frame_assemble (H : Bag n) (p : Pair n) (z w b c d : Fin n) (hz : p.1 ≠ z) (hc : c ≠ p.2) :
    H + unitSlot (pos z) + unitSlot (pos w) + unitSlot (Slot.pair p) +
      fan b {p.1,z} + fan c {w} + fan d {c,p.2} =
    H + frame p b z w c d := by
  rw [fan_two _ hz,fan_one,fan_two _ hc,gap_symm z b,gap_symm p.2 d]
  unfold frame
  ac_rfl

theorem Fans.frames (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hA : IsPairing (initE ω) A)
    (hs : PairSupply (poolSlots ω A) a) (hz : pos z ∈ poolSlots ω A)
    (hh : H + unitSlot (pos z) + unitSlot (pos w) ≤ bag (poolSlots ω A))
    (hb : amount H ≤ 32) :
    Many ((a*n)^4) (fun b : Outer n => H + b.shell z w ≤ bag (poolSlots ω A)) := by
  have hpos : 0 ≤ a*n := by positivity
  refine (hs _ hh (by simp [amount_add,amount_unit]; omega)).step Outer.pair (k:=3) hpos ?_
  intro p hp
  have h₁ := hp.push hh
  have hout := hA.outside hp.1
  have hpz : p.1 ≠ z := fun he => hout.1 (he.symm ▸ hz)
  refine (hf _ {p.1,z} 0 h₁ (by simp [amount_add,amount_unit]; omega)
    (card_le_two.trans (by decide))).step Outer.first (k:=2) hpos ?_
  rintro b ⟨_,_,_,h₂⟩
  refine (hf _ {w} 0 h₂ (by simp [amount_add,amount_unit,fan_amount,hpz]; omega)
    (by simp)).step Outer.fifth (k:=1) hpos ?_
  rintro c ⟨_,_,hc,h₃⟩
  have hcp : c ≠ p.2 := fun he => hout.2 (he ▸ hc.1)
  refine (hf _ {c,p.2} 0 h₃ (by simp [amount_add,amount_unit,fan_amount,hpz]; omega)
    (card_le_two.trans (by decide))).step Outer.last (k:=0) hpos ?_
  rintro d ⟨_,_,_,h₄⟩
  rw [frame_assemble _ _ _ _ _ _ _ hpz hcp] at h₄
  rw [pow_zero]
  exact Many.one (x:=⟨p,b,c,d⟩) ⟨rfl,rfl,rfl,rfl,h₄⟩

end LargeTrees.Completion

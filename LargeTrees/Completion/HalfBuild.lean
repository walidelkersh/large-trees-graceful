import LargeTrees.Completion.Frames

/-! D.3 §§3–4. A half supplies an injectively indexed family
for fractional corrections. The joint bound with D lets the second
half avoid the first in the integral construction. In the length
case F is the forced half distance. Compare the chain of switches
in Graceful/Switches.Switch.chain. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def HalfFits (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (s u : Slot n)
    (D : Bag n) (x y : Row n) :=
  leg f g s u x y ∧ ∃ B, Patch U k k s u x y B ∧
    D + B + unitSlot s + unitSlot u ≤ bag U

def HalfCount (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (s u : Slot n)
    (a : ℝ) (D : Bag n) :=
  ∃ X Y : HalfKey n → Row n, Injective X ∧ Injective Y ∧
    Many ((a*n)^5) (fun i => HalfFits U k f g s u D (X i) (Y i))

def CanBuildHalf (U : Finset (Slot n)) (k : ℕ) (f g : Tag n) (s u : Slot n)
    (a : ℝ) (F : Bag n) :=
  ∀ D : Bag n, D + F + unitSlot s + unitSlot u ≤ bag U → amount D ≤ 20 →
    HalfCount U k f g s u a D

variable {a c : ℝ} {U : Finset (Slot n)} {k : ℕ} {f g : Tag n} {s u : Slot n}
  {D F : Bag n} {ω : Colouring n} {A : Finset (Pair n)}

theorem HalfCount.family (h : HalfCount U k f g s u a D) (hc : c ≤ a^5) :
    Family U k k s u (leg f g s u) (c*(n:ℝ)^5) := by
  obtain ⟨X,Y,hx,hy,T,hT,ht⟩ := h
  refine ⟨HalfKey n,T,X,Y,(power_count n hc).trans hT,hx.injOn,hy.injOn,?_⟩
  intro i hi
  obtain ⟨hl,B,hB,_⟩ := ht i hi
  exact ⟨hl,B,hB⟩

theorem HalfCount.select (h : HalfCount U k f g s u a D) (ha : 0 < a) (hn : 0 < n) :
    ∃ B, OnePatch U k k s u B ∧ D + B + unitSlot s + unitSlot u ≤ bag U := by
  obtain ⟨X,Y,_,_,hm⟩ := h
  obtain ⟨i,_,B,hB,hj⟩ := hm.exists_point (by positivity)
  exact ⟨B,⟨X i,Y i,hB⟩,hj⟩

theorem Fans.half_count (hf : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hs : PairSupply (poolSlots ω A) a)
    (m m' r : Fin n → Fin n) (K : Fin n → Bag n)
    (h : Many (a*n) (fun z =>
      pos z ∈ poolSlots ω A ∧
      K z + unitSlot (pos z) + unitSlot (pos (r z)) ≤ bag (poolSlots ω A) ∧
      amount (K z) ≤ 32 ∧
      ∀ b : Outer n, K z + b.shell z (r z) ≤ bag (poolSlots ω A) →
        HalfFits (poolSlots ω A) k f g s u D (b.row z (m z) (r z)) (b.row z (m' z) (r z)))) :
    HalfCount (poolSlots ω A) k f g s u a D := by
  refine ⟨writeRow m r,writeRow m' r,writeRow_injective _ _,writeRow_injective _ _,?_⟩
  refine h.step Prod.fst (k:=4) (by positivity) ?_
  rintro z ⟨hz,hb,hsize,hfit⟩
  apply (hf.frames ha hA hs hz hb hsize).map (fun b => (z,b))
  · exact fun _ _ _ _ he => congrArg Prod.snd he
  exact fun b hshell => ⟨rfl,hfit b hshell⟩

end LargeTrees.Completion

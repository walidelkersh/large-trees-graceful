import LargeTrees.Completion.LengthLists
import LargeTrees.Completion.Regimes

/-! D.3 §§2–4. Join the four secure tests, then specialize to
any pairing and any mode with the specified active pair counts.
The secure tests use Dumas's Graceful/Tests.failure_tests via
Completion.Survey. The eventual threshold argument follows
Graceful/UniformCompletion.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def listRate (a : ℝ) := min a (min (a^5) (min (a^6) (a^7)))

variable {q a κ : ℝ} {ω : Colouring n} {A : Finset (Pair n)} {m : Mode}

theorem listRate_pos (ha : 0 < a) : 0 < listRate a := by unfold listRate; positivity

theorem Fans.lists (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hk : 2*a ≤ κ) (hb : 64 ≤ a*n)
    (hl : PairTests labelScan a n ω) (ho : PairTests offsetScan a n ω)
    (ht : PairTests pivotScan a n ω) (h : LargePairs (poolSlots ω A) m κ) :
    Lists (poolSlots ω A) m (listRate a) := by
  have h₁ : listRate a ≤ a := min_le_left _ _
  have h₅ : listRate a ≤ a^5 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : listRate a ≤ min (a^6) (a^7) := (min_le_right _ _).trans (min_le_right _ _)
  have hp := h.pair_supply hk hb
  exact ⟨hf.dense_types ha hA (by linarith) h (hm.trans (min_le_right _ _)),
    ⟨_,_,hf.label_lists ha hn hA hp hl h₁ h₅⟩,
    ⟨_,_,hf.length_lists ha hn hA hp ho ht h₁ h₅⟩,
    hf.pair_lists ha hA (hm.trans (min_le_left _ _))⟩

theorem list_law (hq : 0 < q) (hq' : q < 1/10000) : ListLaw q := by
  intro κ hκ
  let a := min (κ/2) (lineRate q)
  have ha : 0 < a := lt_min (by positivity) (lineRate_pos hq)
  have ha' : a ≤ lineRate q := min_le_right _ _
  have hk : 2*a ≤ κ := by linarith only [show a ≤ κ/2 from min_le_left _ _]
  have hh : ∀ᶠ n : ℕ in atTop, 64 ≤ a*n :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha).eventually
      (eventually_ge_atTop _)
  have hscan (T : ScanPair) := secure_pair_tests T hq hq' ha ha'
  refine ⟨listRate a,listRate_pos ha,?_⟩
  apply ((secure_fans hq hq' ha ha').and ((hscan labelScan).and
    ((hscan offsetScan).and (hscan pivotScan)))).mono
  filter_upwards [eventually_ge_atTop 200,hh] with n hn hb
  rintro ω ⟨hf,hl,ho,ht⟩ A hA m h
  exact Fans.lists (hf A hA) ha hn hA hk hb hl ho ht h

end LargeTrees.Completion

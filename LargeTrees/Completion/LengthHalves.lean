import LargeTrees.Completion.LabelHalves
import LargeTrees.Completion.LengthPatch

/-! D.3 §3. The pivot test will already reserve the half-distance.
At fixed terminals only four label tests remain. Each is injective
on the free band, so the same bound as for reflected labels applies. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def offsetAsk (s v : Fin n) : Fin 4 → Fin n → Draw n :=
  ![fun p => (false,p), fun p => (false,rise p s),
    fun p => (false,rise p v), fun p => (false,rise p (halfway s v))]

def offsetScan : ScanPair := fun n s v => scan (lowBand n) univ (offsetAsk s v)

variable {s v p : Fin n} {H : Bag n} {U : Finset (Slot n)}
  {a : ℝ} {ω : Colouring n} {A : Finset (Pair n)}

theorem offset_wide (hn : 200 ≤ n) (hs : s ∈ lengthSet n) (hv : v ∈ lengthSet n) :
    Wide (offsetScan n s v) := by
  unfold offsetScan lowBand
  refine wide_tuple _ (band_large hn (by omega) _) (by decide) ?_
  intro i
  fin_cases i
  · exact light_pos _
  · exact light_rise hs
  · exact light_rise hv
  exact light_rise (halfway_mem hs hv)

theorem offset_requests (h : LengthShape s v p (rise p s) (rise p v) (rise p (halfway s v)))
    (hh : H ≤ bag U)
    (hr : ∀ i ∈ (offsetScan n s v).asks p, InRange i → FreeAt U H (drawSlot i)) :
    pos p ∈ U ∧ lengthCore H (rise p s) (rise p v) + unitSlot (pos p) +
      unitSlot (pos (rise p (halfway s v))) ≤ bag U := by
  have hv (i : Fin 4) := hr _ (scan_mem (D:=lowBand n) (offsetAsk s v) p (mem_univ i))
  have h₀ : FreeAt U H (pos p) := hv 0 (fun he => False.elim (Bool.false_ne_true he))
  have h₁ : FreeAt U H (pos (rise p s)) := hv 1 (fun he => False.elim (Bool.false_ne_true he))
  have h₂ : FreeAt U H (pos (rise p v)) := hv 2 (fun he => False.elim (Bool.false_ne_true he))
  have h₃ : FreeAt U H (pos (rise p (halfway s v))) :=
    hv 3 (fun he => False.elim (Bool.false_ne_true he))
  refine ⟨h₀.1,push_four hh h₁ h₂ h₀ h₃ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals simp [h.zy,h.zp,h.zw,h.yp,h.yw,h.pw]

theorem Fans.length_half (hf : Fans (poolSlots ω A) a) (ha : 0 < a) (hn : 200 ≤ n)
    (hA : IsPairing (initE ω) A) (hp : PairSupply (poolSlots ω A) a)
    (ht : PairTests offsetScan a n ω) (hs : s ∈ lengthSet n) (hv : v ∈ lengthSet n)
    (hne : s ≠ v) (he : oddLen s = oddLen v) :
    CanBuildHalf (poolSlots ω A) 1 lengthTag otherLength (diff s) (diff v) a (halfSlot s v) := by
  intro D hh hd
  let H := D + halfSlot s v + unitSlot (diff s) + unitSlot (diff v)
  refine hf.half_count ha hA hp (fun p => rise p s) (fun p => rise p v)
    (fun p => rise p (halfway s v)) (fun p => lengthCore H (rise p s) (rise p v)) ?_
  have hb : amount H ≤ 64 := by simp [H,halfSlot,amount_add,amount_unit]; omega
  apply (ht s v (offset_wide hn hs hv) A H ∅ hh hb (by simp)).mono
  rintro p ⟨hp',_,hr⟩
  have h := length_shape hs hv hne he hp'
  obtain ⟨hm,hc⟩ := offset_requests h hh hr
  refine ⟨hm,hc,?_,h.patch⟩
  simp [lengthCore,H,halfSlot,amount_add,amount_unit]
  omega

end LargeTrees.Completion

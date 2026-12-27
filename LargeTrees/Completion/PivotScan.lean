import LargeTrees.Completion.LabelScan
import LargeTrees.Completion.Offsets

/-! D.3 §3. Choose the same-parity pivot on a band from n/3.
Then each forced half-distance is strictly smaller than the pivot.
The two forced distances agree only at the midpoint of the two
terminals. Recover the sign with Graceful/Pairs.oriented. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def pivotBand (s : Fin n) := band n (n/3) (bit s)

def pivotAsk (s t : Fin n) : Fin 3 → Fin n → Draw n :=
  ![fun v => (true,v), fun v => (true,halfGap s v), fun v => (true,halfGap t v)]

def pivotScan : ScanPair := fun _ s t => scan (pivotBand s) univ (pivotAsk s t)

variable {s t v x y : Fin n}

theorem pivot_parity (hv : v ∈ pivotBand s) : oddLen s = oddLen v := (band_spec hv).2.2.symm

theorem pivot_allowed (hn : 200 ≤ n) (hv : v ∈ pivotBand s) : v ∈ lengthSet n := by
  have hb := band_spec hv
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem halfGap_lt_pivot (hn : 200 ≤ n) (hv : v ∈ pivotBand s) (ht : t ∈ lengthSet n) :
    (halfGap t v).val < v.val := by
  have hb := band_spec hv
  have h := (mem_filter.mp ht).2
  rw [halfGap_val]
  omega

theorem twice_halfGap (he : oddLen s = oddLen v) : (gap s v).val = 2*(halfGap s v).val := by
  unfold oddLen at he
  rw [halfGap_val]
  change ((s.val:ℤ) - v.val).natAbs = _
  omega

theorem gap_of_halfGap (hx : oddLen s = oddLen x) (hy : oddLen t = oddLen y)
    (h : halfGap s x = halfGap t y) : gap s x = gap t y := by
  apply Fin.ext
  rw [twice_halfGap hx,twice_halfGap hy,h]

theorem halves_apart (hne : s ≠ t) (he : oddLen s = oddLen t) (hv : v ∈ pivotBand s)
    (hm : v ≠ halfway s t) : halfGap s v ≠ halfGap t v := by
  intro hh
  have hg := gap_of_halfGap (pivot_parity hv) (he.symm.trans (pivot_parity hv)) hh
  have ha := congrArg Fin.val hg
  change ((s.val:ℤ)-v.val).natAbs = ((t.val:ℤ)-v.val).natAbs at ha
  apply hm
  exact Fin.ext (by change v.val = (s.val+t.val)/2; omega)

theorem light_halfGap (he : oddLen s = oddLen t) :
    Light (pivotBand s) (fun v => (true,halfGap t v)) := by
  apply light_of_sign (fun v => decide (t ≤ v))
  intro x hx y hy h hs
  have hh : halfGap t x = halfGap t y := congrArg Prod.snd h
  have hg := gap_of_halfGap (he.symm.trans (pivot_parity hx)) (he.symm.trans (pivot_parity hy)) hh
  have hi := RandomTree.Placement.oriented hg hs
  exact Fin.ext (by omega)

theorem pivot_wide (hn : 200 ≤ n) (he : oddLen s = oddLen t) :
    Wide (pivotScan n s t) := by
  unfold pivotScan pivotBand
  refine wide_tuple _ (band_large hn (by omega) _) (by decide) ?_
  intro i
  fin_cases i
  · exact light_of_inj (fun _ _ _ _ h => congrArg Prod.snd h)
  · exact light_halfGap (s:=s) rfl
  exact light_halfGap he

end LargeTrees.Completion

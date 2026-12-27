import LargeTrees.Completion.Bands
import LargeTrees.Completion.FreeBags
import LargeTrees.Completion.ScanCost

/-! D.3 §3. Extend an arbitrary partial row by one central label
and the distances to at most three distinct neighbours. The only
coincidences of two of these distances occur at their midpoint.
The numerical distance is Graceful/Pairs.length. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def fan (x : Fin n) (S : Finset (Fin n)) :=
  unitSlot (pos x) + ∑ z ∈ S, unitSlot (diff (gap z x))

def midValues (S : Finset (Fin n)) :=
  (S ×ˢ S).image (fun p => (⟨(p.1.val+p.2.val)/2,by omega⟩ : Fin n))

def fanAsk : Option (Fin n) → Fin n → Draw n
  | none, x => (false,x)
  | some z, x => (true,gap z x)

def fanScan (S : Finset (Fin n)) (j : Fin 2) : Scan n :=
  scan (band n (n/2) j) (insert none (S.image some)) fanAsk

def Fans (U : Finset (Slot n)) (a : ℝ) :=
  ∀ (H : Bag n) (S : Finset (Fin n)) (j : Fin 2), H ≤ bag U →
    amount H ≤ 64 → S.card ≤ 3 →
    Many (a*n) (fun x => x ∈ centralSet n ∧ bit x = j ∧
      FreeAt U H (pos x) ∧ H + fan x S ≤ bag U)

variable {a : ℝ} {U : Finset (Slot n)} {H : Bag n} {S : Finset (Fin n)}
  {x : Fin n} {ω : Colouring n} {A : Finset (Pair n)} {j : Fin 2}

theorem fan_amount (x : Fin n) (S : Finset (Fin n)) : amount (fan x S) = 1 + S.card := by rw [fan,amount_add,amount_unit,amount_units]

theorem midValues_small (hs : S.card ≤ 3) : (midValues S).card ≤ 64 := by
  refine card_image_le.trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul hs hs).trans (by decide)

theorem fan_injective (hx : x ∉ midValues S) :
    Set.InjOn (fun z => diff (gap z x)) S := by
  intro y hy z hz he
  have h := congrArg Fin.val (Slot.diff.inj he)
  change ((y.val : ℤ)-x.val).natAbs = ((z.val : ℤ)-x.val).natAbs at h
  by_contra hne
  apply hx
  exact mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,
    Fin.ext (by change (y.val+z.val)/2 = x.val; omega)⟩

theorem push_fan (hh : H ≤ bag U) (hx : x ∉ midValues S)
    (hp : FreeAt U H (pos x)) (hd : ∀ z ∈ S, FreeAt U H (diff (gap z x))) :
    H + fan x S ≤ bag U := by
  rw [fan,← add_assoc]
  exact push_units S _ (hp.push hh) (fun z hz => (hd z hz).after (by simp))
    (fan_injective hx)

theorem fan_wide (hn : 200 ≤ n) (hs : S.card ≤ 3) (j : Fin 2) : Wide (fanScan S j) := by
  apply wide_scan _ _ (band_large hn (by omega) j)
  · refine (card_insert_le _ _).trans ?_
    have : (S.image some).card ≤ 3 := card_image_le.trans hs
    omega
  rintro (_|z) _
  · exact light_pos _
  exact light_gap _ z

theorem Filled.fan_choices (hn : 200 ≤ n) (hh : H ≤ bag (poolSlots ω A))
    (ha : amount H ≤ 64) (hs : S.card ≤ 3) (hf : Filled (fanScan S j) ω a) :
    Many (a*n) (fun x => x ∈ centralSet n ∧ bit x = j ∧
      FreeAt (poolSlots ω A) H (pos x) ∧ H + fan x S ≤ bag (poolSlots ω A)) := by
  apply (hf A H (midValues S) hh ha (midValues_small hs)).mono
  rintro x ⟨hb,hx,hr⟩
  have hc := band_central hn (show x ∈ band n (n/2) j from hb)
  have hp : FreeAt (poolSlots ω A) H (pos x) :=
    hr _ (scan_mem fanAsk x (mem_insert_self _ _)) (by simp [InRange,fanAsk])
  refine ⟨hc,bit_band hb,hp,push_fan hh hx hp ?_⟩
  intro z hz
  refine hr _ (scan_mem fanAsk x (mem_insert_of_mem (mem_image_of_mem some hz))) ?_
  intro _
  change 5*(gap z x).val ≤ 4*n
  rw [gap_symm]
  exact central_distance hc z

end LargeTrees.Completion

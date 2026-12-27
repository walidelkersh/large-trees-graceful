import LargeTrees.Completion.Patches
import LargeTrees.Completion.Supplies

/-! D.3 §3, from the prescribed row templates to the integral switches.
Disjointness is tested before allocating the lower-grade switches.
The composition uses Graceful/Switches.Switch.chain adapted in Switches. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def OnePatch (U : Finset (Slot n)) (k l : ℕ) (s t : Slot n) (A : Bag n) :=
  ∃ x y, Patch U k l s t x y A

def TwoPatches (U : Finset (Slot n)) (k l : ℕ) (s t : Slot n) (D : Bag n) :=
  ∃ u A B, OnePatch U k l s u A ∧ OnePatch U k l t u B ∧
    D = A + B + unitSlot u ∧ D + unitSlot s + unitSlot t ≤ bag U

def Offers (U : Finset (Slot n)) (k : ℕ)
    (P : Finset (Slot n) → Slot n → Slot n → Bag n → Prop) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k → s ≠ t → ∃ D, P U s t D

def Templates (U : Finset (Slot n)) :=
  Offers U 0 (fun V => TwoPatches V 0 0) ∧
  Offers U 1 (fun V => TwoPatches V 1 1) ∧
  Offers U 2 (fun V => OnePatch V 2 2)

variable {U V : Finset (Slot n)} {m k l b r a : ℕ} {A D : Bag n} {s t : Slot n}
  {P : Finset (Slot n) → Slot n → Slot n → Bag n → Prop}

theorem TwoPatches.finish (h : TwoPatches U k l s t D) (hv : U ⊆ V)
    (he : ∀ j, j+1 = k → Exchange V m j b) :
    Make V m (l*b+l*b) (fun H => Switch (D+H) s t) := by
  obtain ⟨u,A,B,⟨x,y,hx⟩,⟨v,w,hv'⟩,rfl,_⟩ := h
  apply ((hx.mono hv).finish he).seq
  intro J hj
  apply ((hv'.mono hv).finish he).map
  intro K hk
  convert hj.chain hk.symm using 1
  ac_rfl

theorem TwoPatches.size (h : TwoPatches U k l s t D) : amount D = 27 + 2*l := by
  obtain ⟨u,A,B,⟨x,y,hx⟩,⟨v,w,hv⟩,rfl,_⟩ := h
  rw [amount_add,amount_unit,amount_add,hx.size,hv.size]
  omega

theorem After.exchange_of_offers (h : After U m (fun V => Offers V k P))
    (hf : ∀ V ⊆ U, ∀ s t D, P V s t D →
      D + unitSlot s + unitSlot t ≤ bag V ∧ amount D ≤ a ∧
        Make U m r (fun H => Switch (D+H) s t)) :
    Exchange U m k (a+r) := by
  intro s hs t ht he hk hn
  have h' : Make U m a (fun D => Make U m r (fun H => Switch (D+H) s t)) := by
    intro B hb
    let T := (B.erase s).erase t
    have hc : T.card ≤ m := card_erase_le.trans (card_erase_le.trans (by omega))
    have hs' : s ∈ U \ T := mem_sdiff.mpr ⟨hs,by simp [T]⟩
    have ht' : t ∈ U \ T := mem_sdiff.mpr ⟨ht,by simp [T]⟩
    obtain ⟨D,hD⟩ := h T hc s hs' t ht' he hk hn
    obtain ⟨h₁,h₂,h₃⟩ := hf _ sdiff_subset s t D hD
    obtain ⟨X,hu,rfl⟩ := extract_fresh h₁ B (Subset.refl _)
    exact ⟨X,by rwa [amount_bag] at h₂,hu,h₃⟩
  exact h'.seq (fun _ hi => hi)

theorem After.two_patches (h : After U m (fun V => Offers V k (fun W => TwoPatches W k l)))
    (he : ∀ j, j+1 = k → Exchange U m j b) :
    Exchange U m k (27+2*l+(l*b+l*b)) := by
  apply h.exchange_of_offers
  intro V hv s t D hh
  refine ⟨?_,hh.size.le,hh.finish hv he⟩
  obtain ⟨_,_,_,_,_,_,hd⟩ := hh
  exact hd

theorem After.one_patch (h : After U m (fun V => Offers V k (fun W => OnePatch W k l)))
    (he : ∀ j, j+1 = k → Exchange U m j b) :
    Exchange U m k (13+l+l*b) := by
  apply h.exchange_of_offers
  rintro V hv s t D ⟨x,y,hh⟩
  exact ⟨hh.1,hh.size.le,(hh.mono hv).finish he⟩

theorem grade_lt (s : Slot n) : grade (part s) < 3 := by cases part s <;> decide

theorem After.exchange (h : After U m Templates)
    (s) (hs : s ∈ U) (t) (ht : t ∈ U) (he : part s = part t) (hn : s ≠ t) :
    Make U m 181 (fun H => Switch H s t) := by
  have h₀ : Exchange U m 0 27 :=
    (h.mono (fun _ _ hv => hv.1)).two_patches (b:=0) (by intros; omega)
  have h₁ : Exchange U m 1 83 :=
    (h.mono (fun _ _ hv => hv.2.1)).two_patches (b:=27)
      (fun j hj => by rw [show j = 0 by omega]; exact h₀)
  have h₂ : Exchange U m 2 181 :=
    (h.mono (fun _ _ hv => hv.2.2)).one_patch (b:=83)
      (fun j hj => by rw [show j = 1 by omega]; exact h₁)
  have hh := grade_lt s
  interval_cases hk : grade (part s)
  · exact (h₀ s hs t ht he hk hn).weaken (by decide)
  · exact (h₁ s hs t ht he hk hn).weaken (by decide)
  exact h₂ s hs t ht he hk hn

end LargeTrees.Completion

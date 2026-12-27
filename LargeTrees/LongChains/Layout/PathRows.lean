import LargeTrees.LongChains.Boundary.BundlePackets
import LargeTrees.LongChains.Contacts.PathLoads
import LargeTrees.LongChains.Layout.Marks

/-!
# Class 4: path rows of a layout

`paV`: the row `r` of a bundle type is the piece of three packets from place `po r` on of the unit `pu r`; the middle one is the centre of `pathB`.
**`path_pk`**: such rows are bundles in the sense of `BunPk`, given the field `bst` of `Lay.Rl` and gaps between them.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Γ Ix 𝔹 J₁ : Type} {F : UF X}

/-- Place of a packet in the path: tip, centre, tip. -/
def pps : Option Bool → ℕ
  | some false => 0
  | none => 1
  | some true => 2

theorem pps_lt (i : Option Bool) : pps i ≤ 2 := by rcases i with _ | _ | _ <;> decide
theorem pps_inj {i j : Option Bool} (h : pps i = pps j) : i = j := by rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> first | rfl | exact absurd h (by decide)

/-- Packets of a path row. -/
def paV (F : UF X) (pu : 𝔹 → X) (po : 𝔹 → ℕ) (r : 𝔹) (i _σ : Option Bool) : F.P := F.pk (pu r) (po r + pps i)

/-- Links of a path row. -/
def paL (F : UF X) [Nonempty F.Lk] (pu : 𝔹 → X) (po : 𝔹 → ℕ) (r : 𝔹) (e : Bool) : F.Lk :=
  Classical.epsilon fun l => F.la l = .inr (F.pk (pu r) (po r + if e then 1 else 0)) ∧ F.lb l = F.pk (pu r) (po r + (if e then 1 else 0) + 1)

/-- **The path rows are bundles.** -/
theorem path_pk [Nonempty F.Lk] {Y : Lay X R Γ Ix 𝔹 J₁} {pu : 𝔹 → X} {po : 𝔹 → ℕ} (h0 : ∀ r, 1 ≤ po r ∧ po r + 3 ≤ F.len (pu r)) (hj : ∀ r r', pu r = pu r' → r = r' ∨ po r + 3 < po r' ∨ po r' + 3 < po r)
    (st : ∀ r i, ∃ j σ, Y.st (paV F pu po r i none) = .b r j σ) (con : ∀ y c, F.up y = some (.inl c) → Y.st (F.pk y 0) = .g ∨ Y.st (F.pk y 0) = .z ∨ ∃ r, Y.st (F.pk y 0) = .m r) :
    BunPk F.la F.lb pathB.bun (paV F pu po) (paL F pu po) := by
  have hl : ∀ r e, F.la (paL F pu po r e) = .inr (F.pk (pu r) (po r + if e then 1 else 0)) ∧ F.lb (paL F pu po r e) = F.pk (pu r) (po r + (if e then 1 else 0) + 1) := fun r e => by
    refine Classical.epsilon_spec (p := fun l : F.Lk => F.la l = .inr (F.pk (pu r) (po r + if e then 1 else 0)) ∧ F.lb l = F.pk (pu r) (po r + (if e then 1 else 0) + 1)) ?_
    have h1 := (h0 r).2
    exact UF.lk_of (F := F) (.inl ⟨pu r, po r + if e then 1 else 0, by split_ifs <;> omega, rfl, rfl⟩)
  have no : ∀ {i : Option Bool} {σ : Option Bool}, (σ ≠ none → pathB.bun.ce i) → σ = none := fun h => by_contra fun h1 => (h h1 : False)
  have pin : ∀ {r r' : 𝔹} {i i' : Option Bool}, F.pk (pu r) (po r + pps i) = F.pk (pu r') (po r' + pps i') → r = r' ∧ i = i' := fun {r r' i i'} h => by
    have h1 := pps_lt i; have h2 := pps_lt i'; have h3 := (h0 r).2; have h4 := (h0 r').2
    obtain ⟨h5, h6⟩ := UF.pk_inj (F := F) (by omega) (by omega) h
    rcases hj r r' h5 with rfl | h7 | h7
    · exact ⟨rfl, pps_inj (by omega)⟩
    · omega
    · omega
  refine ⟨fun r r' i i' σ σ' h h' e => ?_, fun l c r i σ hc h e => ?_, fun e => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩, fun r e => ?_, fun l r i σ r' j τ h h' h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := pin e
    exact ⟨h1, h2, (no h).trans (no h').symm⟩
  · obtain ⟨y, h1, h2⟩ := UF.la_inl hc
    obtain ⟨_, _, h3⟩ := st r i
    have e : F.lb l = paV F pu po r i none := e
    rw [← e, h2] at h3
    rcases con y c h1 with h4 | h4 | ⟨_, h4⟩ <;> rw [h4] at h3 <;> cases h3
  · obtain ⟨h1, h2⟩ := hl r e
    cases e
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩
  · have h1 : F.la l = .inr (F.pk (pu r) (po r + pps i)) := h1
    have h2 : F.lb l = F.pk (pu r') (po r' + pps j) := h2
    have b1 := pps_lt i; have b2 := pps_lt j; have b3 := (h0 r).2; have b4 := h0 r'
    have h3 := UF.la_inr.1 h1
    rw [h2] at h3
    have h5 : 0 < po r' + pps j := by omega
    obtain ⟨k, hk⟩ : ∃ k, po r' + pps j = k + 1 := ⟨po r' + pps j - 1, by omega⟩
    rw [hk] at h3
    have h6 := (UF.par_mid (by omega)).1 h3
    obtain ⟨h7, h8⟩ := UF.pk_inj (F := F) (by omega) (by omega) h6
    rcases hj r r' h7 with rfl | h9 | h9
    · refine ⟨r, decide (pps i = 1), UF.lb_inj ?_⟩
      rw [(hl r _).2, h2]
      congr 1
      have h10 : pps j = pps i + 1 := by omega
      have h11 : pps i = 0 ∨ pps i = 1 := by omega
      rcases h11 with h11 | h11 <;> rw [h10, h11] <;> simp
    · omega
    · omega
end LargeTrees.LongChains

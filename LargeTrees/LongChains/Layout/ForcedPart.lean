import LargeTrees.LongChains.Labelling.ForcedPartBounds
import LargeTrees.LongChains.Layout.Positions

/-!
# Classes 3/4: the forced part of a layout

`Lay.Fz`: the packets with the property `Zs` (forced packets that are no hubs labelled in advance, see `LongChains/Layout/PrelabelledHubs`) are the tip (first packet of the unit `F.x₀`), `s+3` consecutive packets of this unit from place `zo` on, the spikes `su i` (units with one packet and a contact) and their sides at the places `so i σ` of the unit `F.x₀`.
**`Lay.Fz.fst`**: labels of the forced part (`Fst`, `mz` and the tip) from `odd_part`; `Lay.Fz.card`: at most `4s+4` packets.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X Γ : Type} {F : UF X}

/-- Packets of the forced part. -/
def fzW (F : UF X) (zo : ℕ) (so : ℕ → Bool → ℕ) (su : ℕ → X) : Fx → F.P
  | .t => F.pk F.x₀ 0
  | .z k => F.pk F.x₀ (zo+k)
  | .g i none => F.pk (su i) 0
  | .g i (some σ) => F.pk F.x₀ (so i σ)

/-- Forced part of a layout. -/
structure Lay.Fz (F : UF X) (Zs : F.P → Prop) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) (s c zo : ℕ) (so : ℕ → Bool → ℕ) (su : ℕ → X) (ct : ℕ → ℤ) : Prop where
  z2 : 2 ≤ zo ∧ zo + s + 3 < F.len F.x₀
  so1 : ∀ i < s, ∀ σ, zo + s + 4 ≤ so i σ ∧ so i σ + 1 < F.len F.x₀
  so2 : ∀ i < s, ∀ σ, ∀ i' < s, ∀ σ', so i σ ≤ so i' σ' + 1 → so i' σ' ≤ so i σ + 1 → i = i' ∧ σ = σ'
  st0 : ∀ k < F.len F.x₀, Zs (F.pk F.x₀ k) ↔ k = 0 ∨ (zo ≤ k ∧ k ≤ zo+s+2) ∨ ∃ i σ, fok s c (.g i none) ∧ k = so i σ
  st1 : ∀ x k, x ≠ F.x₀ → k < F.len x → (Zs (F.pk x k) ↔ ∃ i, fok s c (.g i none) ∧ x = su i)
  s1 : ∀ i < s, F.len (su i) = 1 ∧ F.up (su i) = some (.inl (ct i))
  s2 : ∀ i < s, ∀ i' < s, su i = su i' → i = i'
  gd : ∀ γ, Zs (ctr γ) → ∃ i, fok s c (.g i none) ∧ ctr γ = F.pk (su i) 0 ∧ ∃ τ, sd γ τ = F.pk F.x₀ (so i true) ∧ sd γ (!τ) = F.pk F.x₀ (so i false)

namespace Lay.Fz
variable {Zs : F.P → Prop} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {s c zo : ℕ} {so : ℕ → Bool → ℕ} {su : ℕ → X} {ct : ℕ → ℤ} (fz : Lay.Fz F Zs ctr sd s c zo so su ct)
include fz

theorem ne0 {i : ℕ} (hi : i < s) : su i ≠ F.x₀ := fun h => by
  have h1 := (F.top _).2 h; rw [(fz.s1 i hi).2] at h1; cases h1

theorem mem [Fintype X] (v : F.P) : v ∈ (univ.filter fun v : F.P => Zs v) ↔ ∃ p, fok s c p ∧ fzW F zo so su p = v := by
  rw [mem_filter, and_iff_right (mem_univ _)]
  obtain ⟨h2, h3⟩ := fz.z2
  constructor
  · intro h
    obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex v
    by_cases hx : x = F.x₀
    · subst hx
      rcases (fz.st0 k hk).1 h with rfl | ⟨h1, h4⟩ | ⟨i, σ, h1, rfl⟩
      · exact ⟨.t, trivial, rfl⟩
      · refine ⟨.z (k-zo), (by omega : k - zo ≤ s+2), ?_⟩
        show F.pk F.x₀ (zo+(k-zo)) = _; rw [Nat.add_sub_cancel' h1]
      · exact ⟨.g i (some σ), h1, rfl⟩
    · obtain ⟨i, h1, rfl⟩ := (fz.st1 x k hx hk).1 h
      have := (fz.s1 i h1.1).1
      exact ⟨.g i none, h1, by obtain rfl : k = 0 := by omega
                               rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases p with _ | k | ⟨i, _ | σ⟩
    · exact (fz.st0 0 (F.pos _)).2 (.inl rfl)
    · have hp : k ≤ s+2 := hp
      exact (fz.st0 _ (by omega)).2 (.inr (.inl ⟨by omega, by omega⟩))
    · exact (fz.st1 _ 0 (fz.ne0 hp.1) (F.pos _)).2 ⟨i, hp, rfl⟩
    · exact (fz.st0 _ (by have := fz.so1 i hp.1 σ; omega)).2 (.inr (.inr ⟨i, σ, hp, rfl⟩))

theorem inj {p p' : Fx} (h : fok s c p) (h' : fok s c p') (e : fzW F zo so su p = fzW F zo so su p') : p = p' := by
  obtain ⟨h2, h3⟩ := fz.z2
  have aux : ∀ {k k' : ℕ}, k < F.len F.x₀ → k' < F.len F.x₀ → F.pk F.x₀ k = F.pk F.x₀ k' → k = k' := fun a b e => (UF.pk_inj a b e).2
  rcases p with _ | k | ⟨i, _ | σ⟩ <;> rcases p' with _ | k' | ⟨i', _ | σ'⟩
  · rfl
  · have h' : k' ≤ s+2 := h'
    have := aux (F.pos _) (by omega) e; omega
  · exact absurd (congrArg Sigma.fst e).symm (fz.ne0 h'.1)
  · have h4 := fz.so1 i' h'.1 σ'; have := aux (F.pos _) (by omega) e; omega
  · have h : k ≤ s+2 := h
    have := aux (by omega) (F.pos _) e; omega
  · have h : k ≤ s+2 := h
    have h' : k' ≤ s+2 := h'
    have := aux (by omega) (by omega) e; rw [show k = k' by omega]
  · exact absurd (congrArg Sigma.fst e).symm (fz.ne0 h'.1)
  · have h : k ≤ s+2 := h
    have h4 := fz.so1 i' h'.1 σ'; have := aux (by omega) (by omega) e; omega
  · exact absurd (congrArg Sigma.fst e) (fz.ne0 h.1)
  · exact absurd (congrArg Sigma.fst e) (fz.ne0 h.1)
  · rw [fz.s2 i h.1 i' h'.1 (congrArg Sigma.fst e)]
  · exact absurd (congrArg Sigma.fst e) (fz.ne0 h.1)
  · have h4 := fz.so1 i h.1 σ; have := aux (by omega) (F.pos _) e; omega
  · have h' : k' ≤ s+2 := h'
    have h4 := fz.so1 i h.1 σ; have := aux (by omega) (by omega) e; omega
  · exact absurd (congrArg Sigma.fst e).symm (fz.ne0 h'.1)
  · have h4 := fz.so1 i h.1 σ; have h5 := fz.so1 i' h'.1 σ'
    have := aux (by omega) (by omega) e
    obtain ⟨rfl, rfl⟩ := fz.so2 i h.1 σ i' h'.1 σ' (by omega) (by omega); rfl

/-- Sides of forced gadgets are forced. -/
theorem gz (γ : Γ) (h : Zs (ctr γ)) (σ : Bool) : Zs (sd γ σ) := by
  obtain ⟨i, h1, -, τ, h2, h3⟩ := fz.gd γ h
  have k : ∀ ρ, Zs (F.pk F.x₀ (so i ρ)) := fun ρ => (fz.st0 _ (by have := fz.so1 i h1.1 ρ; omega)).2 (.inr (.inr ⟨i, ρ, h1, rfl⟩))
  by_cases h4 : σ = τ
  · rw [h4, h2]; exact k _
  · rw [show σ = !τ by cases σ <;> cases τ <;> simp_all, h3]; exact k _

/-- **Size of the forced part.** -/
theorem card [Fintype X] : (univ.filter fun v : F.P => Zs v).card ≤ 4*s+4 := by
  let T : Finset Fx := {.t} ∪ ((range (s+3)).image .z ∪ ((range s) ×ˢ (univ : Finset (Option Bool))).image fun p => .g p.1 p.2)
  have h1 : (univ.filter fun v : F.P => Zs v) ⊆ T.image (fzW F zo so su) := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := (fz.mem v).1 hv
    refine mem_image_of_mem _ ?_
    rcases p with _ | k | ⟨i, o⟩
    · exact mem_union_left _ (mem_singleton_self _)
    · have hp : k ≤ s+2 := hp
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_range.2 (by omega))))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(i, o), mem_product.2 ⟨mem_range.2 hp.1, mem_univ _⟩, rfl⟩))
  refine (card_le_card h1).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  have h2 := card_union_le ((range (s+3)).image Fx.z) (((range s) ×ˢ (univ : Finset (Option Bool))).image fun p => Fx.g p.1 p.2)
  have h3 : ((range (s+3)).image Fx.z).card ≤ s+3 := card_image_le.trans (card_range _).le
  have h4 : (((range s) ×ˢ (univ : Finset (Option Bool))).image fun p => Fx.g p.1 p.2).card ≤ s*3 := card_image_le.trans (by rw [card_product, card_range]; rfl)
  rw [card_singleton]; omega

/-- **Labels of the forced part**, with the list of the labels in `Y₀`. -/
theorem fst' [Fintype X] {H X₀ X₂ y : ℕ} {x : ℕ → ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (hH : 4*s + 8 ≤ H) (hct : ∀ i < s, (ct i - x i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x i ∧ x i + X₀ + 1 ≤ H) (hX : s < X₀)
    (gap : ∀ i < s, ∀ j < s, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) (half : (∀ i < s, 2*x i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x i) (hy : s < y ∧ y + s < H) (hy' : ∀ i, fok s c (.g i none) → y ≠ x i ∧ y ≠ H - x i ∧ y ≠ H - 1 - x i) :
    ∃ q o, ∃ Y₀ : Finset ℕ, Fst H s X₀ X₂ y o Y₀ ∅ ∅ F.la F.lb (univ.filter fun v => Zs v) q ∧ Y₀.card ≤ 3*s ∧ q (F.pk F.x₀ 0) = y ∧
      (∀ γ, ctr γ ∈ (univ.filter fun v : F.P => Zs v) → (∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H)) ∧ (∀ i, fok s c (.g i none) → q (F.pk (su i) 0) = x i) ∧
      ∀ w ∈ Y₀, ∃ i < s, w = x i ∨ w = H - x i ∨ w = H - 1 - x i := by
  obtain ⟨h2, h3⟩ := fz.z2
  have ex : ∀ k < s+2, ∃ l, F.la l = .inr (fzW F zo so su (.z k)) ∧ F.lb l = fzW F zo so su (.z (k+1)) := fun k hk => UF.lk_of (.inl ⟨F.x₀, zo+k, by omega, rfl, rfl⟩)
  have lkc : ∀ i < s, ∃ l, F.la l = .inl (ct i) ∧ F.lb l = F.pk (su i) 0 := fun i hi => by
    refine ⟨⟨F.pk (su i) 0, fun h => fz.ne0 hi (congrArg Sigma.fst h)⟩, ?_, rfl⟩
    show (if (F.pk (su i) 0).2.1 = 0 then (match F.up (su i) with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) else _) = _
    rw [UF.pk_snd (F.pos _), if_pos rfl, (fz.s1 i hi).2]
  have ex' : ∀ k, ∃ l, k < s+2 → F.la l = .inr (fzW F zo so su (.z k)) ∧ F.lb l = fzW F zo so su (.z (k+1)) := fun k => by
    by_cases hk : k < s+2
    · obtain ⟨l, h⟩ := ex k hk; exact ⟨l, fun _ => h⟩
    · exact ⟨(ex 0 (by omega)).choose, fun h => absurd h hk⟩
  have lkc' : ∀ i, ∃ l, i < s → F.la l = .inl (ct i) ∧ F.lb l = F.pk (su i) 0 := fun i => by
    by_cases hi : i < s
    · obtain ⟨l, h⟩ := lkc i hi; exact ⟨l, fun _ => h⟩
    · exact ⟨(ex 0 (by omega)).choose, fun h => absurd h hi⟩
  choose ed hed using ex'
  choose sl hsl using lkc'
  have stz : ∀ v : F.P, v ∈ (univ.filter fun v : F.P => Zs v) → Zs v := fun v h => (mem_filter.1 h).2
  have hl : ∀ l, Ins F.la F.lb (univ.filter fun v : F.P => Zs v) l → (∃ k < s+2, l = ed k) ∨ ∃ i, fok s c (.g i none) ∧ l = sl i := by
    rintro l ⟨hA, hB⟩
    have hB := stz _ hB
    rcases e : F.la l with a | u
    · obtain ⟨y', h4, h5⟩ := UF.la_inl e
      have hne : y' ≠ F.x₀ := fun h => by have h6 := (F.top _).2 h; rw [h4] at h6; cases h6
      rw [h5] at hB
      obtain ⟨i, h6, rfl⟩ := (fz.st1 y' 0 hne (F.pos _)).1 hB
      exact .inr ⟨i, h6, UF.lb_inj (h5.trans (hsl i h6.1).2.symm)⟩
    · have hu := stz _ (hA u e)
      rcases UF.la_inr.1 e with ⟨x', k, hk, rfl, e2⟩ | ⟨x', y', hy1, rfl, e2⟩ <;> rw [e2] at hB
      · by_cases hx' : x' = F.x₀
        · subst hx'
          have a1 := (fz.st0 k (by omega)).1 hu
          have a2 := (fz.st0 _ hk).1 hB
          have : zo ≤ k ∧ k < zo+s+2 := by
            rcases a1 with rfl | ⟨a1, a1'⟩ | ⟨i, σ, a1, rfl⟩
            · rcases a2 with a2 | ⟨a2, -⟩ | ⟨i, σ, a2, a3⟩
              · omega
              · omega
              · have := fz.so1 i a2.1 σ; omega
            · rcases a2 with a2 | ⟨a2, a3⟩ | ⟨i, σ, a2, a3⟩
              · omega
              · omega
              · have := fz.so1 i a2.1 σ; omega
            · have b1 := fz.so1 i a1.1 σ
              rcases a2 with a2 | ⟨a2, a3⟩ | ⟨i', σ', a2, a3⟩
              · omega
              · omega
              · obtain ⟨rfl, rfl⟩ := fz.so2 i a1.1 σ i' a2.1 σ' (by omega) (by omega); omega
          refine .inl ⟨k-zo, by omega, UF.lb_inj (e2.trans (Eq.trans ?_ (hed (k-zo) (by omega)).2.symm))⟩
          show F.pk F.x₀ (k+1) = F.pk F.x₀ (zo+(k-zo+1)); rw [show zo+(k-zo+1) = k+1 by omega]
        · obtain ⟨i, h6, rfl⟩ := (fz.st1 x' k hx' (by omega)).1 hu
          have := (fz.s1 i h6.1).1; omega
      · exfalso
        by_cases hx' : y' = F.x₀
        · rw [(F.top _).2 hx'] at hy1; cases hy1
        · obtain ⟨i, h6, rfl⟩ := (fz.st1 y' 0 hx' (F.pos _)).1 hB
          rw [(fz.s1 i h6.1).2] at hy1; cases hy1
  obtain ⟨q, p1, p2, p3, p4⟩ := odd_part (x := x) (y := y) (ct := ct) fz.mem (fun p p' h h' e => fz.inj h h' e) hc hH (ed := ed) (fun k hk => .inl (hed k hk)) (sl := sl) (fun i hi => ⟨(hsl i hi.1).1, (hsl i hi.1).2, hct i hi.1⟩) hl
    (fun i hi => by have := hx i hi; omega) gap half hy hy'
  obtain ⟨o, ho⟩ := Fst.of_odd (X := X₀) (X₂ := X₂) (y := y) (x := x) fz.mem hc p1 p2 p3 p4 hx
  refine ⟨q, o, _, ho, ?_, p2 .t trivial, fun γ hγ => ?_, fun i hi => p2 (.g i none) hi, fun w hw => ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))).trans ?_)
    rw [card_range]; omega
  · obtain ⟨i, h4, h5, τ, h6, h7⟩ := fz.gd γ (stz _ hγ)
    have e1 : q (F.pk (su i) 0) = x i := p2 (.g i none) h4
    have e2 : q (F.pk F.x₀ (so i true)) = H - x i := p2 (.g i (some true)) h4
    have e3 : q (F.pk F.x₀ (so i false)) = H - 1 - x i := p2 (.g i (some false)) h4
    have := hx i h4.1
    refine ⟨τ, ?_, ?_⟩
    · rw [h6, h5, e1, e2]; omega
    · rw [h7, h5, e1, e3]; omega
  · rcases mem_union.1 hw with h | h
    · obtain ⟨i, h1, rfl⟩ := mem_image.1 h; exact ⟨i, mem_range.1 h1, .inl rfl⟩
    · rcases mem_union.1 h with h | h
      · obtain ⟨i, h1, rfl⟩ := mem_image.1 h; exact ⟨i, mem_range.1 h1, .inr (.inl rfl)⟩
      · obtain ⟨i, h1, rfl⟩ := mem_image.1 h; exact ⟨i, mem_range.1 h1, .inr (.inr rfl)⟩

/-- **Labels of the forced part.** -/
theorem fst [Fintype X] {H X₀ X₂ y : ℕ} {x : ℕ → ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s) (hH : 4*s + 8 ≤ H) (hct : ∀ i < s, (ct i - x i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x i ∧ x i + X₀ + 1 ≤ H) (hX : s < X₀)
    (gap : ∀ i < s, ∀ j < s, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) (half : (∀ i < s, 2*x i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x i) (hy : s < y ∧ y + s < H) (hy' : ∀ i, fok s c (.g i none) → y ≠ x i ∧ y ≠ H - x i ∧ y ≠ H - 1 - x i) :
    ∃ q o, ∃ Y₀ : Finset ℕ, Fst H s X₀ X₂ y o Y₀ ∅ ∅ F.la F.lb (univ.filter fun v => Zs v) q ∧ Y₀.card ≤ 3*s ∧ q (F.pk F.x₀ 0) = y ∧
      (∀ γ, ctr γ ∈ (univ.filter fun v : F.P => Zs v) → (∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H)) ∧ ∀ i, fok s c (.g i none) → q (F.pk (su i) 0) = x i := by
  obtain ⟨q, o, Y₀, a1, a2, a3, a4, a5, -⟩ := fz.fst' (X₂ := X₂) hc hH hct hx hX gap half hy hy'
  exact ⟨q, o, Y₀, a1, a2, a3, a4, a5⟩
end Lay.Fz
end LargeTrees.LongChains

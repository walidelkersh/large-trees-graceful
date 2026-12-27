import LargeTrees.LongChains.Contacts.SiteEdges
import LargeTrees.LongChains.Contacts.SiteTies

/-!
# Class 4: contacts in the order of the labels of their sites

`con_sched`: the first site (`none`) comes first, the other sites in the order of their offsets; the contacts are dealt out site by site. The offset stays a small part of the depth.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Sites in the order of their offsets. -/
theorem site_enum {Θ : Type} (Cs : Finset Θ) (off : Θ → ℕ) (hinj : Set.InjOn off Cs) :
    ∃ en : ℕ → Option Θ, en 0 = none ∧ (∀ j, 1 ≤ j → j ≤ Cs.card → ∃ θ ∈ Cs, en j = some θ ∧ (Cs.filter fun s' => off s' ≤ off θ).card = j) ∧ ∀ θ ∈ Cs, ∃ j, 1 ≤ j ∧ j ≤ Cs.card ∧ en j = some θ := by
  have hr : ∀ θ ∈ Cs, ∀ θ' ∈ Cs, (Cs.filter fun s' => off s' ≤ off θ).card = (Cs.filter fun s' => off s' ≤ off θ').card → θ = θ' := by
    have key : ∀ θ ∈ Cs, ∀ θ' ∈ Cs, off θ < off θ' → (Cs.filter fun s' => off s' ≤ off θ).card < (Cs.filter fun s' => off s' ≤ off θ').card := fun θ _ θ' h' h =>
      card_lt_card (ssubset_iff_of_subset (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans h.le⟩) |>.2 ⟨θ', mem_filter.2 ⟨h', le_rfl⟩, fun hx => absurd (mem_filter.1 hx).2 (not_le.2 h)⟩)
    intro θ h θ' h' e
    rcases lt_trichotomy (off θ) (off θ') with g | g | g
    · exact absurd e (key θ h θ' h' g).ne
    · exact hinj h h' g
    · exact absurd e (key θ' h' θ h g).ne'
  have him : Cs.image (fun θ => (Cs.filter fun s' => off s' ≤ off θ).card) = Icc 1 Cs.card := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨θ, h, rfl⟩ := mem_image.1 hj
      exact mem_Icc.2 ⟨card_pos.2 ⟨θ, mem_filter.2 ⟨h, le_rfl⟩⟩, card_filter_le _ _⟩
    · rw [card_image_of_injOn fun θ h θ' h' e => hr θ h θ' h' e, Nat.card_Icc]; omega
  have ex : ∀ j, ∃ o : Option Θ, (j = 0 → o = none) ∧ (1 ≤ j → j ≤ Cs.card → ∃ θ ∈ Cs, o = some θ ∧ (Cs.filter fun s' => off s' ≤ off θ).card = j) := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ Cs.card
    · obtain ⟨θ, h1, h2⟩ := mem_image.1 (him ▸ mem_Icc.2 h)
      exact ⟨some θ, fun h3 => by omega, fun _ _ => ⟨θ, h1, rfl, h2⟩⟩
    · exact ⟨none, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose en h1 h2 using ex
  refine ⟨en, h1 0 rfl, h2, fun θ h => ?_⟩
  have h3 := mem_Icc.1 (him ▸ mem_image_of_mem (fun θ => (Cs.filter fun s' => off s' ≤ off θ).card) h)
  obtain ⟨θ', h4, h5, h6⟩ := h2 _ h3.1 h3.2
  exact ⟨_, h3.1, h3.2, by rw [h5, hr θ' h4 θ h h6]⟩

/-- **Contacts in the order of the labels.** `K s`: contacts at the site `s`, `off`: offsets of the sites, `Q₀`: offset of the first site. -/
theorem con_sched {Θ X : Type} (Cs : Finset Θ) (off : Θ → ℕ) (hinj : Set.InjOn off Cs) (K : Option Θ → Finset X) (dj : ∀ s s' x, x ∈ K s → x ∈ K s' → s = s') {B S T Q₀ : ℕ} (hB : ∀ s ∈ insertNone Cs, B ≤ (K s).card) (hSB : S + 1 ≤ B)
    (hQ : Q₀ ≤ 1) (h1 : ∀ s ∈ Cs, Q₀ ≤ off s) (h2 : ∀ s ∈ Cs, off s ≤ 1 + S*(Cs.filter fun s' => off s' ≤ off s).card) (hT : T ≤ ∑ s ∈ insertNone Cs, (K s).card) :
    ∃ (q : ℕ → ℕ) (st : ℕ → Option Θ) (cu : ℕ → X), Monotone q ∧ (∀ t, 1 ≤ t → q t ≤ t) ∧ (∀ t, (q t : ℝ) ≤ (S:ℝ)/B*t + 1) ∧
      (∀ t < T, st t ∈ insertNone Cs ∧ cu t ∈ K (st t) ∧ q t = (st t).elim Q₀ off) ∧ ∀ t < T, ∀ t' < T, cu t = cu t' → t = t' := by
  obtain ⟨en, e0, e1, e2⟩ := site_enum Cs off hinj
  have B0 : 0 < B := by omega
  have enC : ∀ j ≤ Cs.card, en j ∈ insertNone Cs := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [e0]; exact none_mem_insertNone
    · obtain ⟨θ, h3, h4, -⟩ := e1 j h hj; rw [h4]; exact some_mem_insertNone.2 h3
  have eni : ∀ j ≤ Cs.card, ∀ j' ≤ Cs.card, en j = en j' → j = j' := fun j hj j' hj' h => by
    rcases Nat.eq_zero_or_pos j with rfl | g <;> rcases Nat.eq_zero_or_pos j' with rfl | g'
    · rfl
    · obtain ⟨θ, -, h4, -⟩ := e1 j' g' hj'; rw [e0, h4] at h; cases h
    · obtain ⟨θ, -, h4, -⟩ := e1 j g hj; rw [e0, h4] at h; cases h
    · obtain ⟨θ, -, h4, h5⟩ := e1 j g hj; obtain ⟨θ', -, h4', h5'⟩ := e1 j' g' hj'
      rw [h4, h4'] at h; cases h; exact h5.symm.trans h5'
  -- offsets
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ → ℕ, Q = fun j => (en (min j Cs.card)).elim Q₀ off := ⟨_, rfl⟩
  have Qm : Monotone Q := fun j j' hj => by
    rw [hQd]; dsimp only
    rcases Nat.eq_zero_or_pos (min j Cs.card) with g | g
    · rw [g, e0]
      rcases Nat.eq_zero_or_pos (min j' Cs.card) with g' | g'
      · rw [g', e0]
      · obtain ⟨θ, h3, h4, -⟩ := e1 _ g' (min_le_right _ _); rw [h4]; exact h1 θ h3
    · obtain ⟨θ, h3, h4, h5⟩ := e1 _ g (min_le_right _ _)
      obtain ⟨θ', h3', h4', h5'⟩ := e1 (min j' Cs.card) (by omega) (min_le_right _ _)
      rw [h4, h4']; show off θ ≤ off θ'
      by_contra h
      have h6 : (Cs.filter fun s' => off s' ≤ off θ').card < (Cs.filter fun s' => off s' ≤ off θ).card :=
        card_lt_card ((ssubset_iff_of_subset fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans (not_le.1 h).le⟩).2 ⟨θ, mem_filter.2 ⟨h3, le_rfl⟩, fun hx => h (mem_filter.1 hx).2⟩)
      rw [h5, h5'] at h6; omega
  have Qb : ∀ j, Q j ≤ 1 + S*j := fun j => by
    rw [hQd]; dsimp only
    rcases Nat.eq_zero_or_pos (min j Cs.card) with g | g
    · rw [g, e0]; show Q₀ ≤ _; omega
    · obtain ⟨θ, h3, h4, h5⟩ := e1 _ g (min_le_right _ _)
      rw [h4]; exact (h2 θ h3).trans (by rw [h5]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _)
  -- numbers of contacts
  obtain ⟨s, hsd⟩ : ∃ s : ℕ → ℕ, s = fun j => if j ≤ Cs.card then (K (en j)).card else B := ⟨_, rfl⟩
  have sB : ∀ j, B ≤ s j := fun j => by
    rw [hsd]; dsimp only; split_ifs with h
    · exact hB _ (enC j h)
    · exact le_rfl
  have sv : ∀ j ≤ Cs.card, s j = (K (en j)).card := fun j hj => by rw [hsd]; exact if_pos hj
  have hs : ∀ j, 0 < s j := fun j => B0.trans_le (sB j)
  obtain ⟨a1, a2, a3⟩ := sched_rate hs sB B0 hSB Qm Qb
  have hsum : ∑ j ∈ range (Cs.card+1), s j = ∑ x ∈ insertNone Cs, (K x).card := by
    refine sum_bij (fun j _ => en j) (fun j hj => enC j (by have := mem_range.1 hj; omega)) (fun j hj j' hj' h => eni j (by have := mem_range.1 hj; omega) j' (by have := mem_range.1 hj'; omega) h) (fun x hx => ?_) fun j hj => ?_
    · rcases x with _ | θ
      · exact ⟨0, mem_range.2 (by omega), e0⟩
      · obtain ⟨j, -, h4, h5⟩ := e2 θ (some_mem_insertNone.1 hx); exact ⟨j, mem_range.2 (by omega), h5⟩
    · rw [hsd]; dsimp only; rw [if_pos (by have := mem_range.1 hj; omega)]
  have hsite : ∀ t < T, siteOf s hs t ≤ Cs.card := fun t ht => by
    by_contra! h
    have h3 : ∑ j ∈ range (Cs.card+1), s j ≤ ∑ j ∈ range (siteOf s hs t), s j := sum_le_sum_of_subset (range_mono h)
    have h4 := siteOf_ge (s := s) (hs := hs) t; omega
  -- contacts of one site
  obtain ⟨x₀, -⟩ := card_pos.1 (B0.trans_le (hB none none_mem_insertNone))
  have gex : ∀ x, ∃ g : ℕ → X, ∀ i < (K x).card, g i ∈ K x ∧ ∀ i' < (K x).card, g i = g i' → i = i' := fun x => by
    refine ⟨fun i => if h : i < (K x).card then ((K x).equivFin.symm ⟨i, h⟩).1 else x₀, fun i hi => ⟨?_, fun i' hi' h => ?_⟩⟩
    · dsimp only; rw [dif_pos hi]; exact ((K x).equivFin.symm ⟨i, hi⟩).2
    · dsimp only at h; rw [dif_pos hi, dif_pos hi'] at h
      exact congrArg Fin.val ((K x).equivFin.symm.injective (Subtype.ext h))
  choose g hg using gex
  have br : ∀ t < T, branchOf s hs t < (K (en (siteOf s hs t))).card := fun t ht => by
    have h3 := branch_lt (s := s) (hs := hs) t
    have h4 : s (siteOf s hs t) = (K (en (siteOf s hs t))).card := sv _ (hsite t ht)
    omega
  refine ⟨fun t => Q (siteOf s hs t), fun t => en (siteOf s hs t), fun t => g (en (siteOf s hs t)) (branchOf s hs t), a1, a2, a3, fun t ht => ⟨enC _ (hsite t ht), (hg _ _ (br t ht)).1, ?_⟩, fun t ht t' ht' h => ?_⟩
  · rw [hQd]; dsimp only; rw [min_eq_left (hsite t ht)]
  · have h3 := (hg _ _ (br t ht)).1; have h4 := (hg _ _ (br t' ht')).1
    have h : g (en (siteOf s hs t)) (branchOf s hs t) = g (en (siteOf s hs t')) (branchOf s hs t') := h
    have h5 := dj _ _ _ h3 (h ▸ h4)
    have h6 := eni _ (hsite t ht) _ (hsite t' ht') h5
    refine branch_inj (hs := hs) h6 ((hg _ _ (br t ht)).2 _ ?_ ?_)
    · rw [h5]; exact br t' ht'
    · rw [h]; rw [h5]

end LargeTrees.LongChains

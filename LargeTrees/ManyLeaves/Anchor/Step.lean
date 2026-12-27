import LargeTrees.ManyLeaves.Anchor.Terminal

/-!
# Anchor: the generic seed step

New vertices `N1` get labels `α (lab v) * y + β (lab v)` (affine in one fresh parameter `y`);
new vertices `N2` take the pending `H` of a deleted entry `inh v ∈ Del`. Pending entries `Del` are
removed; entries `Add` are added with `H = α (hk k) * y + β (hk k)` and any `T`. The caller gives
the label function `F y` and the local balance; freshness comes from `fresh`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

set_option maxHeartbeats 800000 in
/-- **Generic seed step.** -/
theorem Good.step (hg : Good s par h st) (N1 N2 Del Add K : Finset ℕ)
    (hN1 : ∀ v ∈ N1, v ≠ 0 ∧ v < s ∧ v ∉ st.Lb) (hN2 : ∀ v ∈ N2, v ≠ 0 ∧ v < s ∧ v ∉ st.Lb)
    (hDel : Del ⊆ st.act) (hAdd : Disjoint st.act Add)
    (α β : ℕ → ℤ) (hα : ∀ k ∈ K, α k ≠ 0)
    (hid : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ∀ i ≤ h, α k ≠ 2 ^ i * α k' ∨ β k ≠ 2 ^ i * β k')
    (lab : ℕ → ℕ) (hlab : ∀ v ∈ N1, lab v ∈ K)
    (hlabi : ∀ v ∈ N1, ∀ w ∈ N1, lab v = lab w → v = w)
    (hk : ℕ → ℕ) (hhk : ∀ k ∈ Add, hk k ∈ K)
    (hhki : ∀ k ∈ Add, ∀ k' ∈ Add, hk k = hk k' → k = k')
    (hlk : ∀ v ∈ N1, ∀ k ∈ Add, lab v ≠ hk k)
    (inh : ℕ → ℕ) (hinh : ∀ v ∈ N2, inh v ∈ Del)
    (hinhi : ∀ v ∈ N2, ∀ w ∈ N2, inh v = inh w → v = w)
    (hinhpos : ∀ v ∈ N2, 0 < (st.Q (inh v)).1)
    (F : ℤ → ℕ → ℤ) (hF1 : ∀ y, ∀ v ∈ N1, F y v = α (lab v) * y + β (lab v))
    (hF2 : ∀ y, ∀ v ∈ N2, F y v = (st.Q (inh v)).1)
    (hF0 : ∀ y v, v ∉ N1 → v ∉ N2 → F y v = st.f v)
    (T : ℤ → ℕ → ℤ) (C : Finset ℤ) (hC : ncon h K.card (nseeds st) < C.card)
    (hpos : ∀ y ∈ C, ∀ v ∈ N1, 0 < α (lab v) * y + β (lab v))
    (hbal : ∀ y ∈ C, (newAtt par st.Lb (N1 ∪ N2)).val.map (F y) +
        Add.val.map (fun k => α (hk k) * y + β (hk k)) + Del.val.map (fun k => (st.Q k).2) =
      (newAtt par st.Lb (N1 ∪ N2)).val.map (fun v => |F y v - F y (par v)|) +
        Add.val.map (T y) + Del.val.map (fun k => (st.Q k).1)) :
    ∃ y ∈ C, ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ (N1 ∪ N2) ∧ st'.f = F y ∧
      (∀ v ∈ N1 ∪ N2, st'.lv v = 0) ∧ (∀ v ∈ st.Lb, st'.lv v = st.lv v) ∧
      st'.act = (st.act \ Del) ∪ Add ∧
      (∀ k ∈ Add, st'.Q k = (α (hk k) * y + β (hk k), T y k)) ∧ (∀ k ∉ Add, st'.Q k = st.Q k) ∧
      nseeds st' ≤ nseeds st + (N1 ∪ N2).card + Add.card := by
  classical
  obtain ⟨y, hyC, hy1, hy2⟩ := fresh h (seedSet st) K α β hα hid C
    (lt_of_le_of_lt (by unfold ncon; gcongr; exact card_seedSet st) hC)
  set N := N1 ∪ N2 with hNdef
  let st' : St :=
    { Lb := st.Lb ∪ N
      f := F y
      lv := fun v => if v ∈ N then 0 else st.lv v
      Q := fun k => if k ∈ Add then (α (hk k) * y + β (hk k), T y k) else st.Q k
      act := (st.act \ Del) ∪ Add }
  have hNL : ∀ v ∈ N, v ∉ st.Lb := fun v hv => by
    rcases mem_union.1 hv with hv | hv
    · exact (hN1 v hv).2.2
    · exact (hN2 v hv).2.2
  have hfo : ∀ v ∈ st.Lb, F y v = st.f v := fun v hv =>
    hF0 y v (fun h1 => (hN1 v h1).2.2 hv) (fun h2 => (hN2 v h2).2.2 hv)
  have hlvN : ∀ v ∈ N, st'.lv v = 0 := fun v hv => by simp [st', hv]
  have hlvo : ∀ v ∈ st.Lb, st'.lv v = st.lv v := fun v hv => by
    show (if v ∈ N then 0 else st.lv v) = st.lv v
    rw [if_neg fun h' => hNL v h' hv]
  have hQa : ∀ k ∈ Add, st'.Q k = (α (hk k) * y + β (hk k), T y k) := fun k hk' => by
    simp [st', hk']
  have hQo : ∀ k ∉ Add, st'.Q k = st.Q k := fun k hk' => by simp [st', hk']
  have hQd : ∀ k ∈ st.act \ Del, st'.Q k = st.Q k := fun k hk' =>
    hQo k fun ha => disjoint_left.1 hAdd (mem_sdiff.1 hk').1 ha
  have hinhact : ∀ v ∈ N2, inh v ∈ st.act := fun v hv => hDel (hinh v hv)
  have hHseed : ∀ v ∈ N2, (st.Q (inh v)).1 ∈ seedSet st := fun v hv =>
    mem_seedSet_q (hinhact v hv)
  -- the label of a vertex of `N1` is fresh against every current seed
  have rf1 : ∀ v ∈ N1, ∀ x ∈ seedSet st, RF h (F y v) x := fun v hv x hx => by
    rw [hF1 y v hv]; exact hy1 _ (hlab v hv) x hx
  have mact : ∀ {k}, k ∈ st'.act ↔ (k ∈ st.act ∧ k ∉ Del) ∨ k ∈ Add := by
    intro k; show k ∈ (st.act \ Del) ∪ Add ↔ _; rw [mem_union, mem_sdiff]
  refine ⟨y, hyC, st', ?_, rfl, rfl, hlvN, hlvo, rfl, hQa, hQo, ?_⟩
  · refine hg.extend st' N Del Add rfl ?_ ?_ hfo hlvo rfl hDel hAdd hQd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [disjoint_left]; intro v hv hv'; exact hNL v hv' hv
    · intro v hv
      rcases mem_union.1 hv with hv | hv
      · exact ⟨(hN1 v hv).1, (hN1 v hv).2.1⟩
      · exact ⟨(hN2 v hv).1, (hN2 v hv).2.1⟩
    · intro v hv
      show 0 < F y v
      rcases mem_union.1 hv with hv | hv
      · rw [hF1 y v hv]; exact hpos y hyC v hv
      · rw [hF2 y v hv]; exact hinhpos v hv
    · intro v hv; rw [hlvN v hv]; exact Nat.zero_le _
    · intro v hv hl; rw [hlvN v hv] at hl; exact absurd hl (lt_irrefl 0)
    · intro v hv _ _ hl; rw [hlvN v hv] at hl; exact absurd hl (lt_irrefl 0)
    · -- seeds against seeds
      intro v hv w hw hw0 _ hlw hne
      show RF h (F y v) (F y w)
      have hw' : w ∈ st.Lb ∨ w ∈ N1 ∨ w ∈ N2 := by
        rcases mem_union.1 hw with hw | hw
        · exact Or.inl hw
        · exact Or.inr (mem_union.1 hw)
      rcases mem_union.1 hv with hv1 | hv2
      · rcases hw' with hwo | hw1 | hw2
        · rw [hlvo w hwo] at hlw
          rw [hfo w hwo]; exact rf1 v hv1 _ (mem_seedSet_v hwo hw0 hlw)
        · rw [hF1 y v hv1, hF1 y w hw1]
          exact hy2 _ (hlab v hv1) _ (hlab w hw1) fun he => hne (hlabi v hv1 w hw1 he)
        · rw [hF2 y w hw2]; rw [← hF2 y w hw2]
          have := rf1 v hv1 _ (hHseed w hw2)
          rwa [← hF2 y w hw2] at this
      · rw [hF2 y v hv2]
        rcases hw' with hwo | hw1 | hw2
        · rw [hlvo w hwo] at hlw
          rw [hfo w hwo]; exact (hg.rfvq w hwo hw0 hlw _ (hinhact v hv2)).symm
        · rw [← hF2 y v hv2]; exact (rf1 w hw1 _ (by rw [hF2 y v hv2]; exact hHseed v hv2)).symm
        · rw [hF2 y w hw2]
          exact hg.rfq _ (hinhact v hv2) _ (hinhact w hw2)
            fun he => hne (hinhi v hv2 w hw2 he)
    · -- seeds against pending
      intro v hv _ k hk'
      show RF h (F y v) (st'.Q k).1
      rcases mact.1 hk' with ⟨hka, hkd⟩ | hka
      · rw [hQo k fun ha => disjoint_left.1 hAdd hka ha]
        rcases mem_union.1 hv with hv1 | hv2
        · exact rf1 v hv1 _ (mem_seedSet_q hka)
        · rw [hF2 y v hv2]
          exact hg.rfq _ (hinhact v hv2) k hka fun he => hkd (he ▸ hinh v hv2)
      · rw [hQa k hka]
        rcases mem_union.1 hv with hv1 | hv2
        · rw [hF1 y v hv1]
          exact hy2 _ (hlab v hv1) _ (hhk k hka) (hlk v hv1 k hka)
        · rw [hF2 y v hv2]; exact (hy1 _ (hhk k hka) _ (hHseed v hv2)).symm
    · -- new pending against pending
      intro k hk' k' hk'' hne
      rw [hQa k hk']
      rcases mact.1 hk'' with ⟨hka, -⟩ | hka
      · rw [hQo k' fun ha => disjoint_left.1 hAdd hka ha]
        exact hy1 _ (hhk k hk') _ (mem_seedSet_q hka)
      · rw [hQa k' hka]
        exact hy2 _ (hhk k hk') _ (hhk k' hka) fun he => hne (hhki k hk' k' hka he)
    · intro k hk' w hw hw0 hlw
      rw [hQa k hk']
      exact (hy1 _ (hhk k hk') _ (mem_seedSet_v hw hw0 hlw)).symm
    · have e1 : Add.val.map (fun k => (st'.Q k).1) = Add.val.map (fun k => α (hk k) * y + β (hk k)) :=
        Multiset.map_congr rfl fun k hk' => by rw [hQa k hk']
      have e2 : Add.val.map (fun k => (st'.Q k).2) = Add.val.map (T y) :=
        Multiset.map_congr rfl fun k hk' => by rw [hQa k hk']
      rw [e1, e2]
      exact hbal y hyC
  · -- seed count
    unfold nseeds
    have h1 : (st'.Lb.filter fun v => v ≠ 0 ∧ st'.lv v = 0) ⊆
        (st.Lb.filter fun v => v ≠ 0 ∧ st.lv v = 0) ∪ N := by
      intro v hv
      rw [mem_filter] at hv
      rcases mem_union.1 hv.1 with hvo | hvN
      · exact mem_union_left _ (mem_filter.2 ⟨hvo, hv.2.1, by rw [← hlvo v hvo]; exact hv.2.2⟩)
      · exact mem_union_right _ hvN
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : st'.act.card ≤ st.act.card + Add.card :=
      (card_union_le _ _).trans (add_le_add_right (card_le_card sdiff_subset) _)
    omega

end LargeTrees.ManyLeaves.Anchor

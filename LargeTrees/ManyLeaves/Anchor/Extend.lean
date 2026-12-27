import LargeTrees.ManyLeaves.Anchor.State

/-!
# Anchor, module 3: extending a state

`Good.extend` adds a set `N` of new labelled vertices, deletes the pending pairs `Del` and adds the
pending pairs `Add`. The balance is required only for the newly attached vertices `newAtt`: those of
`N` whose parent is labelled, and the old detached vertices whose parent is in `N`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

/-- Vertices that become attached when `N` is labelled. -/
def newAtt (par : ℕ → ℕ) (Lb N : Finset ℕ) : Finset ℕ :=
  (N.filter fun v => par v ∈ Lb ∪ N) ∪ (Lb.filter fun v => v ≠ 0 ∧ par v ∈ N)

theorem Good.extend (hg : Good s par h st) (st' : St) (N Del Add : Finset ℕ)
    (hLb : st'.Lb = st.Lb ∪ N) (hNd : Disjoint st.Lb N) (hN : ∀ v ∈ N, v ≠ 0 ∧ v < s)
    (hf : ∀ v ∈ st.Lb, st'.f v = st.f v) (hlv : ∀ v ∈ st.Lb, st'.lv v = st.lv v)
    (hact : st'.act = (st.act \ Del) ∪ Add) (hDel : Del ⊆ st.act) (hAdd : Disjoint st.act Add)
    (hQ : ∀ k ∈ st.act \ Del, st'.Q k = st.Q k)
    (hpos : ∀ v ∈ N, 0 < st'.f v) (hlvle : ∀ v ∈ N, st'.lv v ≤ h)
    (hhalf : ∀ v ∈ N, 0 < st'.lv v → par v ∈ st'.Lb ∧ par v ≠ 0 ∧
      st'.f (par v) = 2 * st'.f v ∧ st'.lv (par v) + 1 = st'.lv v)
    (hhalfu : ∀ v ∈ N, ∀ w ∈ st'.Lb, 0 < st'.lv v → 0 < st'.lv w → par v = par w → v = w)
    (hrfv : ∀ v ∈ N, ∀ w ∈ st'.Lb, w ≠ 0 → st'.lv v = 0 → st'.lv w = 0 → v ≠ w →
      RF h (st'.f v) (st'.f w))
    (hrfvq : ∀ v ∈ N, st'.lv v = 0 → ∀ k ∈ st'.act, RF h (st'.f v) (st'.Q k).1)
    (hrfq : ∀ k ∈ Add, ∀ k' ∈ st'.act, k ≠ k' → RF h (st'.Q k).1 (st'.Q k').1)
    (hrfqv : ∀ k ∈ Add, ∀ w ∈ st.Lb, w ≠ 0 → st.lv w = 0 → RF h (st.f w) (st'.Q k).1)
    (hbal : (newAtt par st.Lb N).val.map st'.f + Add.val.map (fun k => (st'.Q k).1) +
        Del.val.map (fun k => (st.Q k).2) =
      (newAtt par st.Lb N).val.map (fun v => |st'.f v - st'.f (par v)|) +
        Add.val.map (fun k => (st'.Q k).2) + Del.val.map (fun k => (st.Q k).1)) :
    Good s par h st' := by
  have mLb : ∀ {v}, v ∈ st'.Lb ↔ v ∈ st.Lb ∨ v ∈ N := by
    intro v; rw [hLb, mem_union]
  have nLN : ∀ {v}, v ∈ st.Lb → v ∉ N := fun hv hN' => disjoint_left.1 hNd hv hN'
  have mact : ∀ {k}, k ∈ st'.act ↔ (k ∈ st.act ∧ k ∉ Del) ∨ k ∈ Add := by
    intro k; rw [hact, mem_union, mem_sdiff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases mLb.1 hv with hv | hv
    · exact hg.mem v hv
    · exact (hN v hv).2
  · exact mLb.2 (Or.inl hg.root)
  · rw [hf 0 hg.root, hg.f0]
  · rw [hlv 0 hg.root, hg.lv0]
  · intro v hv hv0
    rcases mLb.1 hv with hv | hv
    · rw [hf v hv]; exact hg.pos v hv hv0
    · exact hpos v hv
  · intro v hv
    rcases mLb.1 hv with hv | hv
    · rw [hlv v hv]; exact hg.lvle v hv
    · exact hlvle v hv
  · intro v hv hl
    rcases mLb.1 hv with hv | hv
    · rw [hlv v hv] at hl ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hg.half v hv hl
      exact ⟨mLb.2 (Or.inl h1), h2, by rw [hf _ h1, hf v hv, h3], by rw [hlv _ h1, h4]⟩
    · exact hhalf v hv hl
  · intro v hv w hw hlv' hlw' he
    rcases mLb.1 hv with hv' | hv'
    · rcases mLb.1 hw with hw' | hw'
      · rw [hlv v hv'] at hlv'
        rw [hlv w hw'] at hlw'
        exact hg.halfu v hv' w hw' hlv' hlw' he
      · exact (hhalfu w hw' v hv hlw' hlv' he.symm).symm
    · exact hhalfu v hv' w hw hlv' hlw' he
  · intro v hv w hw hv0 hw0 hlv' hlw' hne
    rcases mLb.1 hv with hv' | hv'
    · rcases mLb.1 hw with hw' | hw'
      · rw [hlv v hv'] at hlv'
        rw [hlv w hw'] at hlw'
        rw [hf v hv', hf w hw']
        exact hg.rfv v hv' w hw' hv0 hw0 hlv' hlw' hne
      · exact (hrfv w hw' v hv hv0 hlw' hlv' (Ne.symm hne)).symm
    · exact hrfv v hv' w hw hw0 hlv' hlw' hne
  · intro k hk k' hk' hne
    rcases mact.1 hk with ⟨hk1, hk2⟩ | hk1
    · rcases mact.1 hk' with ⟨hk1', hk2'⟩ | hk1'
      · rw [hQ k (mem_sdiff.2 ⟨hk1, hk2⟩), hQ k' (mem_sdiff.2 ⟨hk1', hk2'⟩)]
        exact hg.rfq k hk1 k' hk1' hne
      · exact (hrfq k' hk1' k hk (Ne.symm hne)).symm
    · exact hrfq k hk1 k' hk' hne
  · intro v hv hv0 hl k hk
    rcases mLb.1 hv with hv' | hv'
    · rw [hlv v hv'] at hl
      rw [hf v hv']
      rcases mact.1 hk with ⟨hk1, hk2⟩ | hk1
      · rw [hQ k (mem_sdiff.2 ⟨hk1, hk2⟩)]
        exact hg.rfvq v hv' hv0 hl k hk1
      · exact hrfqv k hk1 v hv' hv0 hl
    · exact hrfvq v hv' hl k hk
  · -- balance
    have hdisj : Disjoint (st.att par) (newAtt par st.Lb N) := by
      rw [disjoint_left]
      intro v hv hv'
      simp only [St.att, mem_filter] at hv
      simp only [newAtt, mem_union, mem_filter] at hv'
      rcases hv' with ⟨h1, -⟩ | ⟨-, -, h2⟩
      · exact nLN hv.1 h1
      · exact nLN hv.2.2 h2
    have hsplit : st'.att par = (st.att par).disjUnion (newAtt par st.Lb N) hdisj := by
      ext v
      simp only [St.att, newAtt, mem_disjUnion, mem_filter, mem_union, hLb]
      constructor
      · rintro ⟨hv | hv, hv0, hp | hp⟩
        · exact Or.inl ⟨hv, hv0, hp⟩
        · exact Or.inr (Or.inr ⟨hv, hv0, hp⟩)
        · exact Or.inr (Or.inl ⟨hv, Or.inl hp⟩)
        · exact Or.inr (Or.inl ⟨hv, Or.inr hp⟩)
      · rintro (⟨hv, hv0, hp⟩ | ⟨hv, hp⟩ | ⟨hv, hv0, hp⟩)
        · exact ⟨Or.inl hv, hv0, Or.inl hp⟩
        · exact ⟨Or.inr hv, (hN v hv).1, hp⟩
        · exact ⟨Or.inl hv, hv0, Or.inr hp⟩
    have hattv : (st'.att par).val = (st.att par).val + (newAtt par st.Lb N).val := by
      rw [hsplit]; rfl
    have hdisj2 : Disjoint (st.act \ Del) Add :=
      disjoint_of_subset_left sdiff_subset hAdd
    have hactv : st'.act.val = (st.act \ Del).val + Add.val := by
      rw [hact, ← disjUnion_eq_union _ _ hdisj2]; rfl
    have hactv0 : st.act.val = (st.act \ Del).val + Del.val := by
      have : st.act = (st.act \ Del).disjUnion Del sdiff_disjoint := by
        rw [disjUnion_eq_union, sdiff_union_of_subset hDel]
      conv_lhs => rw [this]
      rfl
    have hatt_f : (st.att par).val.map st'.f = (st.att par).val.map st.f :=
      Multiset.map_congr rfl fun v hv => hf v (mem_filter.1 hv).1
    have hatt_l : (st.att par).val.map (fun v => |st'.f v - st'.f (par v)|) =
        (st.att par).val.map (fun v => |st.f v - st.f (par v)|) :=
      Multiset.map_congr rfl fun v hv => by
        have := mem_filter.1 hv
        rw [hf v this.1, hf _ this.2.2]
    have hq1 : (st.act \ Del).val.map (fun k => (st'.Q k).1) =
        (st.act \ Del).val.map (fun k => (st.Q k).1) :=
      Multiset.map_congr rfl fun k hk => by rw [hQ k hk]
    have hq2 : (st.act \ Del).val.map (fun k => (st'.Q k).2) =
        (st.act \ Del).val.map (fun k => (st.Q k).2) :=
      Multiset.map_congr rfl fun k hk => by rw [hQ k hk]
    have hold := hg.bal
    rw [hactv0, Multiset.map_add, Multiset.map_add] at hold
    rw [hattv, hactv, Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.map_add,
      hatt_f, hatt_l, hq1, hq2]
    apply add_right_cancel (b := Del.val.map (fun k => (st.Q k).1) +
      Del.val.map (fun k => (st.Q k).2))
    calc _ = ((st.att par).val.map st.f + ((st.act \ Del).val.map (fun k => (st.Q k).1) +
            Del.val.map (fun k => (st.Q k).1))) +
          ((newAtt par st.Lb N).val.map st'.f + Add.val.map (fun k => (st'.Q k).1) +
            Del.val.map (fun k => (st.Q k).2)) := by abel
      _ = ((st.att par).val.map (fun v => |st.f v - st.f (par v)|) +
            ((st.act \ Del).val.map (fun k => (st.Q k).2) + Del.val.map (fun k => (st.Q k).2))) +
          ((newAtt par st.Lb N).val.map (fun v => |st'.f v - st'.f (par v)|) +
            Add.val.map (fun k => (st'.Q k).2) + Del.val.map (fun k => (st.Q k).1)) := by
        rw [hold, hbal]
      _ = _ := by abel

end LargeTrees.ManyLeaves.Anchor

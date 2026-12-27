import LargeTrees.ManyLeaves.Anchor.Step

/-!
# Anchor: the generic path gadget

A downward path `u 0, …, u (m-1)` below a labelled vertex `w`. Position `i ∉ J` gets the form
`α i * y + β i`; position `i ∈ J` inherits the pending `H` of the deleted entry `inh i`. Old labelled
vertices `E` hanging from the path (the connection's endpoint) get attached too. The caller only
proves the balance as an explicit multiset identity over `Multiset.range m`.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

/-- Label of path position `i`. -/
def plab (st : St) (J : Finset ℕ) (inh : ℕ → ℕ) (α β : ℕ → ℤ) (y : ℤ) (i : ℕ) : ℤ :=
  if i ∈ J then (st.Q (inh i)).1 else α i * y + β i

/-- Label of the parent of path position `i` (`p` for `i = 0`). -/
def pplab (p : ℤ) (st : St) (J : Finset ℕ) (inh : ℕ → ℕ) (α β : ℕ → ℤ) (y : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then p else plab st J inh α β y (i - 1)

set_option maxHeartbeats 1000000 in
/-- **Generic path gadget.** -/
theorem Good.path (hg : Good s par h st) (m : ℕ) (u : ℕ → ℕ) (w : ℕ)
    (hu : ∀ i < m, ∀ j < m, u i = u j → i = j)
    (hN : ∀ i < m, u i ≠ 0 ∧ u i < s ∧ u i ∉ st.Lb)
    (hw : w ∈ st.Lb) (hp0 : 0 < m → par (u 0) = w)
    (hchain : ∀ i, i + 1 < m → par (u (i + 1)) = u i)
    (E : Finset ℕ) (hEL : E ⊆ st.Lb) (hE0 : 0 ∉ E)
    (hE : ∀ v ∈ st.Lb, v ≠ 0 → par v ∈ (range m).image u → v ∈ E)
    (ei : ℕ → ℕ) (hEi : ∀ v ∈ E, ei v < m ∧ par v = u (ei v))
    (J Del Add : Finset ℕ) (hDel : Del ⊆ st.act) (hAdd : Disjoint st.act Add)
    (inh : ℕ → ℕ) (hinh : ∀ i ∈ J, inh i ∈ Del)
    (hinhi : ∀ i ∈ J, ∀ j ∈ J, inh i = inh j → i = j)
    (hinhpos : ∀ i ∈ J, 0 < (st.Q (inh i)).1)
    (α β : ℕ → ℤ) (hk : ℕ → ℕ) (hhk : ∀ k ∈ Add, m ≤ hk k)
    (hhki : ∀ k ∈ Add, ∀ k' ∈ Add, hk k = hk k' → k = k')
    (hα : ∀ k ∈ (range m \ J) ∪ Add.image hk, α k ≠ 0)
    (hid : ∀ k ∈ (range m \ J) ∪ Add.image hk, ∀ k' ∈ (range m \ J) ∪ Add.image hk, k ≠ k' →
      ∀ i ≤ h, α k ≠ 2 ^ i * α k' ∨ β k ≠ 2 ^ i * β k')
    (T : ℤ → ℕ → ℤ) (C : Finset ℤ)
    (hC : ncon h ((range m \ J) ∪ Add.image hk).card (nseeds st) < C.card)
    (hpos : ∀ y ∈ C, ∀ i < m, i ∉ J → 0 < α i * y + β i)
    (hbal : ∀ y ∈ C, (Multiset.range m).map (plab st J inh α β y) + E.val.map st.f +
        Add.val.map (fun k => α (hk k) * y + β (hk k)) + Del.val.map (fun k => (st.Q k).2) =
      (Multiset.range m).map
          (fun i => |plab st J inh α β y i - pplab (st.f w) st J inh α β y i|) +
        E.val.map (fun v => |st.f v - plab st J inh α β y (ei v)|) +
        Add.val.map (T y) + Del.val.map (fun k => (st.Q k).1)) :
    ∃ y ∈ C, ∃ st' : St, Good s par h st' ∧ st'.Lb = st.Lb ∪ (range m).image u ∧
      (∀ i < m, st'.f (u i) = plab st J inh α β y i ∧ st'.lv (u i) = 0) ∧
      (∀ v ∈ st.Lb, st'.f v = st.f v ∧ st'.lv v = st.lv v) ∧
      st'.act = (st.act \ Del) ∪ Add ∧
      (∀ k ∈ Add, st'.Q k = (α (hk k) * y + β (hk k), T y k)) ∧ (∀ k ∉ Add, st'.Q k = st.Q k) ∧
      nseeds st' ≤ nseeds st + m + Add.card := by
  classical
  set N := (range m).image u with hNdef
  have hinj : Set.InjOn u (range m : Set ℕ) := fun i hi j hj he =>
    hu i (by simpa using hi) j (by simpa using hj) he
  set idx : ℕ → ℕ := Function.invFunOn u (range m : Set ℕ) with hidxdef
  have hidx : ∀ i < m, idx (u i) = i := fun i hi =>
    hinj.leftInvOn_invFunOn (by simpa using hi)
  have mN : ∀ {v}, v ∈ N ↔ ∃ i < m, u i = v := by
    intro v; simp [hNdef]
  have hNi : ∀ v ∈ N, idx v < m ∧ u (idx v) = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mN.1 hv
    rw [hidx i hi]; exact ⟨hi, rfl⟩
  have hNL : ∀ v ∈ N, v ∉ st.Lb := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mN.1 hv; exact (hN i hi).2.2
  set N1 := N.filter fun v => idx v ∉ J with hN1def
  set N2 := N.filter fun v => idx v ∈ J with hN2def
  have hN12 : N1 ∪ N2 = N := by rw [union_comm]; exact filter_union_filter_neg_eq _ _
  set K := (range m \ J) ∪ Add.image hk with hKdef
  let F : ℤ → ℕ → ℤ := fun y v => if v ∈ N then plab st J inh α β y (idx v) else st.f v
  have hFu : ∀ y, ∀ i < m, F y (u i) = plab st J inh α β y i := fun y i hi => by
    simp only [F, if_pos (mN.2 ⟨i, hi, rfl⟩), hidx i hi]
  have hFo : ∀ y, ∀ v ∈ st.Lb, F y v = st.f v := fun y v hv => by
    simp only [F, if_neg fun h' => hNL v h' hv]
  obtain ⟨y, hyC, st', hg', hLb, hf, hlvN, hlvo, hact, hQa, hQo, hns⟩ :=
    hg.step N1 N2 Del Add K
      (fun v hv => by
        have hv' := (mem_filter.1 hv).1
        obtain ⟨i, hi, rfl⟩ := mN.1 hv'; exact hN i hi)
      (fun v hv => by
        have hv' := (mem_filter.1 hv).1
        obtain ⟨i, hi, rfl⟩ := mN.1 hv'; exact hN i hi) hDel hAdd α β hα hid idx
      (fun v hv => by
        obtain ⟨hv', hJv⟩ := mem_filter.1 hv
        exact mem_union_left _ (mem_sdiff.2 ⟨mem_range.2 (hNi v hv').1, hJv⟩))
      (fun v hv w' hw' he => by
        rw [← (hNi v (mem_filter.1 hv).1).2, ← (hNi w' (mem_filter.1 hw').1).2, he])
      hk (fun k hk' => mem_union_right _ (mem_image_of_mem _ hk')) hhki
      (fun v hv k hk' => by
        have := (hNi v (mem_filter.1 hv).1).1
        have := hhk k hk'
        omega)
      (fun v => inh (idx v))
      (fun v hv => hinh _ (mem_filter.1 hv).2)
      (fun v hv w' hw' he => by
        have e := hinhi _ (mem_filter.1 hv).2 _ (mem_filter.1 hw').2 he
        rw [← (hNi v (mem_filter.1 hv).1).2, ← (hNi w' (mem_filter.1 hw').1).2, e])
      (fun v hv => hinhpos _ (mem_filter.1 hv).2)
      F
      (fun y v hv => by
        obtain ⟨hv', hJv⟩ := mem_filter.1 hv
        simp only [F, if_pos hv', plab, if_neg hJv])
      (fun y v hv => by
        obtain ⟨hv', hJv⟩ := mem_filter.1 hv
        simp only [F, if_pos hv', plab, if_pos hJv])
      (fun y v h1 h2 => by
        have : v ∉ N := by
          rw [← hN12]; intro h'
          rcases mem_union.1 h' with h' | h'
          · exact h1 h'
          · exact h2 h'
        simp only [F, if_neg this])
      T C hC
      (fun y hy v hv => by
        obtain ⟨hv', hJv⟩ := mem_filter.1 hv
        exact hpos y hy _ (hNi v hv').1 hJv)
      (fun y hy => by
        rw [hN12]
        -- the newly attached set is the path plus `E`
        have hdisj : Disjoint N E := by
          rw [disjoint_left]; intro v hv hvE; exact hNL v hv (hEL hvE)
        have hnew : newAtt par st.Lb N = N.disjUnion E hdisj := by
          ext v
          simp only [newAtt, mem_union, mem_filter, mem_disjUnion]
          constructor
          · rintro (⟨hv, -⟩ | ⟨hv, hv0, hpv⟩)
            · exact Or.inl hv
            · exact Or.inr (hE v hv hv0 hpv)
          · rintro (hv | hvE)
            · refine Or.inl ⟨hv, ?_⟩
              obtain ⟨i, hi, rfl⟩ := mN.1 hv
              rcases Nat.eq_zero_or_pos i with rfl | hi0
              · exact Or.inl (by rw [hp0 hi]; exact hw)
              · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi0
                refine Or.inr (mN.2 ⟨j, by omega, ?_⟩)
                rw [show 0 + j + 1 = j + 1 by omega, hchain j (by omega)]
            · refine Or.inr ⟨hEL hvE, fun h0 => hE0 (h0 ▸ hvE), ?_⟩
              rw [(hEi v hvE).2]; exact mN.2 ⟨ei v, (hEi v hvE).1, rfl⟩
        have hNval : N.val = (Multiset.range m).map u := by
          rw [hNdef, image_val_of_injOn hinj]; rfl
        rw [hnew, show (N.disjUnion E hdisj).val = N.val + E.val from rfl, Multiset.map_add, Multiset.map_add, hNval, Multiset.map_map,
          Multiset.map_map]
        have e1 : (Multiset.range m).map (F y ∘ u) = (Multiset.range m).map (plab st J inh α β y) :=
          Multiset.map_congr rfl fun i hi => hFu y i (Multiset.mem_range.1 hi)
        have e2 : E.val.map (F y) = E.val.map st.f :=
          Multiset.map_congr rfl fun v hv => hFo y v (hEL hv)
        have e3 : (Multiset.range m).map ((fun v => |F y v - F y (par v)|) ∘ u) =
            (Multiset.range m).map
              (fun i => |plab st J inh α β y i - pplab (st.f w) st J inh α β y i|) := by
          refine Multiset.map_congr rfl fun i hi => ?_
          have hi' := Multiset.mem_range.1 hi
          simp only [Function.comp, hFu y i hi', pplab]
          split_ifs with h0
          · subst h0; rw [hp0 hi', hFo y w hw]
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero h0)
            rw [show 0 + j + 1 = j + 1 by omega, hchain j (by omega), hFu y j (by omega)]
            rfl
        have e4 : E.val.map (fun v => |F y v - F y (par v)|) =
            E.val.map (fun v => |st.f v - plab st J inh α β y (ei v)|) :=
          Multiset.map_congr rfl fun v hv => by
            rw [hFo y v (hEL hv), (hEi v hv).2, hFu y _ (hEi v hv).1]
        rw [e1, e2, e3, e4]
        exact hbal y hy)
  refine ⟨y, hyC, st', hg', by rw [hLb, hN12], fun i hi => ⟨?_, ?_⟩, fun v hv => ⟨?_, hlvo v hv⟩,
    hact, hQa, hQo, ?_⟩
  · rw [hf]; exact hFu y i hi
  · exact hlvN _ (by rw [hN12]; exact mN.2 ⟨i, hi, rfl⟩)
  · rw [hf]; exact hFo y v hv
  · have : (N1 ∪ N2).card ≤ m := by
      rw [hN12, hNdef]; exact card_image_le.trans (card_range m).le
    omega

end LargeTrees.ManyLeaves.Anchor

import LargeTrees.Place.StartLeaves

/-!
# Attaching leaves

`hang`: a family of leaves with distinct free labels and distinct free lengths can be attached at once. `start_place`: after the core is labelled, leaves of the
start sites supply all lengths of depth below `2^16 * 2^E`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))}

/-- **Leaves are attached.** -/
theorem hang {Y : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} (hf : Valid G Y f) {ι : Type} (M : Finset ι) {n p lb : ι → Fin (m+1)} (hn : Set.InjOn n ↑M)
    (hY : ∀ i ∈ M, n i ∉ Y ∧ previous G Y (n i) = {p i}) (hs : ∀ i ∈ M, ∀ j ∈ M, ¬ G.Adj (n i) (n j)) (hl : Set.InjOn lb ↑M) (hl' : ∀ i ∈ M, lb i ∉ Y.image f)
    (hd : Set.InjOn (fun i => distLabel (lb i) (f (p i))) ↑M) (hd' : ∀ i ∈ M, distLabel (lb i) (f (p i)) ∉ lengths G Y f) :
    ∃ k, Valid G (Y ∪ M.image n) k ∧ Set.EqOn k f ↑Y ∧ (∀ i ∈ M, k (n i) = lb i) ∧ lengths G (Y ∪ M.image n) k = lengths G Y f ∪ M.image fun i => distLabel (lb i) (f (p i)) := by
  induction M using Finset.induction_on with
  | empty => exact ⟨f, by rwa [image_empty, union_empty], fun _ _ => rfl, fun i hi => absurd hi (not_mem_empty i), by rw [image_empty, image_empty, union_empty, union_empty]⟩
  | @insert i M hi ih =>
    have up {j} (hj : j ∈ M) : j ∈ insert i M := mem_insert_of_mem hj
    have hii : i ∈ insert i M := mem_insert_self _ _
    obtain ⟨k, k1, k2, k3, k4⟩ := ih (fun a ha b hb h => hn (up ha) (up hb) h) (fun j hj => hY j (up hj)) (fun j hj j' hj' => hs j (up hj) j' (up hj')) (fun a ha b hb h => hl (up ha) (up hb) h)
      (fun j hj => hl' j (up hj)) (fun a ha b hb h => hd (up ha) (up hb) h) (fun j hj => hd' j (up hj))
    obtain ⟨hiY, hip⟩ := hY i hii
    have hpY : p i ∈ Y := (mem_inter.1 (hip ▸ mem_singleton_self (p i) : p i ∈ previous G Y (n i))).1
    have hA : n i ∉ Y ∪ M.image n := fun h => by
      rcases mem_union.1 h with h | h
      · exact hiY h
      · obtain ⟨j, hj, h⟩ := mem_image.1 h
        exact hi (hn (mem_coe.2 (up hj)) (mem_coe.2 hii) h ▸ hj)
    have hprev : previous G (Y ∪ M.image n) (n i) = {p i} := by
      rw [← hip]
      refine Subset.antisymm (fun y hy => ?_) (inter_subset_inter subset_union_left Subset.rfl)
      obtain ⟨h1, h2⟩ := mem_inter.1 hy
      rcases mem_union.1 h1 with h1 | h1
      · exact mem_inter.2 ⟨h1, h2⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 h1
        exact absurd ((G.mem_neighborFinset _ _).1 h2) (hs i hii j (up hj))
    have hkp : k (p i) = f (p i) := k2 (mem_coe.2 hpY)
    have hlen : distLabel (lb i) (k (p i)) ∉ lengths G (Y ∪ M.image n) k := by
      rw [k4, hkp]
      intro h
      rcases mem_union.1 h with h | h
      · exact hd' i hii h
      · obtain ⟨j, hj, h⟩ := mem_image.1 h
        exact hi (hd (mem_coe.2 (up hj)) (mem_coe.2 hii) h ▸ hj)
    have hlab : lb i ∉ (Y ∪ M.image n).image k := fun h => by
      obtain ⟨y, hy, h⟩ := mem_image.1 h
      rcases mem_union.1 hy with hy | hy
      · exact hl' i hii (mem_image.2 ⟨y, hy, (k2 (mem_coe.2 hy)).symm.trans h⟩)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
        rw [k3 j hj] at h
        exact hi (hl (mem_coe.2 (up hj)) (mem_coe.2 hii) h ▸ hj)
    have ex := k1.step (P:=univ) (D:={distLabel (lb i) (k (p i))}) hA hlab (by
      rw [hprev, image_singleton]
      refine mem_filter.2 ⟨mem_univ _, fun y hy => ?_, ?_⟩
      · rw [mem_singleton.1 hy]; exact mem_singleton_self _
      · rw [coe_singleton]; exact Set.injOn_singleton _ _) (fun j hj => by rw [hprev] at hj; rw [mem_singleton.1 hj]; exact hlen)
    have eY : Y ∪ (insert i M).image n = insert (n i) (Y ∪ M.image n) := by rw [image_insert, union_insert]
    refine ⟨update k (n i) (lb i), by rw [eY]; exact ex.ok, fun y hy => (ex.agree (mem_coe.2 (mem_union_left _ (mem_coe.1 hy)))).trans (k2 hy), fun j hj => ?_, ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · exact update_self _ _ _
      · exact (ex.agree (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hj)))).trans (k3 j hj)
    · rw [eY, image_insert, union_insert, ← k4, ← hkp]
      have hv : update k (n i) (lb i) (n i) = lb i := update_self _ _ _
      have hpv : update k (n i) (lb i) (p i) = k (p i) := update_of_ne (fun h => hiY (by rw [← h]; exact hpY)) _ _
      ext d
      constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h
        rcases old_or_new ha with ha | ⟨j, hj, rfl⟩
        · rw [same_length G ex.agree (mem_coe.2 ha)]
          exact mem_insert_of_mem (mem_image_of_mem _ ha)
        · rw [hprev] at hj
          rw [mem_singleton.1 hj]
          refine mem_insert.2 (.inl ?_)
          show distLabel (update k (n i) (lb i) (n i)) (update k (n i) (lb i) (p i)) = _
          rw [hv, hpv]
      · intro h
        rcases mem_insert.1 h with rfl | h
        · refine mem_image.2 ⟨s(n i, p i), mem_inter.2 ⟨?_, ?_⟩, ?_⟩
          · have h1 : p i ∈ previous G Y (n i) := by rw [hip]; exact mem_singleton_self _
            exact mem_edgeFinset.2 ((G.mem_neighborFinset _ _).1 (mem_inter.1 h1).2)
          · exact mk_mem_sym2_iff.2 ⟨mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ hpY)⟩
          · show distLabel (update k (n i) (lb i) (n i)) (update k (n i) (lb i) (p i)) = _
            rw [hv, hpv]
        · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
          exact mem_image.2 ⟨a, internal_mono G (subset_insert _ _) ha, same_length G ex.agree (mem_coe.2 ha)⟩

theorem Sl_ge {z : ℕ} (h : Sl z) : 1408 ≤ z := by
  obtain ⟨i, ⟨_, h, _⟩ | ⟨h, _⟩⟩ := h
  · have : 1 ≤ 2^i := Nat.one_le_two_pow
    omega
  · have : 1 ≤ 2^i := Nat.one_le_two_pow
    omega

/-- **The start is placed.** `Lv y`: leaves at `y` outside the core `C`. -/
theorem start_place {E e : ℕ} (hm : 2 * (65536 * 2^E) ≤ m) (he : 1 ≤ e) (he2 : e ≤ 2) {C : Finset (Fin (m+1))} {fc : Fin (m+1) → Fin (m+1)} (hf : Valid G C fc) {u w x v : Fin (m+1)}
    {B : ℕ → Finset (Fin (m+1))} {Lv : Fin (m+1) → Finset (Fin (m+1))} (mu : u ∈ C) (mw : w ∈ C) (mx : x ∈ C) (mv : v ∈ C) (uw : G.Adj u w) (wx : G.Adj w x)
    (fu : (fc u).val = 0) (fw : (fc w).val = m) (fx : (fc x).val = e) (fv : (fc v).val = m - e) (huv : u ≠ v)
    (hL : ∀ y, ∀ l ∈ Lv y, l ∉ C ∧ G.Adj l y ∧ ∀ z, G.Adj l z → z = y) (Lu : 65536 ≤ (Lv u).card) (Lv' : 65536 ≤ (Lv v).card)
    (hB : ∀ h < 2*E, 256 * ro h ≤ ∑ s ∈ B h, (Lv s).card ∧ (∀ s ∈ B h, fc s ∈ Ow m h) ∧ u ∉ B h ∧ v ∉ B h) (hBd : ∀ h < 2*E, ∀ h' < 2*E, h ≠ h' → Disjoint (B h) (B h'))
    (hBC : ∀ h < 2*E, B h ⊆ C)
    (av : ∀ y ∈ C, y ≠ u → y ≠ w → y ≠ x → y ≠ v → ((fc y).val < 65536 * 2^E → ¬ Sl (fc y).val) ∧ (m - (fc y).val < 49152 * 2^E → ¬ Sr (m - (fc y).val))) :
    ∃ Z k, Valid G (C ∪ Z) k ∧ Set.EqOn k fc ↑C ∧ Z.card ≤ 65536 * 2^E ∧ (∀ l ∈ Z, ∃ y ∈ C, l ∈ Lv y) ∧ (∀ l ∈ Z, (k l).val < 65536 * 2^E ∨ m < (k l).val + 49152 * 2^E) ∧
      (∀ d, d ≤ m → m < d + 65536 * 2^E → d ∈ lengths G (C ∪ Z) k) ∧ ∀ d ∈ lengths G (C ∪ Z) k, d ∈ lengths G C fc ∨ m < d + 65536 * 2^E := by
  have hE : 1 ≤ 2^E := Nat.one_le_two_pow
  let U : Finset ℕ := (range (65536 * 2^E)).filter fun t => m - t ∈ lengths G C fc
  obtain ⟨st, lf, lb, h1, h2⟩ := start_cover (B:=B) (Lv:=Lv) hm he he2 fu fv huv Lu Lv' hB hBd U
  let M : Finset ℕ := (range (65536 * 2^E)).filter fun t => t ∉ U
  have hM {t} (ht : t ∈ M) : t < 65536 * 2^E ∧ t ∉ U := ⟨mem_range.1 (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have hU {t} (ht : t ∈ M) : m - t ∉ lengths G C fc := fun h => (hM ht).2 (mem_filter.2 ⟨mem_range.2 (hM ht).1, h⟩)
  have hst {t} (ht : t ∈ M) : st t ∈ C := by
    rcases (h1 t (hM ht).1 (hM ht).2).1 with h | h | ⟨h, hh, h3⟩
    · rw [h]; exact mu
    · rw [h]; exact mv
    · exact hBC h hh h3
  have hlf {t} (ht : t ∈ M) := hL _ _ (h1 t (hM ht).1 (hM ht).2).2.1
  have hln {t} (ht : t ∈ M) : distLabel (lb t) (fc (st t)) = m - t := (h1 t (hM ht).1 (hM ht).2).2.2.1
  have edge {a b : Fin (m+1)} (ha : a ∈ C) (hb : b ∈ C) (hab : G.Adj a b) : distLabel (fc a) (fc b) ∈ lengths G C fc :=
    mem_image.2 ⟨s(a, b), mem_inter.2 ⟨mem_edgeFinset.2 hab, mk_mem_sym2_iff.2 ⟨ha, hb⟩⟩, rfl⟩
  have l0 : m ∈ lengths G C fc := by
    have h3 := edge mu mw uw
    unfold distLabel at h3
    rwa [fu, fw, show (((0:ℕ):ℤ) - (m:ℕ)).natAbs = m by omega] at h3
  have le' : m - e ∈ lengths G C fc := by
    have h3 := edge mw mx wx
    unfold distLabel at h3
    rwa [fw, fx, show (((m:ℕ):ℤ) - (e:ℕ)).natAbs = m - e by omega] at h3
  suffices hh : Set.InjOn lf ↑M ∧ (∀ t ∈ M, previous G C (lf t) = {st t}) ∧ (∀ t ∈ M, lb t ∉ C.image fc) ∧ Set.InjOn (fun t => distLabel (lb t) (fc (st t))) ↑M by
    obtain ⟨g1, g2, g3, g4⟩ := hh
    obtain ⟨k, k1, k2, k3, k4⟩ := hang hf M (n:=lf) (p:=st) (lb:=lb) g1 (fun t ht => ⟨(hlf ht).1, g2 t ht⟩) (fun t ht t' ht' h => (hlf ht').1 ((hlf ht).2.2 _ h ▸ hst ht))
      (fun t ht t' ht' h => (h2 t (hM (mem_coe.1 ht)).1 (hM (mem_coe.1 ht)).2 t' (hM (mem_coe.1 ht')).1 (hM (mem_coe.1 ht')).2).1 h) g3 g4 (fun t ht => by rw [hln ht]; exact hU ht)
    refine ⟨M.image lf, k, k1, k2, card_image_le.trans ((card_filter_le _ _).trans (card_range _).le), fun l hl => ?_, fun l hl => ?_, fun d hd hd' => ?_, fun d hd => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
      exact ⟨st t, hst ht, (h1 t (hM ht).1 (hM ht).2).2.1⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
      rw [k3 t ht]
      rcases (h1 t (hM ht).1 (hM ht).2).2.2.2 with ⟨z, hz, _, h3, _⟩ | ⟨z, hz, _, h3⟩
      · right; omega
      · left; omega
    · rw [k4, mem_union]
      by_cases h3 : d ∈ lengths G C fc
      · exact .inl h3
      · have h4 : m - (m - d) = d := by omega
        have h5 : m - d ∈ M := mem_filter.2 ⟨mem_range.2 (by omega), fun h => h3 (by have := (mem_filter.1 h).2; rwa [h4] at this)⟩
        exact .inr (mem_image.2 ⟨m - d, h5, by rw [hln h5, h4]⟩)
    · rw [k4] at hd
      rcases mem_union.1 hd with hd | hd
      · exact .inl hd
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hd
        rw [hln ht]
        have := (hM ht).1
        right; omega
  refine ⟨fun t ht t' ht' h => ?_, fun t ht => ?_, fun t ht h => ?_, fun t ht t' ht' h => ?_⟩
  · have ht := mem_coe.1 ht
    have ht' := mem_coe.1 ht'
    have h3 : G.Adj (lf t) (st t') := by rw [h]; exact (hlf ht').2.1
    exact (h2 t (hM ht).1 (hM ht).2 t' (hM ht').1 (hM ht').2).2 ((hlf ht).2.2 _ h3).symm h
  · refine Subset.antisymm (fun y hy => mem_singleton.2 ((hlf ht).2.2 y ((G.mem_neighborFinset _ _).1 (mem_inter.1 hy).2))) (singleton_subset_iff.2 (mem_inter.2 ⟨hst ht, (G.mem_neighborFinset _ _).2 (hlf ht).2.1⟩))
  · obtain ⟨y, hy, h⟩ := mem_image.1 h
    have h := congrArg Fin.val h
    have h9 := (hM ht).1
    rcases (h1 t (hM ht).1 (hM ht).2).2.2.2 with ⟨z, hz, hS, h3, h4⟩ | ⟨z, hz, hS, h3⟩
    · rw [h3] at h
      by_cases y1 : y = u
      · rw [y1, fu] at h; omega
      by_cases y2 : y = w
      · rw [y2, fw] at h
        have h5 : t = 0 := by have := h4 (by omega); omega
        exact hU ht (by rw [h5]; exact l0)
      by_cases y3 : y = x
      · rw [y3, fx] at h; omega
      by_cases y4 : y = v
      · rw [y4, fv] at h
        have h5 : t = e := by have := h4 (by omega); omega
        exact hU ht (by rw [h5]; exact le')
      · have h5 : m - (fc y).val = z := by omega
        exact (av y hy y1 y2 y3 y4).2 (by omega) (by rw [h5]; exact hS)
    · have h6 := Sl_ge hS
      rw [h3] at h
      by_cases y1 : y = u
      · rw [y1, fu] at h; omega
      by_cases y2 : y = w
      · rw [y2, fw] at h; omega
      by_cases y3 : y = x
      · rw [y3, fx] at h; omega
      by_cases y4 : y = v
      · rw [y4, fv] at h; omega
      · exact (av y hy y1 y2 y3 y4).1 (by omega) (by rw [h]; exact hS)
  · dsimp only at h
    rw [hln (mem_coe.1 ht), hln (mem_coe.1 ht')] at h
    have h3 := (hM (mem_coe.1 ht)).1
    have h4 := (hM (mem_coe.1 ht')).1
    omega

end LargeTrees.Place

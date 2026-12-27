import LargeTrees.ManyLeaves.PartialTree
import LargeTrees.ManyLeaves.RowLeaves

/-!
# Class 2, large sites: the rows are added to a state

**`State.rows`**: if the labels of the core meet the cells of the rows `X` only in the first two columns of refill rows, all cells of
`X` are filled by leaves. `RowData.uses`: bound for the number of leaves used at one site.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

namespace RowData

variable {L₁ q : ℕ} {D : RowData L₁ q}

open Classical in
/-- Bound for the number of leaves that the rows `X` take from the site with label `l`. -/
noncomputable def uses (D : RowData L₁ q) (X : Finset ℤ) (l : ℤ) : ℕ :=
  14 * (X.filter fun x => D.Ref x ∧ D.SiteOf x l).card + 2 * (X.filter fun x => D.Pr x ∧ D.SiteOf x l).card +
    (q + 1) * (X.filter fun x => D.Sur x ∧ D.SiteOf x l).card

theorem Ok.cell_pos (h : D.Ok) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) : 0 < y ∧ y < D.P ∧ 2 * y ≠ D.P := by
  obtain ⟨f1, f2⟩ := h.far x hx
  obtain ⟨o, h1, -, h2⟩ := h.cell_form hx hy
  have h3 := le_abs_self o; have h4 := neg_abs_le o; have h5 := abs_nonneg o
  rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> (try intro e) <;> linarith

theorem cl_zero (D : RowData L₁ q) (x : ℤ) : D.cl x 0 = x := by simp [cl, col]

theorem cl_one (D : RowData L₁ q) (x : ℤ) : D.cl x 1 = D.P - x := by simp [cl, col]

theorem jj_ne : ∀ i : Fin 14, i ≠ 0 → i ≠ 1 → jj i ≠ 0 := by decide

theorem Ok.cl_ne (h : D.Ok) {x : ℤ} (hx : D.Ref x) {i : Fin 14} (h0 : i ≠ 0) (h1 : i ≠ 1) : D.cl x i ≠ x ∧ D.cl x i ≠ D.P - x := by
  have h2 := h.cl_res hx i
  have h3 := h.τ1 _ hx.2 (jj i) (jj_le i) (jj_ne i h0 h1)
  have h4 : ∀ y : ℤ, (y : ZMod q) ∈ D.D2 → D.cl x i ≠ y := fun y hy e => by
    rw [e] at h2
    split_ifs at h2
    · rw [← h2] at h3; exact h3 hy
    · rw [← h2] at h3; exact h3 (h.D2n _ hy)
  refine ⟨h4 x hx.2, h4 _ ?_⟩
  push_cast; rw [h.P0, zero_sub]; exact h.D2n _ hx.2

theorem Ok.not_two (h : D.Ok) {x : ℤ} : ¬(D.Ref x ∧ D.Pr x) ∧ ¬(D.Ref x ∧ D.Sur x) ∧ ¬(D.Pr x ∧ D.Sur x) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => disjoint_left.1 h.disj h1.1 h2.1, fun ⟨h2, h3⟩ => ?_⟩
  · rcases h2 with h2 | h2
    · exact h2.2 ⟨x, h1.2, 0, by norm_num, by simp⟩
    · exact disjoint_left.1 h.disj h1.1 h2.1
  · rcases h2 with h2 | h2
    · exact disjoint_left.1 h.disj h2.1 h3.1
    · exact h2.2.1 h3.2.2

open Classical in
/-- Cells of a row, counted by kind. -/
theorem Ok.cells_card (h : D.Ok) (x : ℤ) : ∃ S : Finset ℤ, (∀ y, y ∈ S ↔ D.Cell x y) ∧
    S.card ≤ 14 * (if D.Ref x then 1 else 0) + 2 * (if D.Pr x then 1 else 0) + (q + 1) * if D.Sur x then 1 else 0 := by
  obtain ⟨n1, n2, n3⟩ := h.not_two (x := x)
  by_cases h1 : D.Ref x
  · have a : ¬ D.Pr x := fun a => n1 ⟨h1, a⟩
    have b : ¬ D.Sur x := fun a => n2 ⟨h1, a⟩
    refine ⟨univ.image (D.cl x), fun y => ?_, card_image_le.trans (by simp [h1, a, b])⟩
    simp only [Cell, h1, a, b, mem_image, mem_univ, true_and, false_and, or_false]
    exact ⟨fun ⟨i, e⟩ => ⟨i, e.symm⟩, fun ⟨i, e⟩ => ⟨i, e.symm⟩⟩
  by_cases h2 : D.Pr x
  · have b : ¬ D.Sur x := fun a => n3 ⟨h2, a⟩
    refine ⟨{x, D.P - D.σ (D.k x) - x}, fun y => ?_, card_le_two.trans (by simp [h1, h2, b])⟩
    simp only [Cell, h1, h2, b, mem_insert, mem_singleton, true_and, false_and, or_false, false_or]
  by_cases h3 : D.Sur x
  · refine ⟨insert x ((range q).image (D.tp x)), fun y => ?_, (card_insert_le _ _).trans (by
      have := card_image_le (s := range q) (f := D.tp x); rw [card_range] at this; simp only [h1, h2, h3, if_true, if_false]; omega)⟩
    simp only [Cell, h1, h2, h3, mem_insert, mem_image, mem_range, true_and, false_and, false_or]
    exact or_congr Iff.rfl ⟨fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩, fun ⟨i, a, e⟩ => ⟨i, a, e.symm⟩⟩
  · exact ⟨∅, fun y => by simp [Cell, h1, h2, h3], by simp⟩

open Classical in
/-- Leaves at one site. -/
theorem Ok.uses_le (h : D.Ok) (X : Finset ℤ) (l : ℤ) (T : Finset ℤ) (hT : ∀ y ∈ T, ∃ x ∈ X, D.Cell x y ∧ D.SiteOf x l) :
    T.card ≤ D.uses X l := by
  choose S hS hc using fun x => h.cells_card x
  have h1 : T ⊆ (X.filter fun x => D.SiteOf x l).biUnion S := fun y hy => by
    obtain ⟨x, hx, h2, h3⟩ := hT y hy
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨hx, h3⟩, (hS x y).2 h2⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_sum fun x _ => hc x).trans (le_of_eq ?_)))
  have e : ∀ K : ℤ → Prop, ∑ x ∈ X.filter (fun x => D.SiteOf x l), (if K x then 1 else 0) =
      (X.filter fun x => K x ∧ D.SiteOf x l).card := fun K => by
    rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg card (filter_congr fun x _ => and_comm)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, e, e, e]; rfl

end RowData

variable {p : Fin n → Fin n} {u v : Fin n} {C : Finset (Fin n)} {P : ℕ} {φ : Fin n → ℕ} {Δ : Finset ℕ} {lab lg : ℕ → ℕ}
  {H : Multiset ℕ}

theorem State.mem_rank (h : State p u v C P φ Δ lab lg H) (m : ℕ) :
    (∃ z ∈ C.erase u, φ z = m) ↔ m ∈ H ∨ ∃ d ∈ Δ, lab d = m := by
  have : m ∈ (C.erase u).val.map φ ↔ m ∈ H + Δ.val.map lab := by rw [h.b1]
  simpa only [Multiset.mem_map, Multiset.mem_add, mem_val] using this

theorem State.mem_len (h : State p u v C P φ Δ lab lg H) (m : ℕ) :
    (m ∈ (C.erase v).val.map fun y => len s(φ y, φ (p y))) ↔ m ∈ H ∨ ∃ d ∈ Δ, lg d = m := by
  rw [h.b2]; simp only [Multiset.mem_map, Multiset.mem_add, mem_val]

theorem State.lab_notH (h : State p u v C P φ Δ lab lg H) {d : ℕ} (hd : d ∈ Δ) : lab d ∉ H := fun hH => by
  have h1 : (H + Δ.val.map lab).Nodup := by
    rw [← h.b1]; exact (C.erase u).nodup.map_on fun x hx y hy e => h.inj (mem_of_mem_erase hx) (mem_of_mem_erase hy) e
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 h1).2.2 hH (Multiset.mem_map_of_mem _ hd)

theorem State.d_notH (h : State p u v C P φ Δ lab lg H) {d m : ℕ} (hd : d ∈ Δ) (hm : m = d ∨ m = P - d) : m ∉ H := fun hH => by
  obtain ⟨z, hz, e⟩ := (h.mem_rank m).2 (Or.inl hH)
  have := h.free d hd z (mem_of_mem_erase hz) (by rw [e]; exact hm)
  exact h.lab_notH hd (by rw [← this, e]; exact hH)

/-- The lengths of a state are distinct. -/
theorem State.nodup_len (h : State p u v C P φ Δ lab lg H) : ((C.erase v).val.map fun y => len s(φ y, φ (p y))).Nodup := by
  have h1 : (H + Δ.val.map lab).Nodup := by
    rw [← h.b1]; exact (C.erase u).nodup.map_on fun x hx y hy e => h.inj (mem_of_mem_erase hx) (mem_of_mem_erase hy) e
  rw [h.b2, Multiset.nodup_add]
  refine ⟨(Multiset.nodup_add.1 h1).1, Δ.nodup.map_on fun d hd d' hd' e => ?_, Multiset.disjoint_left.2 fun {m} hm hm' => ?_⟩
  · have a := h.hlg d hd; have b := h.hlg d' hd'; have c := h.pos d hd; have c' := h.pos d' hd'
    omega
  · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hm'
    rcases h.hlg d hd with e | e | e
    · exact h.d_notH hd (Or.inl e) hm
    · exact h.d_notH hd (Or.inr e) hm
    · obtain ⟨z, hz, e'⟩ := (h.mem_rank _).2 (Or.inl hm)
      exact h.spill d hd e z (mem_of_mem_erase hz) (e'.trans e)

/-- **The rows are filled.** -/
theorem State.rows (h : State p u v C P φ Δ lab lg H) {L₁ q : ℕ} {D : RowData L₁ q} (hD : D.Ok) (hP : D.P = P) (X : Finset ℤ)
    (hX : ∀ x ∈ X, D.Far x)
    (hH : ∀ z ∈ C.erase u, ∀ x ∈ X, D.Cell x (φ z) → D.Ref x ∧ ((φ z : ℤ) = x ∨ (φ z : ℤ) = P - x))
    (hΔ : ∀ d ∈ Δ, ∀ x ∈ X, D.Cell x d ∨ D.Cell x (P - d) → D.Ref x ∧ ((d : ℤ) = x ∨ (P - d : ℤ) = x) ∧ lg d ≠ P + d)
    (hs : ∀ x ∈ X, ∀ l, D.SiteOf x l → ∃ z ∈ C, (φ z : ℤ) = l) (hcap : ∀ z ∈ C, D.uses X (φ z) ≤ demand p C z) :
    ∃ (W : Finset ℕ) (F : Finset (Fin n)) (φ' : Fin n → ℕ), (∀ m : ℕ, m ∈ W ↔ ∃ x ∈ X, D.Cell x m) ∧ Disjoint C F ∧
      (∀ x ∈ C, φ' x = φ x) ∧ (∀ y ∈ F, φ' y ∈ W) ∧ (∀ y ∈ W, ∃ x ∈ C ∪ F, φ' x = y) ∧
      State p u v (C ∪ F) P φ' (Δ.filter fun d => lab d ∉ W) lab lg (H.filter (· ∉ W) + W.val) ∧
      (∀ x ∈ C, demand p (C ∪ F) x ≤ demand p C x ∧ demand p C x ≤ demand p (C ∪ F) x + D.uses X (φ x)) ∧
      ∀ x ∈ F, demand p (C ∪ F) x = 0 := by
  classical
  have cp : ∀ x ∈ X, ∀ y, D.Cell x y → 0 < y ∧ y < P ∧ 2 * y ≠ P := fun x hx y hy => by
    have := hD.cell_pos (hX x hx) hy; rwa [hP] at this
  -- a cell met by a class of `Δ`
  have dc : ∀ d ∈ Δ, ∀ x ∈ X, ∀ m : ℕ, (m = d ∨ m = P - d) → D.Cell x m →
      D.Ref x ∧ ((d : ℤ) = x ∨ (P - d : ℤ) = x) ∧ lg d ≠ P + d := fun d hd x hx m hm hc => by
    have h1 := h.pos d hd
    refine hΔ d hd x hx (hm.imp (fun e => by rw [← e]; exact hc) fun e => ?_)
    rw [e, Nat.cast_sub (by omega)] at hc; exact hc
  let ML := (C.erase v).val.map fun y => len s(φ y, φ (p y))
  let Ar : Finset ℤ := (C.erase u).image fun z => (φ z : ℤ)
  let Al : Finset ℤ := ML.toFinset.image fun m : ℕ => (m : ℤ)
  have mr : ∀ m : ℕ, (m : ℤ) ∈ Ar ↔ m ∈ H ∨ ∃ d ∈ Δ, lab d = m := fun m => by
    rw [← h.mem_rank]; simp only [Ar, mem_image, Nat.cast_inj]
  have ml : ∀ m : ℕ, (m : ℤ) ∈ Al ↔ m ∈ H ∨ ∃ d ∈ Δ, lg d = m := fun m => by
    rw [← h.mem_len]; simp only [Al, mem_image, Nat.cast_inj, exists_eq_right, Multiset.mem_toFinset]; rfl
  -- other cells are free
  have fr : ∀ x ∈ X, ∀ y, D.Cell x y → ¬(D.Ref x ∧ (y = x ∨ y = P - x)) → y ∉ Ar ∧ y ∉ Al := fun x hx y hy hn => by
    obtain ⟨h1, h2, -⟩ := cp x hx y hy
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
    have a : m ∉ H := fun hm => by
      obtain ⟨z, hz, e⟩ := (h.mem_rank m).2 (Or.inl hm)
      have := hH z hz x hx (by rw [e]; exact hy)
      rw [e] at this; exact hn this
    have b : ∀ d ∈ Δ, ¬(m = d ∨ m = P - d) := fun d hd hm => by
      obtain ⟨b1, b2, -⟩ := dc d hd x hx m hm hy
      have := h.pos d hd
      refine hn ⟨b1, ?_⟩
      omega
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases (mr m).1 hm with hm | ⟨d, hd, e⟩
      · exact a hm
      · exact b d hd (by have := h.hlab d hd; omega)
    · rcases (ml m).1 hm with hm | ⟨d, hd, e⟩
      · exact a hm
      · exact b d hd (by have := h.hlg d hd; omega)
  have hcl : ∀ x ∈ X, D.Far x ∧ D.Clean Ar Al x := fun x hx => by
    refine ⟨hX x hx, fun hr => ⟨fun i h0 h1 => ?_, ?_⟩, fun hk y hy => fr x hx y hy fun h1 => ?_⟩
    · obtain ⟨n1, n2⟩ := hD.cl_ne hr h0 h1
      rw [hP] at n2
      exact fr x hx _ (Or.inl ⟨hr, i, rfl⟩) fun h2 => h2.2.elim n1 n2
    · have c0 : D.Cell x x := Or.inl ⟨hr, 0, (D.cl_zero x).symm⟩
      obtain ⟨h1, h2, h3⟩ := cp x hx x c0
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
      have e : D.P - (m : ℤ) = ((P - m : ℕ) : ℤ) := by rw [hP, Nat.cast_sub (by omega)]
      rw [e]
      simp only [mr, ml]
      by_cases hd : ∃ d ∈ Δ, m = d ∨ m = P - d
      · obtain ⟨d, hd, hm⟩ := hd
        have a1 := (dc d hd _ hx m hm c0).2.2
        have a2 := h.pos d hd
        have a3 := h.hlab d hd
        have a4 := h.hlg d hd
        have hm' : P - m = d ∨ P - m = P - d := by omega
        have r : ∀ e, (e = d ∨ e = P - d) → ((e ∈ H ∨ ∃ d ∈ Δ, lab d = e) ↔ lab d = e) := fun e he =>
          ⟨fun h1 => h1.elim (fun h1 => (h.d_notH hd he h1).elim) fun ⟨d', hd', e'⟩ => by
            have b2 := h.pos d' hd'; have b3 := h.hlab d' hd'
            have : d' = d := by omega
            rw [← this]; exact e', fun h1 => Or.inr ⟨d, hd, h1⟩⟩
        have r' : ∀ e, (e = d ∨ e = P - d) → ((e ∈ H ∨ ∃ d ∈ Δ, lg d = e) ↔ lg d = e) := fun e he =>
          ⟨fun h1 => h1.elim (fun h1 => (h.d_notH hd he h1).elim) fun ⟨d', hd', e'⟩ => by
            have b2 := h.pos d' hd'; have b3 := h.hlg d' hd'
            have : d' = d := by omega
            rw [← this]; exact e', fun h1 => Or.inr ⟨d, hd, h1⟩⟩
        simp only [r m hm, r _ hm', r' m hm, r' _ hm']
        split_ifs <;> omega
      · push_neg at hd
        have r : ∀ e, (e = m ∨ e = P - m) → ((e ∈ H ∨ ∃ d ∈ Δ, lab d = e) ↔ e ∈ H) := fun e he =>
          ⟨fun h1 => h1.elim id fun ⟨d, hd', e'⟩ => by
            have b1 := hd d hd'; have b2 := h.pos d hd'; have b3 := h.hlab d hd'; omega, Or.inl⟩
        have r' : ∀ e, (e = m ∨ e = P - m) → ((e ∈ H ∨ ∃ d ∈ Δ, lg d = e) ↔ e ∈ H) := fun e he =>
          ⟨fun h1 => h1.elim id fun ⟨d, hd', e'⟩ => by
            have b1 := hd d hd'; have b2 := h.pos d hd'; have b3 := h.hlg d hd'; omega, Or.inl⟩
        simp only [r m (Or.inl rfl), r _ (Or.inr rfl), r' m (Or.inl rfl), r' _ (Or.inr rfl)]
    · obtain ⟨n1, n2, -⟩ := hD.not_two (x := x)
      exact hk.elim (fun h2 => n1 ⟨h1.1, h2⟩) fun h2 => n2 ⟨h1.1, h2⟩
  obtain ⟨U, g, hU, hsum, hg⟩ := hD.fill_all Ar Al X hcl
  let W : Finset ℕ := U.image Int.toNat
  have mW : ∀ m : ℕ, m ∈ W ↔ (m : ℤ) ∈ U := fun m => by
    simp only [W, mem_image]
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hm => ⟨m, hm, by simp⟩⟩
    obtain ⟨x, hx, hc⟩ := (hU y).1 hy
    rw [← e, Int.toNat_of_nonneg (cp x hx y hc).1.le]; exact hy
  have mW' : ∀ m : ℕ, m ∈ W ↔ ∃ x ∈ X, D.Cell x m := fun m => (mW m).trans (hU m)
  have W0 : ∀ y ∈ W, 0 < y ∧ y < P ∧ 2 * y ≠ P := fun y hy => by
    obtain ⟨x, hx, hc⟩ := (mW' y).1 hy
    have := cp x hx _ hc; omega
  have mf : ∀ m : ℕ, m ∈ frees C φ W ↔ (m : ℤ) ∈ U \ Ar := fun m => by
    unfold frees
    rw [mem_filter, mem_sdiff, mW m]
    refine and_congr_right fun hm => ?_
    simp only [Ar, mem_image, not_exists, not_and, Nat.cast_inj]
    refine ⟨fun h1 z hz => h1 z (mem_of_mem_erase hz), fun h1 z hz e => ?_⟩
    by_cases hzu : z = u
    · rw [hzu, h.φu] at e
      have := (W0 m ((mW m).2 hm)).1; omega
    · exact h1 z (mem_erase.2 ⟨hzu, hz⟩) e
  have g0 : ∀ m ∈ frees C φ W, ∃ z ∈ C, (φ z : ℤ) = g m := fun m hm => by
    obtain ⟨x, hx, -, h1⟩ := hg _ ((mf m).1 hm); exact hs x hx _ h1
  have cs : ∀ (A : Finset ℕ) (B : Finset ℤ), (∀ y ∈ B, 0 ≤ y) → (∀ m : ℕ, m ∈ A ↔ (m : ℤ) ∈ B) →
      A.val.map (fun m : ℕ => (m : ℤ)) = B.val := fun A B h0 hAB => by
    have : A.map ⟨fun m : ℕ => (m : ℤ), Nat.cast_injective⟩ = B := by
      ext y
      simp only [mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨m, hm, e⟩ => e ▸ (hAB m).1 hm, fun hy => ?_⟩
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (h0 y hy)
      exact ⟨m, (hAB m).2 hy, rfl⟩
    rw [← this]; rfl
  have U0 : ∀ y ∈ U, 0 ≤ y := fun y hy => by obtain ⟨x, hx, hc⟩ := (hU y).1 hy; exact (cp x hx y hc).1.le
  have hcnt : ∀ z, ((frees C φ W).filter fun y : ℕ => (g y).toNat = φ z).card ≤ D.uses X (φ z) := fun z => by
    rw [← card_map ⟨fun m : ℕ => (m : ℤ), Nat.cast_injective⟩]
    refine hD.uses_le X _ _ fun y hy => ?_
    obtain ⟨m, hm, rfl⟩ := mem_map.1 hy
    obtain ⟨hm, e⟩ := mem_filter.1 hm
    obtain ⟨x, hx, h1, h2⟩ := hg _ ((mf m).1 hm)
    obtain ⟨z', -, e'⟩ := g0 m hm
    refine ⟨x, hx, h1, ?_⟩
    rw [← e, ← e', Int.toNat_natCast, e']; exact h2
  obtain ⟨F, φ', r1, r2, r3, r4, r5, r6, r7⟩ := h.fill W (fun m => (g m).toNat) W0 (by
      apply Multiset.map_injective (Nat.cast_injective (R := ℤ))
      rw [Multiset.map_map, cs (W.filter (· ∉ ML)) (U \ Al) (fun y hy => U0 y (mem_sdiff.1 hy).1) fun m => by
        rw [mem_filter, mem_sdiff, mW m]
        refine and_congr_right fun _ => not_congr ?_
        simp only [Al, mem_image, Nat.cast_inj, exists_eq_right, Multiset.mem_toFinset], ← hsum,
        ← cs (frees C φ W) (U \ Ar) (fun y hy => U0 y (mem_sdiff.1 hy).1) mf, Multiset.map_map]
      refine Multiset.map_congr rfl fun m hm => ?_
      obtain ⟨z, -, e⟩ := g0 m (mem_def.2 hm)
      simp only [Function.comp_apply, len_mk, ← e, Int.toNat_natCast]
      rcases le_total m (φ z) with h1 | h1
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega)
    (h.nodup_len.filter _) (fun d hd => by
      have p1 := h.pos d hd
      have key : ∀ m, (m = d ∨ m = P - d) → m ∈ W → d ∈ W ∧ P - d ∈ W ∧ lg d ≠ P + d := fun m hm hmW => by
        obtain ⟨x, hx, hc⟩ := (mW' m).1 hmW
        obtain ⟨a1, a2, a3⟩ := dc d hd x hx m hm hc
        have c0 : D.Cell x x := Or.inl ⟨a1, 0, (D.cl_zero x).symm⟩
        have c1 : D.Cell x (P - x) := Or.inl ⟨a1, 1, by rw [D.cl_one, hP]⟩
        have e1 : ((P - d : ℕ) : ℤ) = P - d := Nat.cast_sub (by omega)
        refine ⟨(mW' _).2 ⟨x, hx, ?_⟩, (mW' _).2 ⟨x, hx, ?_⟩, a3⟩
        · rcases a2 with a2 | a2
          · rw [a2]; exact c0
          · rw [show (d : ℤ) = P - x by omega]; exact c1
        · rw [e1]
          rcases a2 with a2 | a2
          · rw [a2]; exact c1
          · rw [a2]; exact c0
      have a3 := h.hlab d hd
      have a4 := h.hlg d hd
      have nW : ∀ m, P < m → m ∉ W := fun m hm hmW => by have := W0 m hmW; omega
      have lb : lab d ∈ W → d ∈ W ∧ P - d ∈ W ∧ lg d ≠ P + d := key _ a3
      refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
      · obtain ⟨b1, b2, b3⟩ := lb h1
        rcases a4 with e | e | e
        · rwa [e]
        · rwa [e]
        · exact absurd e b3
      · have : lg d = d ∨ lg d = P - d := by
          rcases a4 with e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · exact absurd h1 (nW _ (by omega))
        obtain ⟨b1, b2, -⟩ := key _ this h1
        rcases a3 with e | e <;> rwa [e]
      · obtain ⟨b1, b2, -⟩ := key d (Or.inl rfl) h2
        exact h1 (by rcases a3 with e | e <;> rwa [e])
      · obtain ⟨b1, b2, -⟩ := key _ (Or.inr rfl) h2
        exact h1 (by rcases a3 with e | e <;> rwa [e]))
    (fun y hy => by
      obtain ⟨z, hz, e⟩ := g0 y hy
      exact ⟨z, hz, by simp only; rw [← e, Int.toNat_natCast]⟩)
    (fun z hz => (hcnt z).trans (hcap z hz))
  refine ⟨W, F, φ', mW', r1, r2, r3, r4, r5, fun x hx => ?_, r7⟩
  have h1 := r6 x hx
  have h2 := hcnt x
  constructor <;> omega

end LargeTrees.ManyLeaves

import LargeTrees.Rows.Medium.LoadsAfterEdits

/-!
# Small sets of edits

`Disc u J ρ As V`: the set `V` of labels and lengths is small at every depth, counted plainly and, for the objects of `As`, by copies. This is the condition `MEd` puts on the
edited objects. It is additive (`Disc.union`), and follows from bounds that ignore the depth for small sets (`Disc.flat`) and for sets
of deep objects (`Disc.deep`). `fnd x a`: the object that test `x` finds at a copy placed at `a`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m J : ℕ} {u : C → Fin (m+1)} {ι : C' → C} {Uc : C → Prop} {ρ ρ' ν ε : ℝ} {V V' G X As As' : Finset (Nm m)}

/-- Few objects at every depth. -/
structure Disc (u : C → Fin (m+1)) (J : ℕ) (ρ : ℝ) (As V : Finset (Nm m)) : Prop where
  few : ∀ k, J ≤ k → k ≤ m → ((V.filter fun v => dp v ≤ k).card : ℝ) ≤ ρ * k
  ch1 : ∀ y, ((1 : Fin 3), y) ∈ As → ∀ k, J ≤ k → k ≤ m → ((univ.filter fun c => ((2 : Fin 3), dst y (u c)) ∈ V ∧ m - (dst y (u c)).val ≤ k).card : ℝ) ≤ ρ * k
  chp : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ As → d.val + J ≤ m → ((univ.filter fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ)
  chm : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ As → d.val + J ≤ m → ((univ.filter fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ)
  ch3 : ∀ y, ((1 : Fin 3), y) ∈ As → ((univ.filter fun c => ok y (u c) ∧ ((1 : Fin 3), nxt y (u c)) ∈ V).card : ℝ) ≤ ρ * m

theorem MEd.of_disc (h : Disc u J ρ X (Vd X G)) (kept : Kept ι Uc) (pos : ∀ c, 1 ≤ (u (ι c)).val)
    (lab : ∀ y : Fin (m+1), ((1 : Fin 3), y) ∈ X → 1 ≤ y.val) (len : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → 1 ≤ d.val ∧ d.val + J ≤ m)
    (rej : ((univ.filter Uc).card : ℝ) ≤ ν * m) (bal : Balanced ((med (fun c => u (ι c))).cnt (ME X).val)) : MEd u ι J ρ ν G X Uc :=
  ⟨kept, pos, lab, len, h.few, h.ch1, h.chp, h.chm, h.ch3, rej, bal⟩

theorem card_two {α : Type} [Fintype α] {P Q R : α → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R] {a b : ℝ} (h : ∀ x, P x → Q x ∨ R x) (hQ : ((univ.filter Q).card : ℝ) ≤ a)
    (hR : ((univ.filter R).card : ℝ) ≤ b) : ((univ.filter P).card : ℝ) ≤ a + b := by
  have h1 : (univ.filter P).card ≤ (univ.filter Q).card + (univ.filter R).card :=
    (card_le_card fun x hx => mem_union.2 ((h x (mem_filter.1 hx).2).imp (fun h => mem_filter.2 ⟨mem_univ _, h⟩) fun h => mem_filter.2 ⟨mem_univ _, h⟩)).trans
      (card_union_le _ _)
  have h2 : ((univ.filter P).card : ℝ) ≤ (univ.filter Q).card + (univ.filter R).card := by exact_mod_cast h1
  linarith only [h2, hQ, hR]

theorem Disc.mono (h : Disc u J ρ As V) (hA : As' ⊆ As) (hV : V' ⊆ V) (hρ : ρ ≤ ρ') : Disc u J ρ' As' V' where
  few k h1 h2 := (Nat.cast_le.2 (card_le_card (filter_subset_filter _ hV))).trans ((h.few k h1 h2).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
  ch1 y hy k h1 h2 := (Nat.cast_le.2 (card_le_card fun _ hc => mem_filter.2 ⟨mem_univ _, hV (mem_filter.1 hc).2.1, (mem_filter.1 hc).2.2⟩)).trans
    ((h.ch1 y (hA hy) k h1 h2).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
  chp d hd h1 := (Nat.cast_le.2 (card_le_card fun _ hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1, hV (mem_filter.1 hc).2.2⟩)).trans
    ((h.chp d (hA hd) h1).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
  chm d hd h1 := (Nat.cast_le.2 (card_le_card fun _ hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1, hV (mem_filter.1 hc).2.2⟩)).trans
    ((h.chm d (hA hd) h1).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
  ch3 y hy := (Nat.cast_le.2 (card_le_card fun _ hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1, hV (mem_filter.1 hc).2.2⟩)).trans
    ((h.ch3 y (hA hy)).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))

theorem Disc.union (h : Disc u J ρ As V) (h' : Disc u J ρ' As V') : Disc u J (ρ+ρ') As (V ∪ V') where
  few k h1 h2 := by
    rw [add_mul, filter_union]
    have a1 : (((V.filter fun v => dp v ≤ k) ∪ (V'.filter fun v => dp v ≤ k)).card : ℝ) ≤ (V.filter fun v => dp v ≤ k).card + (V'.filter fun v => dp v ≤ k).card := by
      exact_mod_cast card_union_le _ _
    linarith only [a1, h.few k h1 h2, h'.few k h1 h2]
  ch1 y hy k h1 h2 := by
    rw [add_mul]
    exact card_two (Q:=fun c => ((2 : Fin 3), dst y (u c)) ∈ V ∧ m - (dst y (u c)).val ≤ k) (R:=fun c => ((2 : Fin 3), dst y (u c)) ∈ V' ∧ m - (dst y (u c)).val ≤ k)
      (fun c hc => (mem_union.1 hc.1).imp (fun h => ⟨h, hc.2⟩) fun h => ⟨h, hc.2⟩) (h.ch1 y hy k h1 h2) (h'.ch1 y hy k h1 h2)
  chp d hd h1 := by
    rw [add_mul]
    exact card_two (Q:=fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ V) (R:=fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ V')
      (fun c hc => (mem_union.1 hc.2).imp (fun h => ⟨hc.1, h⟩) fun h => ⟨hc.1, h⟩) (h.chp d hd h1) (h'.chp d hd h1)
  chm d hd h1 := by
    rw [add_mul]
    exact card_two (Q:=fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ V) (R:=fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ V')
      (fun c hc => (mem_union.1 hc.2).imp (fun h => ⟨hc.1, h⟩) fun h => ⟨hc.1, h⟩) (h.chm d hd h1) (h'.chm d hd h1)
  ch3 y hy := by
    rw [add_mul]
    exact card_two (Q:=fun c => ok y (u c) ∧ ((1 : Fin 3), nxt y (u c)) ∈ V) (R:=fun c => ok y (u c) ∧ ((1 : Fin 3), nxt y (u c)) ∈ V')
      (fun c hc => (mem_union.1 hc.2).imp (fun h => ⟨hc.1, h⟩) fun h => ⟨hc.1, h⟩) (h.ch3 y hy) (h'.ch3 y hy)

/-! ### Tests -/

/-- The object that test `x` finds at a copy placed at `a`: the length to a fixed label, or a label at a fixed length, or a reflected label. -/
def fnd (x : Fin 4 × Fin (m+1)) (a : Fin (m+1)) : Option (Nm m) :=
  if x.1 = 0 then some (2, dst x.2 a) else
  if x.1 = 1 then (if a.val + x.2.val ≤ m then some (1, pl a x.2) else none) else
  if x.1 = 2 then (if x.2.val ≤ a.val then some (1, mi a x.2) else none) else
  if ok x.2 a then some (1, nxt x.2 a) else none

theorem fnd0 {z a : Fin (m+1)} : fnd (0, z) a = some (2, dst z a) := if_pos rfl
theorem fnd1 {z a : Fin (m+1)} (h : a.val + z.val ≤ m) : fnd (1, z) a = some (1, pl a z) := by
  rw [fnd, if_neg (show ¬ (1 : Fin 4) = 0 by decide), if_pos rfl, if_pos h]
theorem fnd2 {z a : Fin (m+1)} (h : z.val ≤ a.val) : fnd (2, z) a = some (1, mi a z) := by
  rw [fnd, if_neg (show ¬ (2 : Fin 4) = 0 by decide), if_neg (show ¬ (2 : Fin 4) = 1 by decide), if_pos rfl, if_pos h]
theorem fnd3 {z a : Fin (m+1)} (h : ok z a) : fnd (3, z) a = some (1, nxt z a) := by
  rw [fnd, if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide), if_pos h]

/-- Copies at which test `x` finds an object of `V`. -/
def tst (u : C → Fin (m+1)) (V : Finset (Nm m)) (x : Fin 4 × Fin (m+1)) : ℝ :=
  ((univ.filter fun c => ∃ v ∈ V, fnd x (u c) = some v).card : ℝ)

theorem tst_le {V : Finset (Nm m)} {x : Fin 4 × Fin (m+1)} {P : C → Prop} [DecidablePred P] (h : ∀ c, P c → ∃ v ∈ V, fnd x (u c) = some v) :
    ((univ.filter P).card : ℝ) ≤ tst u V x := Nat.cast_le.2 (card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, h c (mem_filter.1 hc).2⟩)

/-- The object asked about by a test. -/
def cen (x : Fin 4 × Fin (m+1)) : Nm m := if x.1 = 0 ∨ x.1 = 3 then (1, x.2) else (2, x.2)

theorem cen0 {y : Fin (m+1)} : cen ((0 : Fin 4), y) = (1, y) := if_pos (.inl rfl)
theorem cen1 {y : Fin (m+1)} : cen ((1 : Fin 4), y) = (2, y) := if_neg (show ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) by decide)
theorem cen2 {y : Fin (m+1)} : cen ((2 : Fin 4), y) = (2, y) := if_neg (show ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) by decide)
theorem cen3 {y : Fin (m+1)} : cen ((3 : Fin 4), y) = (1, y) := if_pos (.inr rfl)

/-- Small sets. -/
theorem Disc.flat (h1 : (V.card : ℝ) ≤ ρ * J) (h2 : ∀ x, cen x ∈ As → tst u V x ≤ ρ * J) (hρ : 0 ≤ ρ) (hJ : J ≤ m) : Disc u J ρ As V where
  few k h3 _ := (Nat.cast_le.2 (card_filter_le _ _)).trans (h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hρ))
  ch1 y hy k h3 _ := (tst_le (x:=(0, y)) fun c hc => ⟨_, hc.1, fnd0⟩).trans ((h2 _ (cen0 ▸ hy)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hρ))
  chp d hd h3 := (tst_le (x:=(1, d)) fun c hc => ⟨_, hc.2, fnd1 hc.1⟩).trans ((h2 _ (cen1 ▸ hd)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hρ))
  chm d hd h3 := (tst_le (x:=(2, d)) fun c hc => ⟨_, hc.2, fnd2 hc.1⟩).trans ((h2 _ (cen2 ▸ hd)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hρ))
  ch3 y hy := (tst_le (x:=(3, y)) fun c hc => ⟨_, hc.2, fnd3 hc.1⟩).trans ((h2 _ (cen3 ▸ hy)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) hρ))

/-- Sets of deep objects. -/
theorem Disc.deep (h0 : ∀ v ∈ V, m ≤ 4 * dp v) (h1 : (V.card : ℝ) ≤ ε * m) (h2 : ∀ x, cen x ∈ As → tst u V x ≤ ε * m) (hε : 0 ≤ ε) : Disc u J (4*ε) As V := by
  have key {a : ℝ} {k : ℕ} {n : ℕ} (ha : (n : ℝ) ≤ a) (ha' : a ≤ ε * m) (hk : 0 < n → m ≤ 4 * k) : (n : ℝ) ≤ 4 * ε * k := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero]; positivity
    · have h3 : (m : ℝ) ≤ 4 * k := by exact_mod_cast hk h
      have h4 := mul_le_mul_of_nonneg_left h3 hε
      linarith only [ha, ha', h4]
  have dl {y : Fin (m+1)} (h : ((1 : Fin 3), y) ∈ V) : m ≤ 4 * y.val ∧ m ≤ 4 * (m - y.val) := by
    have h3 := h0 _ h
    rw [dp, if_neg (show ¬ (1 : Fin 3) = 2 by decide)] at h3
    dsimp only at h3
    omega
  refine ⟨fun k _ _ => ?_, fun y hy k _ _ => ?_, fun d hw hd => ?_, fun d hw hd => ?_, fun y hy => ?_⟩
  · refine key (Nat.cast_le.2 (card_filter_le _ _)) h1 fun h => ?_
    obtain ⟨v, hv⟩ := card_pos.1 h
    obtain ⟨h3, h4⟩ := mem_filter.1 hv
    exact (h0 v h3).trans (by omega)
  · refine key (tst_le (x:=(0, y)) fun c hc => ⟨_, hc.1, fnd0⟩) (h2 _ (cen0 ▸ hy)) fun h => ?_
    obtain ⟨c, hc⟩ := card_pos.1 h
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hc
    have h5 := h0 _ h3
    rw [dp, if_pos rfl] at h5
    dsimp only at h5
    omega
  · refine key (tst_le (x:=(1, d)) fun c hc => ⟨_, hc.2, fnd1 hc.1⟩) (h2 _ (cen1 ▸ hw)) fun h => ?_
    obtain ⟨c, hc⟩ := card_pos.1 h
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hc
    have h5 := dl h4
    have h6 : (pl (u c) d).val = (u c).val + d.val := by unfold pl; simp [Nat.min_eq_left h3]
    omega
  · refine key (tst_le (x:=(2, d)) fun c hc => ⟨_, hc.2, fnd2 hc.1⟩) (h2 _ (cen2 ▸ hw)) fun h => ?_
    obtain ⟨c, hc⟩ := card_pos.1 h
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hc
    have h5 := dl h4
    have h6 : (mi (u c) d).val = (u c).val - d.val := by unfold mi; rfl
    have := (u c).isLt
    omega
  · have h3 := (tst_le (u:=u) (V:=V) (x:=(3, y)) (P:=fun c => ok y (u c) ∧ ((1 : Fin 3), nxt y (u c)) ∈ V) fun _ hc => ⟨_, hc.2, fnd3 hc.1⟩).trans (h2 _ (cen3 ▸ hy))
    have h4 : 0 ≤ ε * m := by positivity
    linarith only [h3, h4]

/-- Weight of one object in a test. -/
def wgt (u : C → Fin (m+1)) (x : Fin 4 × Fin (m+1)) (v : Nm m) : ℝ := ((univ.filter fun c => fnd x (u c) = some v).card : ℝ)

theorem wgt_nonneg {x : Fin 4 × Fin (m+1)} {v : Nm m} : 0 ≤ wgt u x v := Nat.cast_nonneg _

theorem tst_sum (V : Finset (Nm m)) (x : Fin 4 × Fin (m+1)) : tst u V x = ∑ v ∈ V, wgt u x v := by
  have h1 : (univ.filter fun c => ∃ v ∈ V, fnd x (u c) = some v) = V.biUnion fun v => univ.filter fun c => fnd x (u c) = some v := by
    ext c; simp
  unfold tst wgt
  rw [h1, card_biUnion fun v _ w _ hvw => disjoint_left.2 fun c hc hc' => hvw (Option.some.inj ((mem_filter.1 hc).2.symm.trans (mem_filter.1 hc').2)), Nat.cast_sum]

theorem wgt_total (x : Fin 4 × Fin (m+1)) : ∑ v, wgt u x v ≤ Fintype.card C := by
  rw [← tst_sum]
  exact Nat.cast_le.2 (card_le_univ _)

/-- An object is found from at most two places. -/
theorem fnd_two (x : Fin 4 × Fin (m+1)) (v : Nm m) : ∃ a b : Fin (m+1), ∀ z, fnd x z = some v → z = a ∨ z = b := by
  obtain ⟨i, y⟩ := x
  have h1 (F : Fin (m+1) → Prop) (h : ∀ z z', F z → F z' → z = z') : ∃ a b : Fin (m+1), ∀ z, F z → z = a ∨ z = b := by
    by_cases h2 : ∃ z, F z
    · obtain ⟨z, hz⟩ := h2
      exact ⟨z, z, fun z' hz' => .inl (h _ _ hz' hz)⟩
    · exact ⟨0, 0, fun z hz => absurd ⟨z, hz⟩ h2⟩
  fin_cases i
  · by_cases h2 : v.1 = 2
    · refine ⟨pl y v.2, mi y v.2, fun z hz => ?_⟩
      have h3 : some ((2 : Fin 3), dst y z) = some v := fnd0.symm.trans hz
      have h4 : dst y z = v.2 := (Prod.ext_iff.1 (Option.some.inj h3)).2
      have h5 : (((z.val : ℤ) - y.val).natAbs) = v.2.val := congrArg Fin.val h4
      have := z.isLt
      rcases le_total y.val z.val with h6 | h6
      · left; refine Fin.ext ?_
        show z.val = min (y.val + v.2.val) m
        omega
      · right; refine Fin.ext ?_
        show z.val = y.val - v.2.val
        omega
    · refine ⟨0, 0, fun z hz => absurd ?_ h2⟩
      have h3 : some ((2 : Fin 3), dst y z) = some v := fnd0.symm.trans hz
      exact (Prod.ext_iff.1 (Option.some.inj h3)).1.symm
  · refine h1 _ fun z z' hz hz' => ?_
    have k (w) (h : fnd ((1 : Fin 4), y) w = some v) : w.val + y.val = v.2.val := by
      by_cases h3 : w.val + y.val ≤ m
      · have h4 := (Prod.ext_iff.1 (Option.some.inj ((fnd1 h3).symm.trans h))).2
        have h5 : min (w.val + y.val) m = v.2.val := congrArg Fin.val h4
        omega
      · rw [fnd, if_neg (show ¬ (1 : Fin 4) = 0 by decide), if_pos rfl, if_neg h3] at h
        exact absurd h (by simp)
    have := k z hz
    have := k z' hz'
    exact Fin.ext (by omega)
  · refine h1 _ fun z z' hz hz' => ?_
    have k (w) (h : fnd ((2 : Fin 4), y) w = some v) : w.val = v.2.val + y.val := by
      by_cases h3 : y.val ≤ w.val
      · have h4 := (Prod.ext_iff.1 (Option.some.inj ((fnd2 h3).symm.trans h))).2
        have h5 : w.val - y.val = v.2.val := congrArg Fin.val h4
        omega
      · rw [fnd, if_neg (show ¬ (2 : Fin 4) = 0 by decide), if_neg (show ¬ (2 : Fin 4) = 1 by decide), if_pos rfl, if_neg h3] at h
        exact absurd h (by simp)
    have := k z hz
    have := k z' hz'
    exact Fin.ext (by omega)
  · refine h1 _ fun z z' hz hz' => ?_
    have k (w) (h : fnd ((3 : Fin 4), y) w = some v) : y.val + v.2.val = 2 * w.val := by
      by_cases h3 : ok y w
      · have h4 := (Prod.ext_iff.1 (Option.some.inj ((fnd3 h3).symm.trans h))).2
        exact nxt_iff.1 ⟨h3, h4⟩
      · rw [fnd, if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide), if_neg h3] at h
        exact absurd h (by simp)
    have := k z hz
    have := k z' hz'
    exact Fin.ext (by omega)

theorem wgt_le {O : ℝ} (hO : ∀ a, ((univ.filter fun c => u c = a).card : ℝ) ≤ O) (x : Fin 4 × Fin (m+1)) (v : Nm m) : wgt u x v ≤ 2 * O := by
  obtain ⟨a, b, h⟩ := fnd_two x v
  rw [two_mul]
  exact card_two (fun c hc => h _ hc) (hO a) (hO b)

end LargeTrees.Rows

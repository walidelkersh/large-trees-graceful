import LargeTrees.Place.Bulk

/-!
# The bulk: spread and label loads
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m n H w : ℕ} {Kx : Type}

/-- Few times with a slowly varying value. -/
theorem band_card {F : ℕ → ℕ} (hF : ∀ U V, U ≤ V → V < n → V ≤ U + 2*(F V - F U) + 1) (S : Finset (Fin n)) (W : ℕ)
    (h : ∀ U ∈ S, ∀ V ∈ S, F V ≤ F U + W) : S.card ≤ 2*W + 2 := by
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  have h1 := S.min'_mem h0
  have h2 := S.max'_mem h0
  have h3 := h _ h1 _ h2
  have h4 := hF _ _ (Fin.le_iff_val_le_val.1 (S.min'_le _ h2)) (S.max' h0).isLt
  have h5 : S.card ≤ (Icc (S.min' h0).val (S.max' h0).val).card :=
    card_le_card_of_injOn (fun U => U.val) (fun U hU => mem_coe.2 (mem_Icc.2 ⟨S.min'_le _ hU, S.le_max' _ hU⟩))
      fun U _ V _ h => Fin.ext h
  rw [Nat.card_Icc] at h5
  omega

theorem pos_inv (T : Tilt n) {U V : ℕ} (hUV : U ≤ V) (hV : V < n) : V ≤ U + 2*(T.pos V - T.pos U) + 1 := by
  have h1 := T.near (hUV.trans_lt hV)
  have h2 := T.near hV
  have h3 := T.fast (T.pos_mono hUV)
  omega

namespace Slab
variable {S : Slab m n Kx} [Fintype Kx] [DecidableEq Kx] {E : Env m H} {L A J₀ s₀ : ℕ} {e : ℝ} {ε₁ ε₂ : ℕ → ℝ}

theorem win_label (T : Tilt n) (o : Bool) (d : ℕ) (Q : Fin n → Prop) [DecidablePred Q]
    (h : ∀ U, Q U → ∃ x < w, sd T o U + x = d) : (univ.filter Q).card ≤ 2*w + 2 := by
  refine band_card (F:=T.pos) (fun U V hUV hV => pos_inv T hUV hV) _ w fun U hU V hV => ?_
  obtain ⟨x, hx, h1⟩ := h U (mem_filter.1 hU).2
  obtain ⟨y, hy, h2⟩ := h V (mem_filter.1 hV).2
  have p1 := T.pos_lt U.isLt
  have p2 := T.pos_lt V.isLt
  unfold sd at h1 h2
  cases o
  · simp only [Bool.false_eq_true, if_false] at h1 h2; omega
  · simp only [if_true] at h1 h2; omega

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.times (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (z : Kx × Bool) {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ (E.fam w (S.part E.PI)).atoms z) (d : ℕ) : (univ.filter fun U : Fin n =>
      (E.fam w (S.part E.PI)).φ z U ≠ 0 ∧ ∃ X, (E.fam w (S.part E.PI)).num z U X a = d).card ≤ 12*w := by
  have hw := h.hw
  rcases a with v | a
  · have hv := inl_mem_disjSum.1 ha
    have h1 := win_label (w:=w) (S.tl v) (S.cl v) d (fun U : Fin n => (E.fam w (S.part E.PI)).φ z U ≠ 0 ∧
      ∃ X, (E.fam w (S.part E.PI)).num z U X (.inl v) = d) fun U hU => ?_
    · refine le_trans (le_of_eq ?_) (h1.trans (by omega))
      congr
    obtain ⟨_, X, hX⟩ := hU
    have hX : ((E.fam w (S.part E.PI)).lb z U X v).val = d := hX
    rw [h.lb] at hX
    exact ⟨_, (X v).isLt, hX⟩
  · obtain ⟨v, hv, u, rfl, hadj, hu⟩ := Fam.new_ends (Fam.free_new (inr_mem_disjSum.1 ha))
    rcases hu with hu | hu
    · have hc := h.bip z.1 v (part_sub hv).1 u (part_sub hu).1 hadj
      let F (U : ℕ) : ℕ := (S.tl v).pos U + (S.tl u).pos U
      have hF : ∀ U V, U ≤ V → V < n → V ≤ U + 2*(F V - F U) + 1 := fun U V hUV hV => by
        have h1 := pos_inv (S.tl v) hUV hV
        have h2 := (S.tl u).pos_mono hUV
        have h3 := (S.tl v).pos_mono hUV
        dsimp only [F]; omega
      let P (U : Fin n) : Prop := (E.fam w (S.part E.PI)).φ z U ≠ 0 ∧
        ∃ X, (E.fam w (S.part E.PI)).num z U X (.inr s(v, u)) = d
      have key (U : Fin n) (hU : P U) : (n - 1 + d < F U + w ∧ F U < n - 1 + d + w) ∨
          (n - 1 < F U + w + d ∧ F U + d < n - 1 + w) := by
        obtain ⟨_, X, hX⟩ := hU
        have hX : (E.fam w (S.part E.PI)).len z U X s(v, u) = d := hX
        rw [h.len_in hv hu] at hX
        have p1 := (S.tl v).pos_lt U.isLt
        have p2 := (S.tl u).pos_lt U.isLt
        have x1 := (X v).isLt
        have x2 := (X u).isLt
        unfold sd dst at hX
        dsimp only [F]
        cases h1 : S.cl v <;> cases h2 : S.cl u <;> rw [h1, h2] at hc hX <;>
          simp only [if_true, Bool.false_eq_true, if_false] at hX
        · exact (hc rfl).elim
        · omega
        · omega
        · exact (hc rfl).elim
      have h1 := band_card hF (univ.filter fun U : Fin n => P U ∧ n - 1 + d < F U + w ∧ F U < n - 1 + d + w) (2*w)
        fun U hU V hV => by
          have := (mem_filter.1 hU).2.2; have := (mem_filter.1 hV).2.2; omega
      have h2 := band_card hF (univ.filter fun U : Fin n => P U ∧ n - 1 < F U + w + d ∧ F U + d < n - 1 + w) (2*w)
        fun U hU V hV => by
          have := (mem_filter.1 hU).2.2; have := (mem_filter.1 hV).2.2; omega
      show (univ.filter P).card ≤ _
      refine (card_le_card fun U hU => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (by omega)))
      have hU := (mem_filter.1 hU).2
      rcases key U hU with h3 | h3
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hU, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hU, h3⟩)
    · have h1 := win_label (n:=n) (w:=w) (S.tl v) (S.cl v) ((E.f₀ u).val + d)
        (fun U => ∃ x < w, sd (S.tl v) (S.cl v) U + x = (E.f₀ u).val + d) fun U hU => hU
      have h2 := win_label (n:=n) (w:=w) (S.tl v) (S.cl v) ((E.f₀ u).val - d)
        (fun U => ∃ x < w, sd (S.tl v) (S.cl v) U + x = (E.f₀ u).val - d) fun U hU => hU
      refine (card_le_card fun U hU => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (by omega)))
      obtain ⟨_, _, X, hX⟩ := mem_filter.1 hU
      have hX : (E.fam w (S.part E.PI)).len z U X s(v, u) = d := hX
      rw [h.len_ct hv hu] at hX
      unfold dst at hX
      by_cases h3 : sd (S.tl v) (S.cl v) U + (X v).val = (E.f₀ u).val + d
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, _, (X v).isLt, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, _, (X v).isLt, by omega⟩)

/-- **The bulk is spread out.** -/
theorem Good.spread (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hK : Fintype.card Kx ≤ m) {ν : ℝ}
    (hν : ∀ y ∈ E.Y₀, ((univ.filter fun v => E.G.Adj v y ∧ (∃ k, v ∈ S.Z k) ∧ ¬ E.cov v y).card : ℝ) ≤ ν*m) :
    (E.fam w (S.part E.PI)).Spread 1 2 2 12 (2*ν) where
  phi z U := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split
    exacts [full_le _, rest_le _]
  card := by
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast
    have : (Fintype.card Kx : ℝ) ≤ m := by exact_mod_cast hK
    linarith only [this]
  dup k := by
    have h1 : (univ.filter fun z : Kx × Bool => (E.fam w (S.part E.PI)).κ z = k) ⊆ {(k, true), (k, false)} := by
      rintro ⟨k', o⟩ hz
      obtain rfl : k' = k := (mem_filter.1 hz).2
      cases o <;> simp
    exact_mod_cast (card_le_card h1).trans card_le_two
  win z a ha d := by exact_mod_cast h.times z ha d
  con y hy := by
    have h1 : (univ.filter fun z : (Kx × Bool) × Fin (m+1) => z.2 ∈ (E.fam w (S.part E.PI)).Z z.1 ∧
        s(z.2, y) ∈ (E.fam w (S.part E.PI)).free z.1).card ≤
        ((univ.filter fun v => E.G.Adj v y ∧ (∃ k, v ∈ S.Z k) ∧ ¬ E.cov v y) ×ˢ (univ : Finset Bool)).card := by
      refine card_le_card_of_injOn (fun z => (z.2, z.1.2)) (fun z hz => ?_) fun z hz z' hz' he => ?_
      · obtain ⟨_, h2, h3⟩ := mem_filter.1 hz
        obtain ⟨h4, h5⟩ := mem_filter.1 h3
        exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (Fam.mem_internal.1 (mem_sdiff.1 h4).1).1,
          ⟨z.1.1, (part_sub h2).1⟩, fun h6 => h5 ⟨_, h2, y, rfl, h6⟩⟩, mem_univ _⟩)
      · have h2 := (part_sub (mem_filter.1 hz).2.1).1
        have h3 := (part_sub (mem_filter.1 hz').2.1).1
        have he : (z.2, z.1.2) = (z'.2, z'.1.2) := he
        obtain ⟨h4, h5⟩ := Prod.mk.inj he
        rw [← h4] at h3
        have h6 : z.1.1 = z'.1.1 := by
          by_contra h6
          exact disjoint_left.1 (h.sep _ _ h6).1 h2 h3
        exact Prod.ext (Prod.ext h6 h5) h4
    rw [card_product, card_univ, Fintype.card_bool] at h1
    have h2 := (Nat.cast_le (α:=ℝ)).2 h1
    push_cast at h2
    have h3 := hν y hy
    refine h2.trans ?_
    linarith only [h3]

/-! ### Labels -/

/-- Load of the label `x` by one vertex without weights. -/
def cv (S : Slab m n Kx) (w : ℕ) (v : Fin (m+1)) (x : ℕ) : ℝ := ∑ U ∈ range n, win 1 w (sd (S.tl v) (S.cl v) U) x

omit [DecidableEq Kx] in
theorem LV_eq (Q : Fin (m+1) → Prop) (x : ℕ) : (E.fam w (S.part E.PI)).LV Q x =
    (∑ k, ∑ v ∈ (S.Z k).filter Q, ∑ U ∈ range n, S.full U * win 1 w (sd (S.tl v) (S.cl v) U) x +
      ∑ k, ∑ v ∈ (S.Z k ∩ E.PI).filter Q, ∑ U ∈ range n, S.rest U * win 1 w (sd (S.tl v) (S.cl v) U) x)/m := by
  have h1 (A : Finset (Fin (m+1))) (g : ℕ → ℝ) : ∑ U : Fin n, g U/m *
      ∑ v ∈ A, win 1 w (sd (S.tl v) (S.cl v) U) x =
      (∑ v ∈ A, ∑ U ∈ range n, g U * win 1 w (sd (S.tl v) (S.cl v) U) x)/m := by
    simp only [mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun U => g U * win 1 w (sd (S.tl v) (S.cl v) U) x) n, sum_div]
    exact sum_congr rfl fun U _ => by ring
  unfold Fam.LV
  rw [Fintype.sum_prod_type, add_div, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  exact congrArg₂ (· + ·) (h1 _ S.full) (h1 _ S.rest)

/-- Flat vertices cover every label at most once. -/
theorem flat_le (hw : 0 < w) (o : Bool) (x : ℕ) {g : ℕ → ℝ} (hg : ∀ U, g U ≤ 1) :
    ∑ U ∈ range n, g U * win 1 w (sd (Tilt.flat n) o U) x ≤ 1 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  let P (U : ℕ) : Prop := sd (Tilt.flat n) o U ≤ x ∧ x < sd (Tilt.flat n) o U + w
  have h1 : ((range n).filter P).card ≤ w := by
    have h2 : ((range n).filter P).card ≤ (Ico (if o then x + 1 - w else n - 1 - x) ((if o then x + 1 - w else n - 1 - x) + w)).card := by
      refine card_le_card fun U hU => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 hU
      have h3 := mem_range.1 h3
      dsimp only [P] at h4
      unfold sd at h4
      rw [Tilt.flat_pos h3] at h4
      rw [mem_Ico]
      cases o
      · simp only [Bool.false_eq_true, if_false] at h4 ⊢; omega
      · simp only [if_true] at h4 ⊢; omega
    rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
  calc ∑ U ∈ range n, g U * win 1 w (sd (Tilt.flat n) o U) x
      ≤ ∑ U ∈ range n, if P U then 1/(w:ℝ) else 0 := by
        refine sum_le_sum fun U _ => ?_
        rw [win_one]
        by_cases h2 : P U
        · rw [if_pos h2]
          exact mul_le_of_le_one_left (by positivity) (hg U)
        · rw [if_neg h2, mul_zero]
    _ = ((range n).filter P).card * (1/(w:ℝ)) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ w * (1/(w:ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    _ = 1 := by field_simp

omit [Fintype Kx] [DecidableEq Kx] in
theorem both_le (U : ℕ) : S.full U + S.rest U ≤ 1 := by
  unfold rest; split
  · linarith only
  · rw [add_zero]; exact full_le U

omit [DecidableEq Kx] in
/-- **Labels of distinguished parents.** -/
theorem Good.LV_PI (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (x : ℕ) :
    (E.fam w (S.part E.PI)).LV (fun v => v ∈ E.PI) x ≤ (∑ k, ((S.Z k ∩ E.PI).card : ℝ))/m := by
  rw [LV_eq, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  have h1 (A : Finset (Fin (m+1))) {_ : DecidablePred fun v => v ∈ E.PI} :
      A.filter (fun v => v ∈ E.PI) = A ∩ E.PI := filter_mem_eq_inter
  rw [h1, h1, inter_assoc, inter_self, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← sum_add_distrib, Nat.cast_one, (h.flat (mem_inter.1 hv).2).1]
  simp only [← add_mul]
  exact flat_le h.hw _ _ fun U => both_le U

omit [DecidableEq Kx] in
/-- **Labels of the other vertices.** -/
theorem Good.LV_le (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {Q : Fin (m+1) → Prop} (hQ : ∀ v, Q v → v ∉ E.PI)
    {x : ℕ} (hx : x ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (hs : w ≤ x + 1 → x < n → ∑ k, ∑ v ∈ (S.Z k).filter Q, S.cv w v x ≤ c) :
    (E.fam w (S.part E.PI)).LV Q x ≤ (prof S.b S.l (min x (m-x)) + 3/S.l)*(c/m) := by
  have h2 : ∑ k, ∑ v ∈ (S.Z k ∩ E.PI).filter Q, ∑ U ∈ range n,
      S.rest U * win 1 w (sd (S.tl v) (S.cl v) U) x = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun v hv => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hv
    exact (hQ v h4 (mem_inter.1 h3).2).elim
  rw [LV_eq, h2, add_zero, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hp : 0 ≤ prof S.b S.l (min x (m-x)) + 3/S.l := add_nonneg (prof_nn _ _ _) (by positivity)
  have key (v : Fin (m+1)) : ∑ U ∈ range n, S.full U * win 1 w (sd (S.tl v) (S.cl v) U) x ≤
      if w ≤ x + 1 ∧ x < n then (prof S.b S.l (min x (m-x)) + 3/S.l) * S.cv w v x else 0 :=
    lab_le (a:=A) (h.slope v) h.he h.l0 (by have := h.c₂; omega) h.c₃ h.hn h.hw (S.cl v) hx
  by_cases h3 : w ≤ x + 1 ∧ x < n
  · refine le_trans (sum_le_sum fun k _ => sum_le_sum fun v _ => (key v).trans_eq (if_pos h3)) ?_
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs h3.1 h3.2) hp
  · refine le_trans (sum_nonpos fun k _ => sum_nonpos fun v _ => (key v).trans_eq (if_neg h3)) (mul_nonneg hp hc)

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.cv_one (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hwn : 1000*w^2 ≤ n) (v : Fin (m+1)) {x : ℕ}
    (hx : w ≤ x + 1) (hxn : x < n) : S.cv w v x ≤ 1 + e + 2/w := by
  have h1 := h.slope v
  unfold cv
  cases hc : S.cl v
  · have h2 := label_right (T:=S.tl v) hxn hx
    have h3 := (abs_le.1 (slope_window h1 h.he h.hw hwn (p:=n-1-x) (by omega))).2
    have h4 := (abs_le.1 (h1.bound (n-1-x) (by omega))).2
    refine le_trans (le_of_eq h2) ?_
    linarith only [h3, h4]
  · have h2 := label_left (T:=S.tl v) hxn hx
    have h3 := (abs_le.1 (slope_window h1 h.he h.hw hwn (p:=x+1-w) (by omega))).2
    rw [show x + 1 - w + w = x + 1 by omega] at h3
    have h4 := (abs_le.1 (h1.bound (x+1-w) (by omega))).2
    refine le_trans (le_of_eq h2) ?_
    linarith only [h3, h4]

omit [Fintype Kx] [DecidableEq Kx] in
/-- Tilted pairs cover every label twice. -/
theorem Good.cv_sum (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (k : Kx) {x : ℕ} (hx : w ≤ x + 1) (hxn : x < n) :
    ∑ v ∈ (S.Z k).filter (fun v => v ∉ E.PI), S.cv w v x ≤ ((S.Z k).filter (fun v => v ∉ E.PI)).card := by
  let W := (S.Z k).filter fun v => v ∉ E.PI
  let D := W ∩ S.D
  have hD : D.image S.μ ⊆ W \ D := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    have h3 := h.tD v h2
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨(h3.2.2.2.2.2 k).1 (mem_filter.1 h1).1, h3.2.2.2.2.1⟩,
      fun h4 => h3.2.2.1 (mem_inter.1 h4).2⟩
  have hinj : Set.InjOn S.μ D := fun u hu v hv => h.inj (mem_inter.1 hu).2 (mem_inter.1 hv).2
  show ∑ v ∈ W, S.cv w v x ≤ W.card
  rw [← sum_sdiff (inter_subset_left : D ⊆ W), ← sum_sdiff hD, sum_image hinj, add_assoc, ← sum_add_distrib]
  have h1 : ∑ v ∈ D, (S.cv w (S.μ v) x + S.cv w v x) = 2*D.card := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have h2 := (mem_inter.1 hv).2
    have h3 := h.tD v h2
    have h4 : S.tl v = S.T := if_pos h2
    have h5 : S.tl (S.μ v) = S.T.partner := by
      unfold tl; rw [if_neg h3.2.2.1, if_pos (mem_image_of_mem _ h2)]
    unfold cv
    rw [h4, h5, h3.1, h3.2.2.2.1, add_comm, Nat.cast_one, mul_one]
    exact label_pair h.hw hxn hx
  have h2 : ∑ v ∈ (W \ D) \ D.image S.μ, S.cv w v x ≤ ((W \ D) \ D.image S.μ).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hv
    obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
    have h7 : S.tl v = Tilt.flat n := by
      unfold tl
      rw [if_neg fun h7 => h6 (mem_inter.2 ⟨h5, h7⟩), if_neg]
      intro h7
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h7
      have h8 := h.tD u hu
      exact h4 (mem_image_of_mem _ (mem_inter.2 ⟨mem_filter.2 ⟨(h8.2.2.2.2.2 k).2 (mem_filter.1 h5).1, h8.2.1⟩, hu⟩))
    unfold cv
    rw [h7, Nat.cast_one]
    have := flat_le (n:=n) h.hw (S.cl v) x (g:=fun _ => 1) fun _ => le_rfl
    simpa only [one_mul] using this
  have h3 : (W.card : ℝ) = ((W \ D) \ D.image S.μ).card + 2*D.card := by
    have h4 : (W \ D).card + D.card = W.card := card_sdiff_add_card_eq_card inter_subset_left
    have h5 : ((W \ D) \ D.image S.μ).card + (D.image S.μ).card = (W \ D).card := card_sdiff_add_card_eq_card hD
    rw [card_image_of_injOn hinj] at h5
    have : W.card = ((W \ D) \ D.image S.μ).card + 2*D.card := by omega
    exact_mod_cast this
  rw [h1, h3]
  exact add_le_add_right h2 _

end Slab
end LargeTrees.Place

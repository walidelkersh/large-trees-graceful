import LargeTrees.Round.Availability
import LargeTrees.Rows.CoreStep
import LargeTrees.Rows.Sample

/-!
# Rounding against a random draw

`round_draw`: pieces `e` with an index `ix e` and a set `O e` of labels and lengths have weights whose load at every object is at most the probability that
the object is not drawn. For most draws there are disjoint pieces on undrawn objects such that, for every test weight, the undrawn objects that stay
uncovered weigh at most the fractional shortfall plus a small error.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Colour RandomTree.Rounding
open scoped Classical

variable {m : ℕ} {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop}

theorem ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by unfold ind; congr

theorem mean_undrawn (v : Nm m) : mean (product P) (fun y => ind (v ∉ drawn sel y)) = 1 - pr P sel v := by
  have h1 : (fun y : Fin (m+1) → 𝒜 => ind (v ∉ drawn sel y)) = fun y => (1:ℝ) - (if sel (y v.2) v.1 then 1 else 0) := by
    funext y
    by_cases h : v ∈ drawn sel y
    · rw [ind_neg (not_not.2 h), if_pos ((mem_drawn sel y v).1 h), sub_self]
    · rw [ind_pos h, if_neg fun h2 => h ((mem_drawn sel y v).2 h2), sub_zero]
  rw [h1, RandomTree.Colour.sub, constant, mean_one]

/-- Undrawn weight. -/
def und (sel : 𝒜 → Fin 3 → Prop) (ω : Nm m → ℝ) (y : Fin (m+1) → 𝒜) : ℝ := ∑ v, ω v * ind (v ∉ drawn sel y)

theorem und_mean (ω : Nm m → ℝ) : mean (product P) (und sel ω) = ∑ v, ω v * (1 - pr P sel v) := by
  unfold und
  rw [mean_fsum]
  exact sum_congr rfl fun v _ => by rw [RandomTree.Colour.mul, mean_undrawn]

/-- The undrawn weight is close to its mean. -/
theorem und_tail {ω : Nm m → ℝ} {B S b : ℝ} (hB : 0 < B) (hω : ∀ v, 0 ≤ ω v ∧ ω v ≤ B) (hS : ∑ v, ω v ≤ S) (hS0 : 0 < S) (hb : 0 ≤ b) :
    prob (product P) (fun y => b ≤ |und sel ω y - ∑ v, ω v * (1 - pr P sel v)|) ≤ 2 * exp (-(b^2/(2*(3*B*S)))) := by
  rw [← und_mean (P:=P)]
  let c : Fin (m+1) → ℝ := fun i => ∑ k : Fin 3, ω (k, i)
  have hc0 (i) : 0 ≤ c i := sum_nonneg fun k _ => (hω _).1
  have hc1 (i) : c i ≤ 3 * B := by
    refine (sum_le_card_nsmul _ _ B fun k _ => (hω _).2).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hc2 : ∑ i, c i ≤ S := by
    refine le_trans (le_of_eq ?_) hS
    rw [Fintype.sum_prod_type, sum_comm]
  refine LargeTrees.Round.tail P (c:=c) (fun i x a a' => ?_) (by positivity) ?_ hb
  · unfold und
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 (v : Nm m) : |ω v * ind (v ∉ drawn sel (update x i a)) - ω v * ind (v ∉ drawn sel (update x i a'))| ≤ if v.2 = i then ω v else 0 := by
      split
      · rw [← mul_sub, abs_mul, abs_of_nonneg (hω v).1]
        refine mul_le_of_le_one_right (hω v).1 (abs_le.2 ⟨?_, ?_⟩)
        · linarith only [ind_nonneg (v ∉ drawn sel (update x i a)), ind_le_one (v ∉ drawn sel (update x i a'))]
        · linarith only [ind_nonneg (v ∉ drawn sel (update x i a')), ind_le_one (v ∉ drawn sel (update x i a))]
      · next h =>
          have h2 (b) : (v ∉ drawn sel (update x i b)) ↔ v ∉ drawn sel x := by rw [mem_drawn, mem_drawn, update_of_ne h]
          have h3 : ind (v ∉ drawn sel (update x i a)) = ind (v ∉ drawn sel (update x i a')) := by rw [propext (h2 a), propext (h2 a')]
          rw [h3, sub_self, abs_zero]
    refine (sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => by rw [sum_ite_eq' univ i, if_pos (mem_univ _)]
  · calc ∑ i, (c i)^2 ≤ ∑ i, 3 * B * c i := sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hc1 i) (hc0 i)
      _ = 3 * B * ∑ i, c i := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)

/-- Family of pieces that can be rounded. -/
structure Pcs (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) {ι E : Type} [Fintype E] (ix : E → ι) (O : E → Finset (Nm m)) (w : E → ℝ) (r : ℕ) (q₀ : ℝ) : Prop where
  half : ∀ v, pr P sel v ≤ 1/2
  wnn : ∀ e, 0 ≤ w e
  rank : ∀ e, (O e).card + 1 ≤ r
  apart : ∀ e, ∀ u ∈ O e, ∀ v ∈ O e, u ≠ v → u.2 ≠ v.2
  idx : ∀ i, ∑ e, w e * ind (ix e = i) ≤ 1
  obj : ∀ v, ∑ e, w e * ind (v ∈ O e) ≤ 1 - pr P sel v
  lnk : ∀ u v, u ≠ v → ∑ e, w e * ind (u ∈ O e ∧ v ∈ O e) ≤ q₀
  lnx : ∀ i v, ∑ e, w e * ind (ix e = i ∧ v ∈ O e) ≤ q₀

/-- Weight of the undrawn objects outside the chosen pieces. -/
def unc (sel : 𝒜 → Fin 3 → Prop) {E : Type} (O : E → Finset (Nm m)) (ω : Nm m → ℝ) (M : Finset E) (y : Fin (m+1) → 𝒜) : ℝ :=
  ∑ v, ω v * ind (v ∉ drawn sel y ∧ ∀ e ∈ M, v ∉ O e)

variable {ι E J : Type} [Fintype ι] [Fintype E] [Fintype J] {ix : E → ι} {O : E → Finset (Nm m)} {w : E → ℝ} {r : ℕ} {q₀ : ℝ}

/-- Tokens of a piece. -/
def ptk (ix : E → ι) (O : E → Finset (Nm m)) (e : E) : Finset (ι ⊕ Nm m) := ({ix e} : Finset ι).disjSum (O e)

omit [Fintype ι] [Fintype E] in
theorem inl_ptk {i : ι} {e : E} : Sum.inl i ∈ ptk ix O e ↔ ix e = i := by
  rw [ptk, inl_mem_disjSum, mem_singleton]; exact eq_comm
omit [Fintype ι] [Fintype E] in
theorem inr_ptk {v : Nm m} {e : E} : Sum.inr v ∈ ptk ix O e ↔ v ∈ O e := by rw [ptk, inr_mem_disjSum]

omit [Fintype ι] in
theorem ptk_load (t : ι ⊕ Nm m) : load (ptk ix O) w t = ∑ e, w e * ind (t ∈ ptk ix O e) :=
  sum_congr rfl fun e _ => by rw [ind_eq]; rfl

omit [Fintype ι] in
theorem ptk_link (t t' : ι ⊕ Nm m) : link (ptk ix O) w t t' = ∑ e, w e * ind (t ∈ ptk ix O e ∧ t' ∈ ptk ix O e) :=
  sum_congr rfl fun e _ => by
    show w e * (if t ∈ ptk ix O e then 1 else 0) * (if t' ∈ ptk ix O e then 1 else 0) = _
    by_cases h1 : t ∈ ptk ix O e <;> by_cases h2 : t' ∈ ptk ix O e <;> simp [ind, h1, h2]

/-- Availability of a token, normalised. -/
def avx (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) : ι ⊕ Nm m → (Fin (m+1) → 𝒜) → ℝ
  | .inl _, _ => 1
  | .inr v, y => (1 - pr P sel v)⁻¹ * ind (v ∉ drawn sel y)

/-- Coordinates of a token. -/
def bts : ι ⊕ Nm m → Finset (Fin (m+1))
  | .inl _ => ∅
  | .inr v => {v.2}

theorem Pcs.avail (h : Pcs P sel ix O w r q₀) : LargeTrees.Round.Avail (ptk ix O) w P bts (avx P sel) 3 2 r where
  dep t x y hxy := by
    rcases t with i | v
    · rfl
    · have h1 : (v ∉ drawn sel x) = (v ∉ drawn sel y) := by rw [mem_drawn, mem_drawn, hxy v.2 (mem_singleton_self _)]
      show _ * ind _ = _ * ind _
      rw [h1]
  nn t y := by
    rcases t with i | v
    · exact zero_le_one
    · exact mul_nonneg (inv_nonneg.2 (by linarith only [h.half v])) (ind_nonneg _)
  le t y := by
    rcases t with i | v
    · exact one_le_two
    · refine (mul_le_of_le_one_right (inv_nonneg.2 (by linarith only [h.half v])) (ind_le_one _)).trans ?_
      rw [inv_le_comm₀ (by linarith only [h.half v]) two_pos]
      linarith only [h.half v]
  mean_one t := by
    rcases t with i | v
    · exact constant _ 1
    · show mean _ (fun y => _ * ind _) = 1
      rw [RandomTree.Colour.mul, mean_undrawn, inv_mul_cancel₀]
      linarith only [h.half v]
  small t := by
    rcases t with i | v
    · show (((∅ : Finset (Fin (m+1))).card : ℕ) : ℝ) ≤ 3; norm_num
    · show ((({v.2} : Finset (Fin (m+1))).card : ℕ) : ℝ) ≤ 3; norm_num
  few i := by
    have h1 : (univ.filter fun t : ι ⊕ Nm m => i ∈ bts t).card ≤ ((univ : Finset (Fin 3)).image fun k => (Sum.inr (k, i) : ι ⊕ Nm m)).card := by
      refine card_le_card fun t ht => ?_
      have h2 := (mem_filter.1 ht).2
      rcases t with j | v
      · exact absurd h2 (not_mem_empty _)
      · exact mem_image.2 ⟨v.1, mem_univ _, by rw [mem_singleton.1 h2]⟩
    exact_mod_cast h1.trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  disj e t ht t' ht' hne := by
    rcases t with i | v
    · exact disjoint_empty_left _
    rcases t' with i | v'
    · exact disjoint_empty_right _
    exact disjoint_singleton.2 (h.apart e v (inr_ptk.1 ht) v' (inr_ptk.1 ht') fun h1 => hne (h1 ▸ rfl))
  nonempty e := ⟨.inl (ix e), inl_ptk.2 rfl⟩
  rank e := by rw [ptk, card_disjSum, card_singleton, add_comm]; exact h.rank e
  wnn := h.wnn
  cap t y := by
    rw [ptk_load]
    rcases t with i | v
    · simp only [inl_ptk]; exact (one_mul _).le.trans (h.idx i)
    · simp only [inr_ptk]
      have h1 : 0 < 1 - pr P sel v := by linarith only [h.half v]
      calc _ ≤ (1 - pr P sel v)⁻¹ * (1 - pr P sel v) := mul_le_mul (mul_le_of_le_one_right (inv_nonneg.2 h1.le) (ind_le_one _)) (h.obj v)
            (sum_nonneg fun e _ => mul_nonneg (h.wnn e) (ind_nonneg _)) (inv_nonneg.2 h1.le)
        _ = 1 := inv_mul_cancel₀ h1.ne'

omit [Fintype ι] in
theorem Pcs.links (h : Pcs P sel ix O w r q₀) (hq : 0 ≤ q₀) (t t' : ι ⊕ Nm m) (hne : t ≠ t') : link (ptk ix O) w t t' ≤ q₀ := by
  rw [ptk_link]
  rcases t with i | v <;> rcases t' with i' | v'
  · simp only [inl_ptk]
    rw [sum_eq_zero fun e _ => by rw [ind_neg fun h1 => hne (by rw [← h1.1, ← h1.2]), mul_zero]]
    exact hq
  · simp only [inl_ptk, inr_ptk]; exact h.lnx i v'
  · simp only [inl_ptk, inr_ptk, and_comm (a:=v ∈ _)]; exact h.lnx i' v
  · simp only [inr_ptk]; exact h.lnk v v' fun h1 => hne (h1 ▸ rfl)

omit [Fintype 𝒜] [Fintype E] in
/-- Undrawn weight = uncovered + covered. -/
theorem unc_add (ω : Nm m → ℝ) {M : Finset E} {y : Fin (m+1) → 𝒜} (h1 : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint (O e) (O e')) (h2 : ∀ e ∈ M, ∀ v ∈ O e, v ∉ drawn sel y) :
    unc sel O ω M y + ∑ e ∈ M, ∑ v ∈ O e, ω v = und sel ω y := by
  rw [← sum_biUnion fun e he e' he' hne => h1 e he e' he' hne, unc, und]
  have h3 : ∑ v ∈ M.biUnion O, ω v = ∑ v, ω v * ind (v ∈ M.biUnion O) := by
    rw [← sum_subset (subset_univ (M.biUnion O)) fun v _ hv => by rw [ind_neg hv, mul_zero]]
    exact sum_congr rfl fun v hv => by rw [ind_pos hv, mul_one]
  rw [h3, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ M.biUnion O
  · obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
    rw [ind_neg fun h => h.2 e he hve, ind_pos hv, ind_pos (h2 e he v hve), mul_zero, zero_add]
  · have h4 : ∀ e ∈ M, v ∉ O e := fun e he hve => hv (mem_biUnion.2 ⟨e, he, hve⟩)
    rw [ind_neg hv, mul_zero, add_zero]
    congr 2
    exact propext ⟨fun h => h.1, fun h => ⟨h, h4⟩⟩

/-- **Rounding against a draw.** -/
theorem round_draw {r : ℕ} {K ε : ℝ} (hr : 1 ≤ r) (hK : 0 < K) (hε : 0 < ε) : ∃ q₀ γ c : ℝ, 0 < q₀ ∧ 0 < γ ∧ 0 < c ∧
    ∀ (m : ℕ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (ι E J : Type) [Fintype ι] [Fintype E] [Fintype J]
      (ix : E → ι) (O : E → Finset (Nm m)) (w : E → ℝ) (ω : J → Nm m → ℝ) (N B : ℝ), Pcs P sel ix O w r q₀ → 0 < N → 0 < B →
      (∀ j v, 0 ≤ ω j v ∧ ω j v ≤ B) → (∀ j, ∑ v, ω j v ≤ K * N) → B * (log (2 * Fintype.card J + 1) + 1) ≤ γ * N →
      prob (product P) (fun y => ¬ ∃ M : Finset E, (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ix e ≠ ix e' ∧ Disjoint (O e) (O e')) ∧
        (∀ e ∈ M, ∀ v ∈ O e, v ∉ drawn sel y) ∧
        ∀ j, unc sel O (ω j) M y ≤ ∑ v, ω j v * (1 - pr P sel v - ∑ e, w e * ind (v ∈ O e)) + ε * N) ≤ 6 * Fintype.card J * exp (-(c * N / B)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨q₀, γ, c, hq, hγ, hc, main⟩ := LargeTrees.Round.round_avail (K:=K) (ε:=ε/2) (R:=3) (p:=2) hr hK (half_pos hε) (by norm_num) one_le_two
  refine ⟨q₀, γ/r, min (c/r) (ε^2/(24*K)), hq, by positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro m 𝒜 _ P sel ι E J _ _ _ ix O w ω N B hP hN hB hω hωK hlog
  let C (j : J) (e : E) : ℝ := ∑ v ∈ O e, ω j v
  have hC0 (j e) : 0 ≤ C j e := sum_nonneg fun v _ => (hω j v).1
  have hC1 (j e) : C j e ≤ r * B := by
    refine (sum_le_card_nsmul _ _ B fun v _ => (hω j v).2).trans ?_
    rw [nsmul_eq_mul]
    have h1 := hP.rank e
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (O e).card ≤ r by omega)) hB.le
  have hCw (j) : ∑ e, w e * C j e = ∑ v, ω j v * ∑ e, w e * ind (v ∈ O e) := by
    simp only [C, mul_sum]
    rw [sum_comm]
    have h1 (e : E) : ∑ v ∈ O e, w e * ω j v = ∑ v, ω j v * (w e * ind (v ∈ O e)) := by
      rw [← sum_subset (subset_univ (O e)) fun v _ hv => by rw [ind_neg hv, mul_zero, mul_zero]]
      exact sum_congr rfl fun v hv => by rw [ind_pos hv]; ring
    rw [sum_comm]
    exact (sum_congr rfl fun e _ => h1 e).trans sum_comm
  have hload1 (v) : ∑ e, w e * ind (v ∈ O e) ≤ 1 := (hP.obj v).trans (by linarith only [(pr_mem P sel v).1])
  have t1 := main (ι ⊕ Nm m) E J (Fin (m+1)) 𝒜 (ptk ix O) w C P bts (avx P sel) N (r*B) hP.avail hN (by positivity) (hP.links hq.le)
    (fun j e => ⟨hC0 j e, hC1 j e⟩) (fun j => by
      rw [hCw]
      exact (sum_le_sum fun v _ => mul_le_of_le_one_right (hω j v).1 (hload1 v)).trans (hωK j)) (by
      have h1 := mul_le_mul_of_nonneg_left hlog hr0.le
      have h2 : (r:ℝ) * (γ/r*N) = γ * N := by field_simp
      rw [h2] at h1
      linarith only [h1])
  have t2 (j : J) := und_tail (P:=P) (sel:=sel) (ω:=ω j) (B:=B) (S:=K*N) (b:=ε/2*N) hB (hω j) (hωK j) (by positivity) (by positivity)
  let V : Option J → (Fin (m+1) → 𝒜) → Prop
    | none, y => ¬ ∃ M : Finset E, Matching (ptk ix O) M ∧ (∀ e ∈ M, ∀ t ∈ ptk ix O e, avx P sel t y ≠ 0) ∧ ∀ j, |(∑ e ∈ M, C j e) - ∑ e, w e * C j e| ≤ ε/2*N
    | some j, y => ε/2*N ≤ |und sel (ω j) y - ∑ v, ω j v * (1 - pr P sel v)|
  refine (union_bound (product P) _ V fun y hy => ?_).trans ?_
  · refine Classical.byContradiction fun hno => hy ?_
    have h0 (o) : ¬ V o y := fun h => hno ⟨o, h⟩
    obtain ⟨M, a1, a2, a3⟩ := not_not.1 (h0 none)
    have b1 (e) (he : e ∈ M) (e') (he' : e' ∈ M) (hne : e ≠ e') : ix e ≠ ix e' ∧ Disjoint (O e) (O e') := by
      have h1 := a1 e he e' he' hne
      refine ⟨fun h2 => disjoint_left.1 h1 (inl_ptk.2 rfl) (inl_ptk.2 h2.symm), disjoint_left.2 fun v hv hv' => disjoint_left.1 h1 (inr_ptk.2 hv) (inr_ptk.2 hv')⟩
    have b2 (e) (he : e ∈ M) (v) (hv : v ∈ O e) : v ∉ drawn sel y := fun h => a2 e he (.inr v) (inr_ptk.2 hv) (by
      show _ * ind _ = _
      rw [ind_neg (not_not.2 h), mul_zero])
    refine ⟨M, b1, b2, fun j => ?_⟩
    have b3 := unc_add (sel:=sel) (ω j) (fun e he e' he' hne => (b1 e he e' he' hne).2) b2
    have b4 := (abs_le.1 (a3 j)).1
    have b5 : |und sel (ω j) y - ∑ v, ω j v * (1 - pr P sel v)| < ε/2*N := not_le.1 (h0 (some j))
    have b6 := (abs_lt.1 b5).2
    rw [hCw] at b4
    have b7 : ∑ v, ω j v * (1 - pr P sel v - ∑ e, w e * ind (v ∈ O e)) = ∑ v, ω j v * (1 - pr P sel v) - ∑ v, ω j v * ∑ e, w e * ind (v ∈ O e) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => mul_sub _ _ _
    rw [b7]
    linarith only [b3, b4, b6]
  · rw [Fintype.sum_option]
    have e1 : exp (-(c * N / (r * B))) ≤ exp (-(min (c/r) (ε^2/(24*K)) * N / B)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      rw [show c * N / (r * B) = c/r * N / B by field_simp]
      gcongr
      exact min_le_left _ _
    have e2 : exp (-((ε/2*N)^2/(2*(3*B*(K*N))))) ≤ exp (-(min (c/r) (ε^2/(24*K)) * N / B)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      rw [show (ε/2*N)^2/(2*(3*B*(K*N))) = ε^2/(24*K) * N / B by field_simp; ring]
      gcongr
      exact min_le_right _ _
    refine (add_le_add t1 (sum_le_card_nsmul _ _ _ fun j _ => (t2 j).trans (mul_le_mul_of_nonneg_left e2 two_pos.le))).trans ?_
    rw [card_univ, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left e1 (show (0:ℝ) ≤ 4 * Fintype.card J by positivity)
    linarith only [h1]

end LargeTrees.Rows

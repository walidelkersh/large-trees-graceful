import LargeTrees.Place.Medium.Pieces
import LargeTrees.Rows.RoundDraw

/-!
# Pair weights of the bulk for medium piles

`link_le`: two different objects lie in a common piece with small total weight. For leaves the two objects fix the label of the parent; for blocks they
fix two independent offsets and leave few bases.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open RandomTree.Colour (prob)
open scoped Classical

variable {m L w : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {S : Blk Lf} {J H : ℕ} {T Ψ : ℕ → ℝ} {hw : 0 < w}

/-! ### Slots of a block -/

/-- Number in a slot: a label (`false`) or a length (`true`). -/
def sv (m s : ℕ) (σ : Fin L → Fin w) (a : Bool × ℕ) : ℕ := if a.1 then slen m s σ a.2 else slab m s σ a.2

/-- Slots of a block. -/
def slt (L : ℕ) : Finset (Bool × ℕ) := (range L).image (fun i => (false, i)) ∪ (range (L-1)).image fun i => (true, i)

/-- Offsets used by a slot. -/
def crd (a : Bool × ℕ) : Finset ℕ := if a.1 then {a.2, a.2+1} else {a.2}

theorem slt_card : (slt L).card ≤ 2*L := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_range, card_range]; omega

theorem slt_crd {a : Bool × ℕ} (ha : a ∈ slt L) {j : ℕ} (hj : j ∈ crd a) : j < L := by
  rcases mem_union.1 ha with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h <;> have hi := mem_range.1 hi
  · rw [mem_singleton.1 hj]; exact hi
  · rcases mem_insert.1 hj with h1 | h1
    · rw [h1]; dsimp only; omega
    · rw [mem_singleton.1 h1]; dsimp only; omega

theorem off_upd (σ : Fin L → Fin w) (j : Fin L) (x : Fin w) (i : ℕ) : off (update σ j x) i = if i = j.val then x.val else off σ i := by
  unfold off
  by_cases h : i < L
  · rw [dif_pos h, dif_pos h]
    by_cases h1 : i = j.val
    · rw [if_pos h1]
      have h2 : (⟨i, h⟩ : Fin L) = j := Fin.ext h1
      rw [h2, update_self]
    · rw [if_neg h1, update_of_ne fun h2 => h1 (congrArg Fin.val h2)]
  · rw [dif_neg h, dif_neg h, if_neg (by have := j.isLt; omega)]

theorem sv_keep (s : ℕ) (σ : Fin L → Fin w) {a : Bool × ℕ} {j : Fin L} (hj : j.val ∉ crd a) (x : Fin w) : sv m s (update σ j x) a = sv m s σ a := by
  obtain ⟨b, i⟩ := a
  cases b
  · have h1 : i ≠ j.val := fun h => hj (mem_singleton.2 h.symm)
    simp only [sv, Bool.false_eq_true, if_false, slab, off_upd, if_neg h1]
  · have h1 : i ≠ j.val := fun h => hj (mem_insert.2 (.inl h.symm))
    have h2 : i+1 ≠ j.val := fun h => hj (mem_insert.2 (.inr (mem_singleton.2 h.symm)))
    simp only [sv, if_true, slen, off_upd, if_neg h1, if_neg h2]

theorem sv_inj (hw : 0 < w) {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) (σ : Fin L → Fin w) {a : Bool × ℕ} {j : Fin L} (hj : j.val ∈ crd a) {x x' : Fin w}
    (h : sv m s (update σ j x) a = sv m s (update σ j x') a) : x = x' := by
  obtain ⟨b, i⟩ := a
  have hx := x.isLt
  have hx' := x'.isLt
  have o1 := off_lt hw σ i
  have o2 := off_lt hw σ (i+1)
  refine Fin.ext ?_
  cases b
  · have h1 : i = j.val := (mem_singleton.1 hj).symm
    simp only [sv, Bool.false_eq_true, if_false, slab, off_upd, if_pos h1] at h
    split at h <;> omega
  · simp only [sv, if_true, slen, off_upd] at h
    rcases mem_insert.1 hj with h1 | h1
    · have h1 : i = j.val := h1.symm
      rw [if_pos h1, if_neg (by omega), if_pos h1, if_neg (by omega)] at h
      omega
    · have h1 : i+1 = j.val := (mem_singleton.1 h1).symm
      rw [if_neg (by omega), if_pos h1, if_neg (by omega), if_pos h1] at h
      omega

theorem crd_ne {a b : Bool × ℕ} (h : a ≠ b) : (∃ j ∈ crd a, j ∉ crd b) ∨ ∃ j ∈ crd b, j ∉ crd a := by
  obtain ⟨b1, i⟩ := a
  obtain ⟨b2, i'⟩ := b
  cases b1 <;> cases b2
  · exact .inl ⟨i, mem_singleton_self _, fun h1 => h (by rw [mem_singleton.1 h1])⟩
  · right
    by_cases h1 : i = i'
    · exact ⟨i'+1, mem_insert.2 (.inr (mem_singleton_self _)), fun h2 => by have := mem_singleton.1 h2; dsimp only at this; omega⟩
    · exact ⟨i', mem_insert_self _ _, fun h2 => h1 (mem_singleton.1 h2).symm⟩
  · left
    by_cases h1 : i' = i
    · exact ⟨i+1, mem_insert.2 (.inr (mem_singleton_self _)), fun h2 => by have := mem_singleton.1 h2; dsimp only at this; omega⟩
    · exact ⟨i, mem_insert_self _ _, fun h2 => h1 (mem_singleton.1 h2).symm⟩
  · have h1 : i ≠ i' := fun h1 => h (by rw [h1])
    rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
    · refine .inl ⟨i, mem_insert_self _ _, fun h3 => ?_⟩
      rcases mem_insert.1 h3 with h4 | h4
      · exact h1 h4
      · have := mem_singleton.1 h4; dsimp only at this; omega
    · refine .inr ⟨i', mem_insert_self _ _, fun h3 => ?_⟩
      rcases mem_insert.1 h3 with h4 | h4
      · exact h1 h4.symm
      · have := mem_singleton.1 h4; dsimp only at this; omega

/-- Two slots with prescribed numbers. -/
theorem pair_prob' {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) {a b : Bool × ℕ} (ha : a ∈ slt L) (hb : b ∈ slt L) (h : ∃ j ∈ crd a, j ∉ crd b) (x y : ℕ) :
    prob (offs (Fin L) w hw) (fun σ => sv m s σ a = x ∧ sv m s σ b = y) ≤ (1:ℝ)/w * (1/w) := by
  obtain ⟨j, hj, hj'⟩ := h
  have one {a : Bool × ℕ} {j : Fin L} (hj : j.val ∈ crd a) (σ : Fin L → Fin w) (x : ℕ) : ∃ A : Finset (Fin w), A.card ≤ 1 ∧ ∀ i, sv m s (update σ j i) a = x → i ∈ A := by
    refine ⟨univ.filter fun i => sv m s (update σ j i) a = x, card_le_one.2 fun i hi i' hi' => ?_, fun i hi => mem_filter.2 ⟨mem_univ _, hi⟩⟩
    exact sv_inj hw hs σ hj ((mem_filter.1 hi).2.trans (mem_filter.1 hi').2.symm)
  have h2 : b.2 ∈ crd b := by unfold crd; split; exact mem_insert_self _ _; exact mem_singleton_self _
  have h1 := two_offsets hw (u:=(⟨b.2, slt_crd hb h2⟩ : Fin L)) (v:=(⟨j, slt_crd ha hj⟩ : Fin L)) (Q:=fun σ => sv m s σ a = x ∧ sv m s σ b = y)
    (Q':=fun σ => sv m s σ b = y) (k:=1) (k':=1)
    (fun σ => (one (a:=a) (j:=⟨j, slt_crd ha hj⟩) hj σ x).imp fun A hA => ⟨hA.1, fun i hi => hA.2 i hi.1⟩)
    (fun σ i hi => by have h3 := hi.2; rwa [sv_keep s σ (j:=⟨j, slt_crd ha hj⟩) hj'] at h3)
    (fun σ => one (a:=b) (j:=⟨b.2, slt_crd hb h2⟩) h2 σ y)
  simpa using h1

theorem pair_prob {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) {a b : Bool × ℕ} (ha : a ∈ slt L) (hb : b ∈ slt L) (h : a ≠ b) (x y : ℕ) :
    prob (offs (Fin L) w hw) (fun σ => sv m s σ a = x ∧ sv m s σ b = y) ≤ (1:ℝ)/w * (1/w) := by
  rcases crd_ne h with h1 | h1
  · exact pair_prob' hs ha hb h1 x y
  · refine le_trans (le_of_eq ?_) (pair_prob' (hw:=hw) hs hb ha h1 y x)
    congr 1
    funext σ
    exact propext and_comm

/-- Bases for which a slot can have a given number. -/
theorem base_few (hw : 0 < w) (a : Bool × ℕ) (x : ℕ) : ∃ A : Finset ℕ, A.card ≤ 2*w ∧ ∀ s, s + 2*w + 2 + J ≤ m → ∀ σ : Fin L → Fin w, sv m s σ a = x → s ∈ A := by
  obtain ⟨b, i⟩ := a
  cases b
  · by_cases hi : i % 2 = 0
    · refine ⟨Ico (2*x+2-2*w) (2*x+2), by rw [Nat.card_Ico]; omega, fun s hs σ h => ?_⟩
      have h1 := off_lt hw σ i
      simp only [sv, Bool.false_eq_true, if_false, slab, if_pos hi] at h
      exact mem_Ico.2 (by omega)
    · refine ⟨Ico (2*(m-x)+1-2*w) (2*(m-x)+1), by rw [Nat.card_Ico]; omega, fun s hs σ h => ?_⟩
      have h1 := off_lt hw σ i
      simp only [sv, Bool.false_eq_true, if_false, slab, if_neg hi] at h
      exact mem_Ico.2 (by omega)
  · refine ⟨Ico (m-x+1-2*w) (m-x+1), by rw [Nat.card_Ico]; omega, fun s hs σ h => ?_⟩
    have h1 := off_lt hw σ i
    have h2 := off_lt hw σ (i+1)
    simp only [sv, if_true, slen] at h
    exact mem_Ico.2 (by omega)

theorem prob_ind {A : Type} [Fintype A] (p : RandomTree.Colour.Law A) (U : A → Prop) : ∑ a, p.mass a * ind (U a) = prob p U := by
  rw [prob_eq]; exact sum_congr rfl fun a _ => by rw [ind_eq]

/-- Two different slots of blocks. -/
theorem slot_pair (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) {a b : Bool × ℕ} (ha : a ∈ slt L) (hb : b ∈ slt L) (h : a ≠ b) (x y : ℕ) :
    ∑ s : Fin (m+1), S.b s * prob (offs (Fin L) w hw) (fun σ => sv m s σ a = x ∧ sv m s σ b = y) ≤ 2/(L*w) := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have hw0 : (0:ℝ) < w := by exact_mod_cast hw
  obtain ⟨A, hA, hA'⟩ := base_few (m:=m) (L:=L) (J:=J) hw a x
  calc _ ≤ ∑ s : Fin (m+1), 1/L * ((1:ℝ)/w * (1/w)) * ind (s.val ∈ A) := by
        refine sum_le_sum fun s _ => ?_
        by_cases h0 : S.b s = 0
        · rw [h0, zero_mul]; exact mul_nonneg (by positivity) (ind_nonneg _)
        have hs := hS.br s h0
        by_cases h1 : s.val ∈ A
        · rw [ind_pos h1, mul_one]
          refine mul_le_mul ((hS.bP s).trans (div_le_div_of_nonneg_right (hP _) hL.le)) (pair_prob hs ha hb h x y) ?_ (by positivity)
          rw [← prob_ind]; exact sum_nonneg fun σ _ => mul_nonneg ((offs (Fin L) w hw).pos σ) (ind_nonneg _)
        · rw [ind_neg h1, mul_zero, prob_zero _ fun σ h2 => h1 (hA' s hs σ h2.1), mul_zero]
    _ ≤ A.card * (1/L * ((1:ℝ)/w * (1/w))) := sum_few (fun s h _ => h) (fun _ _ => le_rfl) (by positivity)
    _ ≤ (2*w : ℕ) * (1/L * ((1:ℝ)/w * (1/w))) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
    _ = _ := by push_cast; field_simp; ring

omit [Fintype Lf] [Fintype Bk] in
theorem blk_mem (hw : 0 < w) {β : Bk} {s : Fin (m+1)} (hs : s.val + 2*w + 2 + J ≤ m) {σ : Fin L → Fin w} {v : Nm m} (h : v ∈ Obs S (.inr (β, s, σ))) :
    ∃ a ∈ slt L, v.1 = (if a.1 then 2 else 1) ∧ sv m s σ a = v.2.val := by
  have hv : v = ob v.1 v.2.val := (ob_eta v).symm
  have hv2 : v.2.val ≤ m := Nat.lt_succ_iff.1 v.2.isLt
  rcases mem_union.1 h with h1 | h1 <;> obtain ⟨i, hi, h2⟩ := mem_image.1 h1
  · rw [hv, ob_eq (slab_le hw hs σ i) hv2] at h2
    exact ⟨(false, i), mem_union_left _ (mem_image_of_mem _ hi), h2.1.symm, h2.2⟩
  · rw [hv, ob_eq (slen_le s σ i) hv2] at h2
    exact ⟨(true, i), mem_union_right _ (mem_image_of_mem _ hi), h2.1.symm, h2.2⟩

/-- Pair weight of blocks. -/
theorem blk_link (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) {u v : Nm m} (huv : u ≠ v) :
    ∑ β : Bk, ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, wtE S hw (.inr (β, s, σ)) * ind (u ∈ Obs S (.inr (β, s, σ)) ∧ v ∈ Obs S (.inr (β, s, σ))) ≤ 8*L/w := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have hw0 : (0:ℝ) < w := by exact_mod_cast hw
  let F (s : Fin (m+1)) (σ : Fin L → Fin w) : ℝ := ∑ p ∈ (slt L ×ˢ slt L).filter fun p => p.1 ≠ p.2, ind (sv m s σ p.1 = u.2.val ∧ sv m s σ p.2 = v.2.val)
  have hF (s σ) : 0 ≤ F s σ := sum_nonneg fun _ _ => ind_nonneg _
  refine le_trans (b:=∑ β : Bk, ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ) ?_ ((sum_blocks (Bk:=Bk) (hw:=hw) (F:=F) hF hS.b0).trans ?_)
  · refine sum_le_sum fun β _ => sum_le_sum fun s _ => sum_le_sum fun σ _ => ?_
    show S.b s / _ * _ * _ ≤ _
    by_cases h0 : S.b s = 0
    · rw [h0]; simp
    refine mul_le_mul_of_nonneg_left ((ind_mono fun h => ?_).trans (ind_ex _ _)) (mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ))
    obtain ⟨a, ha, a1, a2⟩ := blk_mem hS.hw (hS.br s h0) h.1
    obtain ⟨b, hb, b1, b2⟩ := blk_mem hS.hw (hS.br s h0) h.2
    refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, fun h1 => huv ?_⟩, a2, b2⟩
    dsimp only at h1
    subst h1
    exact Prod.ext (a1.trans b1.symm) (Fin.ext (a2.symm.trans b2))
  · have h1 : ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ = ∑ p ∈ (slt L ×ˢ slt L).filter fun p => p.1 ≠ p.2,
        ∑ s : Fin (m+1), S.b s * prob (offs (Fin L) w hw) (fun σ => sv m s σ p.1 = u.2.val ∧ sv m s σ p.2 = v.2.val) := by
      simp only [F, ← prob_ind, mul_sum]
      rw [sum_comm, sum_comm (s:=(slt L ×ˢ slt L).filter fun p => p.1 ≠ p.2)]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun σ _ => by ring
    rw [h1]
    refine (sum_le_card_nsmul _ _ (2/(L*w) : ℝ) fun p hp => ?_).trans ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 hp
      obtain ⟨h4, h5⟩ := mem_product.1 h2
      exact slot_pair hS hP h4 h5 h3 _ _
    · rw [nsmul_eq_mul]
      have h2 : (((slt L ×ˢ slt L).filter fun p => p.1 ≠ p.2).card : ℝ) ≤ (2*L)*(2*L) := by
        have h3 := (card_filter_le (slt L ×ˢ slt L) fun p => p.1 ≠ p.2).trans ((card_product _ _).le.trans (Nat.mul_le_mul slt_card slt_card))
        exact_mod_cast h3
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      field_simp; ring

/-! ### Leaves -/

/-- Pair weight of leaves. -/
theorem leaf_link (hS : S.Ok m L w J H Bk T Ψ) (hg : ∀ t, S.g t ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ o x, ((univ.filter fun l => S.lo l = o ∧ S.e l = x).card : ℝ) ≤ δ * Wd S o)
    {u v : Nm m} (huv : u ≠ v) :
    ∑ l, ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * ind (u ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t)) ∧ v ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) ≤ 2*δ := by
  -- a label and a length
  have key (y d : ℕ) (hy : y ≤ m) (hd : d ≤ m) : ∑ l, ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) *
      ind ((ob 1 y : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t)) ∧ (ob 2 d : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) ≤ 2*δ := by
    have h1 (l) : ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * ind ((ob 1 y : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t)) ∧ (ob 2 d : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) ≤
        ind (S.e l = ats m (S.lo l) y - d) * (1 / Wd S (S.lo l)) := by
      have h0 : 0 ≤ ind (S.e l = ats m (S.lo l) y - d) * (1 / Wd S (S.lo l)) := mul_nonneg (ind_nonneg _) (div_nonneg zero_le_one (Wd_nonneg _))
      have h2 (t : Fin (m+1)) (ht : (ob 1 y : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t)) ∧ (ob 2 d : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) :
          t.val = ats m (S.lo l) y ∧ t.val - S.e l = d := by
        have ht' : t.val ≤ m := Nat.lt_succ_iff.1 t.isLt
        constructor
        · rcases mem_insert.1 ht.1 with h | h
          · rw [((ob_eq hy (ats_le ht')).1 h).2, ats_ats ht']
          · exact absurd ((ob_eq hy ((Nat.sub_le _ _).trans ht')).1 (mem_singleton.1 h)).1 (by decide)
        · rcases mem_insert.1 ht.2 with h | h
          · exact absurd ((ob_eq hd (ats_le ht')).1 h).1 (by decide)
          · exact ((ob_eq hd ((Nat.sub_le _ _).trans ht')).1 (mem_singleton.1 h)).2.symm
      refine (sum_few (A:={ats m (S.lo l) y}) (fun t ht _ => mem_singleton.2 (h2 t ht).1) (fun t ht => ?_) h0).trans (by rw [card_singleton, Nat.cast_one, one_mul])
      by_cases h3 : S.g t = 0
      · rw [h3, zero_div]; exact h0
      · have h4 := hS.gH _ h3
        have h5 := hS.e0 l
        rw [ind_pos (by have := h2 t ht; omega), one_mul]
        exact div_le_div_of_nonneg_right (hg _) (Wd_nonneg _)
    refine (sum_le_sum fun l _ => h1 l).trans ?_
    have h3 (o : Bool) : ∑ l ∈ univ.filter (fun l => S.lo l = o), ind (S.e l = ats m (S.lo l) y - d) * (1 / Wd S (S.lo l)) ≤ δ := by
      rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], ← sum_mul]
      have h4 : ∑ l ∈ univ.filter (fun l => S.lo l = o), ind (S.e l = ats m o y - d) ≤ δ * Wd S o := by
        refine le_trans (le_of_eq ?_) (hp o (ats m o y - d))
        exact (sum_congr rfl fun l _ => ind_eq _).trans ((sum_boole _ _).trans (by rw [filter_filter]))
      rcases (Wd_nonneg (S:=S) o).eq_or_lt with h5 | h5
      · rw [← h5, div_zero, mul_zero]; exact hδ
      · rw [mul_one_div, div_le_iff₀ h5]; exact h4
    rw [← sum_fiberwise_of_maps_to (g:=S.lo) (t:=univ) (fun _ _ => mem_univ _), Fintype.sum_bool]
    linarith only [h3 true, h3 false]
  have hu : u = ob u.1 u.2.val := (ob_eta u).symm
  have hv : v = ob v.1 v.2.val := (ob_eta v).symm
  have hu2 : u.2.val ≤ m := Nat.lt_succ_iff.1 u.2.isLt
  have hv2 : v.2.val ≤ m := Nat.lt_succ_iff.1 v.2.isLt
  by_cases c1 : u.1 = 1 ∧ v.1 = 2
  · rw [hu, hv, c1.1, c1.2]; exact key _ _ hu2 hv2
  by_cases c2 : u.1 = 2 ∧ v.1 = 1
  · rw [hu, hv, c2.1, c2.2]
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_)) (key _ _ hv2 hu2)
    rw [propext and_comm]
  refine (sum_eq_zero fun l _ => sum_eq_zero fun t _ => ?_).le.trans (by positivity)
  rw [ind_neg fun h => ?_, mul_zero]
  have c3 {a b : Nm m} (h1 : a = b) : a.1 = b.1 := congrArg Prod.fst h1
  rcases mem_insert.1 h.1 with h1 | h1 <;> rcases mem_insert.1 h.2 with h2 | h2
  · exact huv (h1.trans h2.symm)
  · exact c1 ⟨c3 h1, c3 (mem_singleton.1 h2)⟩
  · exact c2 ⟨c3 (mem_singleton.1 h1), c3 h2⟩
  · exact huv ((mem_singleton.1 h1).trans (mem_singleton.1 h2).symm)

/-- **Pair weights.** -/
theorem link_le (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hg : ∀ t, S.g t ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ o x, ((univ.filter fun l => S.lo l = o ∧ S.e l = x).card : ℝ) ≤ δ * Wd S o) {u v : Nm m} (huv : u ≠ v) :
    ∑ e : Edg m L w Lf Bk, wtE S hw e * ind (u ∈ Obs S e ∧ v ∈ Obs S e) ≤ 2*δ + 8*L/w := by
  rw [sum_edge]
  exact add_le_add (leaf_link hS hg hδ hp huv) (blk_link hS hP huv)

/-- Weight of one index together with one object. -/
theorem index_le (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hg : ∀ t, S.g t ≤ 1) {δ : ℝ} (hW : ∀ l, 1 ≤ δ * Wd S (S.lo l)) (hB : (Nonempty Bk) → 1 ≤ δ * Fintype.card Bk)
    (i : Lf ⊕ Bk) (v : Nm m) : ∑ e : Edg m L w Lf Bk, wtE S hw e * ind (Idx e = i ∧ v ∈ Obs S e) ≤ δ := by
  have hv : v = ob v.1 v.2.val := (ob_eta v).symm
  have hv2 : v.2.val ≤ m := Nat.lt_succ_iff.1 v.2.isLt
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  rw [sum_edge]
  rcases i with l₀ | β₀
  · have h2 : ∑ β : Bk, ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, wtE S hw (.inr (β, s, σ) : Edg m L w Lf Bk) * ind (Idx (.inr (β, s, σ) : Edg m L w Lf Bk) = .inl l₀ ∧ v ∈ Obs S (.inr (β, s, σ))) = 0 :=
      sum_eq_zero fun β _ => sum_eq_zero fun s _ => sum_eq_zero fun σ _ => by rw [ind_neg (fun h => Sum.inr_ne_inl h.1), mul_zero]
    rw [h2, add_zero, sum_eq_single l₀ (fun l _ hl => sum_eq_zero fun t _ => by rw [ind_neg fun h => hl (Sum.inl.inj h.1), mul_zero]) fun h => absurd (mem_univ _) h]
    have hW0 : 0 < Wd S (S.lo l₀) := by
      refine lt_of_le_of_ne (Wd_nonneg _) fun h => ?_
      have := hW l₀
      rw [← h, mul_zero] at this
      exact absurd this (by norm_num)
    have h3 : 1 / Wd S (S.lo l₀) ≤ δ := (div_le_iff₀ hW0).2 (hW l₀)
    refine le_trans (sum_few (A:={if v.1 = 1 then ats m (S.lo l₀) v.2.val else v.2.val + S.e l₀}) (B:=1 / Wd S (S.lo l₀)) (fun t ht h0 => mem_singleton.2 ?_)
      (fun t _ => div_le_div_of_nonneg_right (hg _) hW0.le) (by positivity)) (by rw [card_singleton, Nat.cast_one, one_mul]; exact h3)
    have ht' : t.val ≤ m := Nat.lt_succ_iff.1 t.isLt
    have h4 := hS.gH t.val fun h => h0 (by show S.g t / _ = 0; rw [h, zero_div])
    have h5 := hS.e0 l₀
    rcases mem_insert.1 ht.2 with h | h
    · rw [hv, ob_eq hv2 (ats_le ht')] at h
      rw [if_pos h.1, h.2, ats_ats ht']
    · have h := mem_singleton.1 h
      rw [hv, ob_eq hv2 ((Nat.sub_le _ _).trans ht')] at h
      rw [if_neg (by rw [h.1]; decide)]
      omega
  · have h2 : ∑ l, ∑ t : Fin (m+1), wtE S hw (.inl (l, t) : Edg m L w Lf Bk) * ind (Idx (.inl (l, t) : Edg m L w Lf Bk) = .inr β₀ ∧ v ∈ Obs S (.inl (l, t) : Edg m L w Lf Bk)) = 0 :=
      sum_eq_zero fun l _ => sum_eq_zero fun t _ => by rw [ind_neg (fun h => Sum.inl_ne_inr h.1), mul_zero]
    have hB1 := hB ⟨β₀⟩
    have hB0 : (0:ℝ) < Fintype.card Bk := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β₀⟩
    rw [h2, zero_add, sum_eq_single β₀ (fun β _ hl => sum_eq_zero fun s _ => sum_eq_zero fun σ _ => by rw [ind_neg fun h => hl (Sum.inr.inj h.1), mul_zero]) fun h => absurd (mem_univ _) h]
    let F (s : Fin (m+1)) (σ : Fin L → Fin w) : ℝ :=
      if v.1 = 1 then ∑ i ∈ range L, ind (slab m s σ i = v.2.val) else if v.1 = 2 then ∑ i ∈ range (L-1), ind (slen m s σ i = v.2.val) else 0
    have h6 : ∀ σ : Fin L → Fin w, ∑ s : Fin (m+1), S.b s * F s σ ≤ 1 := fun σ => by
      dsimp only [F]
      split
      · exact (block_lab hS σ hv2).trans (hP _)
      split
      · refine (block_len hS σ _).trans ?_
        split
        · exact hP _
        · exact zero_le_one
      · simp only [mul_zero, sum_const_zero]; exact zero_le_one
    calc _ ≤ ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ := by
          refine sum_le_sum fun s _ => sum_le_sum fun σ _ => ?_
          show S.b s / _ * _ * _ ≤ _
          by_cases h0 : S.b s = 0
          · rw [h0]; simp
          · exact mul_le_mul_of_nonneg_left ((ind_mono fun h => h.2).trans (blk_ind hS.hw β₀ (hS.br s h0) σ v))
              (mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ))
      _ = 1 / Fintype.card Bk * ∑ σ : Fin L → Fin w, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ => by ring
      _ ≤ 1 / Fintype.card Bk * 1 := mul_le_mul_of_nonneg_left (mean_bd h6) (by positivity)
      _ ≤ δ := by rw [mul_one, div_le_iff₀ hB0]; exact hB1

end LargeTrees.Place.Med

import LargeTrees.Rows.CoreStep

/-!
# Pieces of the bulk for medium piles

Two kinds of pieces: a leaf `l` with its label at distance `t` from the end where its parent sits, and a block of `L` consecutive chain vertices whose
labels alternate between the two ends, with base `s` and random offsets. `lab_le`, `len_le`: upper bounds for the loads.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows
open scoped Classical

variable {m L w : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk]

/-- Pieces: leaf and distance, or block, base and offsets. -/
abbrev Edg (m L w : ℕ) (Lf Bk : Type) := (Lf × Fin (m+1)) ⊕ (Bk × Fin (m+1) × (Fin L → Fin w))

/-- Data of the bulk: end and distance of the parents, rates. -/
structure Blk (Lf : Type) where
  lo : Lf → Bool
  e : Lf → ℕ
  g : ℕ → ℝ
  b : ℕ → ℝ

/-- Label at distance `t` from an end. -/
def ats (m : ℕ) (o : Bool) (t : ℕ) : ℕ := if o then t else m - t

/-- Offset of a slot. -/
def off (σ : Fin L → Fin w) (i : ℕ) : ℕ := if h : i < L then (σ ⟨i, h⟩).val else 0
/-- Label of a slot. -/
def slab (m s : ℕ) (σ : Fin L → Fin w) (i : ℕ) : ℕ := if i % 2 = 0 then s/2 + off σ i else m - ((s+1)/2 + off σ i)
/-- Length after a slot. -/
def slen (m s : ℕ) (σ : Fin L → Fin w) (i : ℕ) : ℕ := m - (s + off σ i + off σ (i+1))

variable (S : Blk Lf)

/-- Labels and lengths of a piece. -/
def Obs : Edg m L w Lf Bk → Finset (Nm m)
  | .inl (l, t) => {ob 1 (ats m (S.lo l) t), ob 2 (t.val - S.e l)}
  | .inr (_, s, σ) => (range L).image (fun i => ob 1 (slab m s σ i)) ∪ (range (L-1)).image fun i => ob 2 (slen m s σ i)

/-- Index of a piece. -/
def Idx : Edg m L w Lf Bk → Lf ⊕ Bk
  | .inl (l, _) => .inl l
  | .inr (β, _) => .inr β

/-- Number of leaves on a side. -/
def Wd (o : Bool) : ℝ := ((univ.filter fun l => S.lo l = o).card : ℝ)

/-- Weight of a piece. -/
def wtE (hw : 0 < w) : Edg m L w Lf Bk → ℝ
  | .inl (l, t) => S.g t / Wd S (S.lo l)
  | .inr (_, s, σ) => S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ

/-- Numerical conditions: `H` bounds the distances of the parents, `T` the leaf rate at every shifted distance, `Ψ` the chain density. -/
structure Blk.Ok (m L w J H : ℕ) (Bk : Type) [Fintype Bk] (T Ψ : ℕ → ℝ) : Prop where
  hw : 0 < w
  L2 : L % 2 = 0
  L0 : 0 < L
  e0 : ∀ l, S.e l ≤ H
  g0 : ∀ t, 0 ≤ S.g t
  gH : ∀ t, S.g t ≠ 0 → H < t
  gT : ∀ t h, h ≤ H → S.g (t+h) ≤ T t
  T0 : ∀ t, 0 ≤ T t
  gs : ∀ o, ∑ t : Fin (m+1), S.g t ≤ Wd S o
  b0 : ∀ s, 0 ≤ S.b s
  br : ∀ s, S.b s ≠ 0 → s + 2*w + 2 + J ≤ m
  bP : ∀ s, S.b s ≤ Ψ (s/2) / L
  P0 : ∀ k, 0 ≤ Ψ k
  Pm : ∀ k k', k ≤ k' → Ψ k ≤ Ψ k'
  bs : ∑ s : Fin (m+1), S.b s ≤ Fintype.card Bk

variable {S} {J H : ℕ} {T Ψ : ℕ → ℝ} {hw : 0 < w}

theorem off_lt (hw : 0 < w) (σ : Fin L → Fin w) (i : ℕ) : off σ i < w := by
  unfold off; split
  · exact Fin.is_lt _
  · exact hw

theorem Wd_nonneg (o : Bool) : 0 ≤ Wd S o := Nat.cast_nonneg _

/-- A sum over few numbers. -/
theorem sum_few {f : Fin (m+1) → ℝ} {p : Fin (m+1) → Prop} {A : Finset ℕ} {B : ℝ} (h : ∀ a, p a → f a ≠ 0 → a.val ∈ A) (hf : ∀ a, p a → f a ≤ B) (hB : 0 ≤ B) :
    ∑ a, f a * ind (p a) ≤ A.card * B := by
  calc ∑ a, f a * ind (p a) ≤ ∑ a : Fin (m+1), if a.val ∈ A then B else 0 := by
        refine sum_le_sum fun a _ => ?_
        by_cases hp : p a
        · rw [ind_pos hp, mul_one]
          by_cases h0 : f a = 0
          · rw [h0]; split; exact hB; exact le_rfl
          · rw [if_pos (h a hp h0)]; exact hf a hp
        · rw [ind_neg hp, mul_zero]; split; exact hB; exact le_rfl
    _ = ((univ.filter fun a : Fin (m+1) => a.val ∈ A).card : ℝ) * B := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hB
        exact card_le_card_of_injOn Fin.val (fun a ha => (mem_filter.1 ha).2) fun _ _ _ _ h => Fin.ext h

/-- Average over the leaves of each side. -/
theorem sum_side {F : Bool → ℝ} (hF : ∀ o, 0 ≤ F o) : ∑ l, F (S.lo l) / Wd S (S.lo l) ≤ F true + F false := by
  have h1 (o : Bool) : ∑ l ∈ univ.filter (fun l => S.lo l = o), F (S.lo l) / Wd S (S.lo l) ≤ F o := by
    rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], sum_const, nsmul_eq_mul]
    show Wd S o * (F o / Wd S o) ≤ F o
    rcases (Wd_nonneg (S:=S) o).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact hF o
    · rw [mul_div_cancel₀ _ h.ne']
  rw [← sum_fiberwise_of_maps_to (g:=S.lo) (t:=univ) (fun _ _ => mem_univ _), Fintype.sum_bool]
  exact add_le_add (h1 true) (h1 false)

theorem ats_ats {o : Bool} {t : ℕ} (h : t ≤ m) : ats m o (ats m o t) = t := by unfold ats; split <;> omega
theorem ats_le {o : Bool} {t : ℕ} (h : t ≤ m) : ats m o t ≤ m := by unfold ats; split <;> omega

theorem ob_eq {i i' : Fin 3} {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) : (ob i x : Nm m) = ob i' y ↔ i = i' ∧ x = y := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun v : Nm m => v.2.val) h
    dsimp only at h2
    rw [ob_val hx, ob_val hy] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem slab_le (hw : 0 < w) {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) (σ : Fin L → Fin w) (i : ℕ) : slab m s σ i ≤ m := by
  have := off_lt hw σ i
  unfold slab; split <;> omega
theorem slen_le (s : ℕ) (σ : Fin L → Fin w) (i : ℕ) : slen m s σ i ≤ m := Nat.sub_le _ _

theorem sum_edge {F : Edg m L w Lf Bk → ℝ} : ∑ e, F e = ∑ l, ∑ t, F (.inl (l, t)) + ∑ β, ∑ s, ∑ σ, F (.inr (β, s, σ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

omit [Fintype Lf] in
/-- Sum over blocks, with one factor for all blocks. -/
theorem sum_blocks {F : Fin (m+1) → (Fin L → Fin w) → ℝ} (hF : ∀ s σ, 0 ≤ F s σ) (hb : ∀ s, 0 ≤ S.b s) :
    ∑ _β : Bk, ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ ≤ ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h0 : 0 ≤ ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ :=
    sum_nonneg fun σ _ => mul_nonneg ((offs (Fin L) w hw).pos σ) (sum_nonneg fun s _ => mul_nonneg (hb s) (hF s σ))
  have h1 : (Fintype.card Bk : ℝ) * ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ =
      Fintype.card Bk * (Fintype.card Bk : ℝ)⁻¹ * ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ := by
    rw [mul_assoc]
    congr 1
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [h1]
  exact mul_le_of_le_one_left h0 (mul_inv_le_one)

/-- A mean of bounded numbers. -/
theorem mean_bd {F : (Fin L → Fin w) → ℝ} {B : ℝ} (h : ∀ σ, F σ ≤ B) : ∑ σ, (offs (Fin L) w hw).mass σ * F σ ≤ B := by
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) ((offs (Fin L) w hw).pos σ)).trans (le_of_eq ?_)
  rw [← sum_mul, (offs (Fin L) w hw).total, one_mul]

/-! ### Leaves -/

theorem leaf_lab (hS : S.Ok m L w J H Bk T Ψ) {y : ℕ} (hy : y ≤ m) :
    ∑ l, ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * ind ((ob 1 y : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) ≤ S.g y + S.g (m-y) := by
  refine le_trans (sum_le_sum (g:=fun l => S.g (ats m (S.lo l) y) / Wd S (S.lo l)) fun l _ => ?_) (sum_side (F:=fun o => S.g (ats m o y)) fun o => hS.g0 _)
  refine (sum_few (A:={ats m (S.lo l) y}) (B:=S.g (ats m (S.lo l) y) / Wd S (S.lo l)) (fun t ht _ => ?_) (fun t ht => ?_) (div_nonneg (hS.g0 _) (Wd_nonneg _))).trans
    (by rw [card_singleton, Nat.cast_one, one_mul])
  all_goals
    have ht' : t.val ≤ m := Nat.lt_succ_iff.1 t.isLt
    have h1 : t.val = ats m (S.lo l) y := by
      rcases mem_insert.1 ht with h | h
      · rw [((ob_eq hy (ats_le ht')).1 h).2, ats_ats ht']
      · exact absurd ((ob_eq hy ((Nat.sub_le _ _).trans ht')).1 (mem_singleton.1 h)).1 (by decide)
  · exact mem_singleton.2 h1
  · rw [h1]

theorem leaf_len (hS : S.Ok m L w J H Bk T Ψ) {d : ℕ} (hd : d ≤ m) :
    ∑ l, ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * ind ((ob 2 d : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) ≤ 2 * T d := by
  rw [two_mul]
  refine le_trans (sum_le_sum (g:=fun l => T d / Wd S (S.lo l)) fun l _ => ?_) (sum_side (F:=fun _ => T d) fun o => hS.T0 _)
  have key (t : Fin (m+1)) (ht : (ob 2 d : Nm m) ∈ Obs (L:=L) (w:=w) (Bk:=Bk) S (.inl (l, t))) (h0 : S.g t ≠ 0) : t.val = d + S.e l := by
    have ht' : t.val ≤ m := Nat.lt_succ_iff.1 t.isLt
    rcases mem_insert.1 ht with h | h
    · exact absurd ((ob_eq hd (ats_le ht')).1 h).1 (by decide)
    · have h1 := ((ob_eq hd ((Nat.sub_le _ _).trans ht')).1 (mem_singleton.1 h)).2
      have h2 := hS.gH _ h0
      have h3 := hS.e0 l
      omega
  refine (sum_few (A:={d + S.e l}) (B:=T d / Wd S (S.lo l)) (fun t ht h0 => mem_singleton.2 (key t ht fun h => h0 (by rw [h, zero_div]))) (fun t ht => ?_)
    (div_nonneg (hS.T0 _) (Wd_nonneg _))).trans (by rw [card_singleton, Nat.cast_one, one_mul])
  refine div_le_div_of_nonneg_right ?_ (Wd_nonneg _)
  by_cases h0 : S.g t = 0
  · rw [h0]; exact hS.T0 _
  · rw [key t ht h0]; exact hS.gT _ _ (hS.e0 l)

/-! ### Blocks -/

theorem par_count {r : ℕ} (hr : r < 2) (hL : L % 2 = 0) : ((range L).filter fun i => i % 2 = r).card = L/2 := by
  obtain ⟨z, rfl⟩ : ∃ z, L = 2*z := ⟨L/2, by omega⟩
  rw [show 2*z/2 = z by omega]
  refine Eq.trans ?_ (card_range z)
  refine (card_nbij' (fun i => 2*i + r) (fun i => i/2) ?_ ?_ ?_ ?_).symm
  · intro i hi; have := mem_range.1 (mem_coe.1 hi); exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (show 2*i + r < 2*z by omega), show (2*i + r) % 2 = r by omega⟩)
  · intro i hi; have h1 := mem_filter.1 (mem_coe.1 hi); have h2 := mem_range.1 h1.1; exact mem_coe.2 (mem_range.2 (by dsimp only; omega))
  · intro i _; dsimp only; omega
  · intro i hi; have h1 := mem_filter.1 (mem_coe.1 hi); dsimp only; omega

/-- Load of a label by one slot. -/
theorem slot_lab (hS : S.Ok m L w J H Bk T Ψ) (σ : Fin L → Fin w) {y : ℕ} (hy : y ≤ m) (i : ℕ) :
    ∑ s : Fin (m+1), S.b s * ind (slab m s σ i = y) ≤ if i % 2 = (if 2*y < m then 0 else 1) then 2 * (Ψ (min y (m-y)) / L) else 0 := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have hP := div_nonneg (hS.P0 (min y (m-y))) hL.le
  have ho := off_lt hS.hw σ i
  have side (s : Fin (m+1)) (h : slab m s σ i = y) (h0 : S.b s ≠ 0) : i % 2 = if 2*y < m then 0 else 1 := by
    have h1 := hS.br s h0
    unfold slab at h
    split at h <;> split <;> omega
  by_cases hi : i % 2 = if 2*y < m then 0 else 1
  · rw [if_pos hi]
    refine (sum_few (A:=if 2*y < m then {2*(y - off σ i), 2*(y - off σ i) + 1} else {2*(m - y - off σ i), 2*(m - y - off σ i) - 1})
      (B:=Ψ (min y (m-y)) / L) (fun s h h0 => ?_) (fun s h => ?_) hP).trans (mul_le_mul_of_nonneg_right ?_ hP)
    · have h1 := hS.br s h0
      have h2 := side s h h0
      unfold slab at h
      split at h <;> split at h2 <;> first | omega | skip
      · next h3 => rw [if_pos h3, mem_insert, mem_singleton]; omega
      · next h3 => rw [if_neg h3, mem_insert, mem_singleton]; omega
    · by_cases h0 : S.b s = 0
      · rw [h0]; exact hP
      · refine (hS.bP s).trans (div_le_div_of_nonneg_right (hS.Pm _ _ ?_) hL.le)
        have h1 := hS.br s h0
        unfold slab at h
        split at h <;> omega
    · split <;> exact_mod_cast card_le_two
  · rw [if_neg hi]
    refine (sum_eq_zero fun s _ => ?_).le
    by_cases h0 : S.b s = 0
    · rw [h0, zero_mul]
    · rw [ind_neg fun h => hi (side s h h0), mul_zero]

/-- Load of a length by one edge of a block. -/
theorem slot_len (hS : S.Ok m L w J H Bk T Ψ) (σ : Fin L → Fin w) {d : ℕ} (i : ℕ) :
    ∑ s : Fin (m+1), S.b s * ind (slen m s σ i = d) ≤ if J ≤ d then Ψ ((m-d)/2) / L else 0 := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have ho := off_lt hS.hw σ i
  have ho' := off_lt hS.hw σ (i+1)
  split
  · refine (sum_few (A:={m - d - off σ i - off σ (i+1)}) (B:=Ψ ((m-d)/2) / L) (fun s h h0 => ?_) (fun s h => ?_) (div_nonneg (hS.P0 _) hL.le)).trans
      (by rw [card_singleton, Nat.cast_one, one_mul])
    · have h1 := hS.br s h0
      unfold slen at h
      exact mem_singleton.2 (by omega)
    · by_cases h0 : S.b s = 0
      · rw [h0]; exact div_nonneg (hS.P0 _) hL.le
      · refine (hS.bP s).trans (div_le_div_of_nonneg_right (hS.Pm _ _ ?_) hL.le)
        have h1 := hS.br s h0
        unfold slen at h
        omega
  · next hd =>
    refine (sum_eq_zero fun s _ => ?_).le
    by_cases h0 : S.b s = 0
    · rw [h0, zero_mul]
    · rw [ind_neg fun h => ?_, mul_zero]
      have h1 := hS.br s h0
      unfold slen at h
      omega

theorem block_lab (hS : S.Ok m L w J H Bk T Ψ) (σ : Fin L → Fin w) {y : ℕ} (hy : y ≤ m) :
    ∑ s : Fin (m+1), S.b s * ∑ i ∈ range L, ind (slab m s σ i = y) ≤ Ψ (min y (m-y)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => slot_lab hS σ hy i).trans (le_of_eq ?_)
  have h1 : (if 2*y < m then 0 else 1) < 2 := by split <;> omega
  rw [← sum_filter, sum_const, par_count h1 hS.L2, nsmul_eq_mul]
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have h2 : ((L/2 : ℕ) : ℝ) * 2 = L := by exact_mod_cast (show L/2*2 = L by have := hS.L2; omega)
  rw [← mul_assoc, h2, mul_div_cancel₀ _ hL.ne']

theorem block_len (hS : S.Ok m L w J H Bk T Ψ) (σ : Fin L → Fin w) (d : ℕ) :
    ∑ s : Fin (m+1), S.b s * ∑ i ∈ range (L-1), ind (slen m s σ i = d) ≤ if J ≤ d then Ψ ((m-d)/2) else 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  refine (sum_le_sum fun i _ => slot_len hS σ i).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  split
  · have h1 : ((L-1 : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (Nat.sub_le _ _)
    refine (mul_le_mul_of_nonneg_right h1 (div_nonneg (hS.P0 _) hL.le)).trans (le_of_eq ?_)
    rw [mul_div_cancel₀ _ hL.ne']
  · rw [mul_zero]

omit [Fintype Lf] [Fintype Bk] in
/-- Objects of a block, slot by slot. -/
theorem blk_ind (hw : 0 < w) (β : Bk) {s : Fin (m+1)} (hs : s.val + 2*w + 2 + J ≤ m) (σ : Fin L → Fin w) (v : Nm m) :
    ind (v ∈ Obs S (.inr (β, s, σ))) ≤ if v.1 = 1 then ∑ i ∈ range L, ind (slab m s σ i = v.2.val) else if v.1 = 2 then ∑ i ∈ range (L-1), ind (slen m s σ i = v.2.val) else 0 := by
  have hv : v = ob v.1 v.2.val := (ob_eta v).symm
  have hv2 : v.2.val ≤ m := Nat.lt_succ_iff.1 v.2.isLt
  by_cases h : v ∈ Obs S (.inr (β, s, σ))
  · rcases mem_union.1 h with h1 | h1
    · obtain ⟨i, hi, h2⟩ := mem_image.1 h1
      rw [hv, ob_eq (slab_le hw hs σ i) hv2] at h2
      rw [if_pos h2.1.symm]
      exact (ind_mono fun _ => ⟨i, hi, h2.2⟩).trans (ind_ex _ _)
    · obtain ⟨i, hi, h2⟩ := mem_image.1 h1
      rw [hv, ob_eq (slen_le s σ i) hv2] at h2
      rw [if_neg (by rw [← h2.1]; decide), if_pos h2.1.symm]
      exact (ind_mono fun _ => ⟨i, hi, h2.2⟩).trans (ind_ex _ _)
  · rw [ind_neg h]
    split
    · exact sum_nonneg fun _ _ => ind_nonneg _
    split
    · exact sum_nonneg fun _ _ => ind_nonneg _
    · exact le_rfl

/-- **Load of an object**, before anything is deleted. -/
theorem load_le (hS : S.Ok m L w J H Bk T Ψ) (v : Nm m) :
    ∑ e : Edg m L w Lf Bk, wtE S hw e * ind (v ∈ Obs S e) ≤ if v.1 = 1 then S.g v.2 + S.g (m - v.2) + Ψ (min v.2.val (m - v.2)) else
      if v.1 = 2 then 2 * T v.2 + (if J ≤ v.2.val then Ψ ((m - v.2)/2) else 0) else 0 := by
  have hv : v = ob v.1 v.2.val := (ob_eta v).symm
  have hv2 : v.2.val ≤ m := Nat.lt_succ_iff.1 v.2.isLt
  let F (s : Fin (m+1)) (σ : Fin L → Fin w) : ℝ :=
    if v.1 = 1 then ∑ i ∈ range L, ind (slab m s σ i = v.2.val) else if v.1 = 2 then ∑ i ∈ range (L-1), ind (slen m s σ i = v.2.val) else 0
  have hF (s σ) : 0 ≤ F s σ := by
    dsimp only [F]
    split
    · exact sum_nonneg fun _ _ => ind_nonneg _
    split
    · exact sum_nonneg fun _ _ => ind_nonneg _
    · exact le_rfl
  have h1 : ∑ β : Bk, ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, wtE S hw (.inr (β, s, σ)) * ind (v ∈ Obs S (.inr (β, s, σ))) ≤ ∑ σ, (offs (Fin L) w hw).mass σ * ∑ s : Fin (m+1), S.b s * F s σ := by
    refine le_trans ?_ (sum_blocks (Bk:=Bk) (hw:=hw) (F:=F) hF hS.b0)
    refine sum_le_sum fun β _ => sum_le_sum fun s _ => sum_le_sum fun σ _ => ?_
    show S.b s / _ * _ * _ ≤ _
    by_cases h0 : S.b s = 0
    · rw [h0]; simp
    · exact mul_le_mul_of_nonneg_left (blk_ind hS.hw β (hS.br s h0) σ v) (mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ))
  rw [sum_edge]
  by_cases c1 : v.1 = 1
  · rw [if_pos c1]
    refine add_le_add ?_ (h1.trans (mean_bd fun σ => ?_))
    · rw [hv, c1]
      have h2 := leaf_lab hS hv2
      rw [ob_val hv2]
      exact h2
    · simp only [F, if_pos c1]; exact block_lab hS σ hv2
  rw [if_neg c1]
  by_cases c2 : v.1 = 2
  · rw [if_pos c2]
    refine add_le_add ?_ (h1.trans (mean_bd fun σ => ?_))
    · rw [hv, c2]
      have h2 := leaf_len hS hv2
      rw [ob_val hv2]
      exact h2
    · simp only [F, if_neg c1, if_pos c2]; exact block_len hS σ _
  · rw [if_neg c2]
    refine (add_le_add (sum_eq_zero fun l _ => sum_eq_zero fun t _ => ?_).le (h1.trans (mean_bd (B:=0) fun σ => ?_))).trans (add_zero _).le
    · rw [ind_neg fun h => ?_, mul_zero]
      rcases mem_insert.1 h with h | h
      · exact c1 (congrArg Prod.fst h)
      · exact c2 (congrArg Prod.fst (mem_singleton.1 h))
    · simp only [F, if_neg c1, if_neg c2, mul_zero, sum_const_zero, le_refl]

end LargeTrees.Place.Med

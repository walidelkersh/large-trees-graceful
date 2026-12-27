import LargeTrees.Place.Medium.PairWeights

/-!
# Weight lost by deleting bad pieces

A piece is bad when it meets an object of `X₀` (used before the bulk) or when two of its numbers agree. `leaf_loss`, `blk_loss`: every test loses little,
if every linear relation between the test and `X₀` has small weight, up to exceptional constants of bounded total weight (`Clr`): a site and its own edge
satisfy one relation trivially.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open RandomTree.Colour (prob)
open scoped Classical

variable {m L w : ℕ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {S : Blk Lf} {J H : ℕ} {T Ψ : ℕ → ℝ} {hw : 0 < w} {X₀ : Finset (Nm m)} {ω : Nm m → ℝ} {R B M E δ : ℝ} {exc : ℤ → ℝ}

/-- Every linear relation between the test `ω` and `X₀` has small weight, up to exceptional constants `t`. -/
structure Clr (X₀ : Finset (Nm m)) (ω : Nm m → ℝ) (R E : ℝ) (exc : ℤ → ℝ) : Prop where
  self : ∑ v, ω v * ind (v ∈ X₀) ≤ R
  rel : ∀ (i i' : Fin 3) (α β t : ℤ), (α = 1 ∨ α = 2) → (β = 1 ∨ β = -1 ∨ β = 2 ∨ β = -2) →
    ∑ v, ω v * ind (v.1 = i ∧ ∃ o ∈ X₀, o.1 = i' ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t) ≤ R + exc t
  exc0 : ∀ t, 0 ≤ exc t
  tot : ∀ F : Finset ℤ, ∑ t ∈ F, exc t ≤ E

theorem sum_inj {A : Finset (Fin (m+1))} {F : Nm m → ℝ} (hF : ∀ v, 0 ≤ F v) {i : Fin 3} {v : Fin (m+1) → ℕ} (hv : ∀ a ∈ A, v a ≤ m) (inj : ∀ a ∈ A, ∀ b ∈ A, v a = v b → a = b) :
    ∑ a ∈ A, F (ob i (v a)) ≤ ∑ v, F v := by
  rw [← sum_image (g:=fun a => (ob i (v a) : Nm m)) (f:=F) fun a ha b hb h => inj a ha b hb ((ob_eq (hv a ha) (hv b hb)).1 h).2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hF _

theorem self_sum (hC : Clr X₀ ω R E exc) (hω : ∀ v, 0 ≤ ω v) {A : Finset (Fin (m+1))} (i : Fin 3) {v : Fin (m+1) → ℕ} (hv : ∀ a ∈ A, v a ≤ m)
    (inj : ∀ a ∈ A, ∀ b ∈ A, v a = v b → a = b) : ∑ a ∈ A, ω (ob i (v a)) * ind ((ob i (v a) : Nm m) ∈ X₀) ≤ R :=
  (sum_inj (F:=fun v => ω v * ind (v ∈ X₀)) (fun v => mul_nonneg (hω v) (ind_nonneg _)) (i:=i) hv inj).trans hC.self

theorem rel_sum (hC : Clr X₀ ω R E exc) (hω : ∀ v, 0 ≤ ω v) {A : Finset (Fin (m+1))} (i i' : Fin 3) {v o : Fin (m+1) → ℕ} (hv : ∀ a ∈ A, v a ≤ m) (ho : ∀ a ∈ A, o a ≤ m)
    (inj : ∀ a ∈ A, ∀ b ∈ A, v a = v b → a = b) {α β t : ℤ} (hα : α = 1 ∨ α = 2) (hβ : β = 1 ∨ β = -1 ∨ β = 2 ∨ β = -2) (h : ∀ a ∈ A, α * (o a : ℤ) + β * (v a : ℤ) = t) :
    ∑ a ∈ A, ω (ob i (v a)) * ind ((ob i' (o a) : Nm m) ∈ X₀) ≤ R + exc t := by
  refine le_trans ?_ (hC.rel i i' α β t hα hβ)
  refine le_trans (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ind_mono fun h1 => ?_) (hω _))
    (sum_inj (F:=fun v => ω v * ind (v.1 = i ∧ ∃ o ∈ X₀, o.1 = i' ∧ α * (o.2.val : ℤ) + β * (v.2.val : ℤ) = t)) (fun v => mul_nonneg (hω v) (ind_nonneg _)) (i:=i) hv inj)
  exact ⟨rfl, _, h1, rfl, by rw [ob_val (hv a ha), ob_val (ho a ha)]; exact h a ha⟩

/-- Object in a slot. -/
def slO (m s : ℕ) (σ : Fin L → Fin w) (a : Bool × ℕ) : Nm m := ob (if a.1 then 2 else 1) (sv m s σ a)

theorem sv_le (hw : 0 < w) {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) (σ : Fin L → Fin w) (a : Bool × ℕ) : sv m s σ a ≤ m := by
  unfold sv; split
  · exact slen_le _ _ _
  · exact slab_le hw hs _ _

omit [Fintype Lf] [Fintype Bk] in
theorem mem_blk {β : Bk} {s : Fin (m+1)} {σ : Fin L → Fin w} {v : Nm m} : v ∈ Obs S (.inr (β, s, σ)) ↔ ∃ a ∈ slt L, slO m s σ a = v := by
  constructor
  · intro h
    rcases mem_union.1 h with h1 | h1 <;> obtain ⟨i, hi, h2⟩ := mem_image.1 h1
    · exact ⟨(false, i), mem_union_left _ (mem_image_of_mem _ hi), h2⟩
    · exact ⟨(true, i), mem_union_right _ (mem_image_of_mem _ hi), h2⟩
  · rintro ⟨a, ha, h2⟩
    rcases mem_union.1 ha with h1 | h1 <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    · exact mem_union_left _ (mem_image.2 ⟨i, hi, h2⟩)
    · exact mem_union_right _ (mem_image.2 ⟨i, hi, h2⟩)

/-- Different numbers in a piece. -/
def Nd (S : Blk Lf) : Edg m L w Lf Bk → Prop
  | .inl (l, t) => ats m (S.lo l) t ≠ t.val - S.e l ∧ S.g t ≠ 0
  | .inr (_, s, σ) => (∀ a ∈ slt L, ∀ b ∈ slt L, a ≠ b → sv m s σ a ≠ sv m s σ b) ∧ S.b s ≠ 0

/-- Good pieces. -/
def Gd (S : Blk Lf) (X₀ : Finset (Nm m)) (e : Edg m L w Lf Bk) : Prop := (∀ v ∈ Obs S e, v ∉ X₀) ∧ Nd S e

/-- Weight of a test on the slots of a piece. -/
def Om (S : Blk Lf) (ω : Nm m → ℝ) : Edg m L w Lf Bk → ℝ
  | .inl (l, t) => ω (ob 1 (ats m (S.lo l) t)) + ω (ob 2 (t.val - S.e l))
  | .inr (_, s, σ) => ∑ a ∈ slt L, ω (slO m s σ a)

/-! ### Leaves -/

/-- Exceptional constants, averaged over the leaves. -/
theorem site_sum (hE : ∀ t, 0 ≤ exc t) (hT : ∀ F : Finset ℤ, ∑ t ∈ F, exc t ≤ E) (hδ : 0 ≤ δ) (hp : ∀ o x, ((univ.filter fun l => S.lo l = o ∧ S.e l = x).card : ℝ) ≤ δ * Wd S o)
    {φ : Bool → ℕ → ℤ} (hφ : ∀ o, Injective (φ o)) : ∑ l, exc (φ (S.lo l) (S.e l)) / Wd S (S.lo l) ≤ 2*(δ*E) := by
  have h1 (o : Bool) : ∑ l ∈ univ.filter (fun l => S.lo l = o), exc (φ (S.lo l) (S.e l)) / Wd S (S.lo l) ≤ δ*E := by
    have hE0 : 0 ≤ E := (sum_nonneg fun t _ => hE t).trans (hT ∅)
    rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], ← sum_div]
    rcases (Wd_nonneg (S:=S) o).eq_or_lt with h | h
    · rw [← h, div_zero]; exact mul_nonneg hδ hE0
    rw [div_le_iff₀ h, ← sum_fiberwise_of_maps_to (g:=S.e) (t:=univ.image S.e) (fun l _ => mem_image_of_mem _ (mem_univ _))]
    refine le_trans (sum_le_sum (g:=fun x => δ * Wd S o * exc (φ o x)) fun x _ => ?_) ?_
    · rw [sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2], sum_const, nsmul_eq_mul, filter_filter]
      exact mul_le_mul_of_nonneg_right (hp o x) (hE _)
    · rw [← mul_sum, ← sum_image (f:=exc) fun a _ b _ h => hφ o h]
      exact (mul_le_mul_of_nonneg_left (hT _) (mul_nonneg hδ (Wd_nonneg _))).trans (le_of_eq (by ring))
  rw [← sum_fiberwise_of_maps_to (g:=S.lo) (t:=univ) (fun _ _ => mem_univ _), Fintype.sum_bool]
  linarith only [h1 true, h1 false]

theorem leaf_loss (hS : S.Ok m L w J H Bk T Ψ) (hg : ∀ t, S.g t ≤ 1) (he : ∀ l, 1 ≤ S.e l) (hω : ∀ v, 0 ≤ ω v) (hB : ∀ v, ω v ≤ B) (hB0 : 0 ≤ B) (hR : 0 ≤ R) (hC : Clr X₀ ω R E exc)
    (hδ : 0 ≤ δ) (hp : ∀ o x, ((univ.filter fun l => S.lo l = o ∧ S.e l = x).card : ℝ) ≤ δ * Wd S o) :
    ∑ l, ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * (ind (¬ Gd (L:=L) (w:=w) (Bk:=Bk) S X₀ (.inl (l, t))) * Om (L:=L) (w:=w) (Bk:=Bk) S ω (.inl (l, t))) ≤ 8*R + 4*δ*E + 4*B := by
  let φ (o : Bool) (x : ℕ) : ℤ := if o then -x else m - x
  let φ' (o : Bool) (x : ℕ) : ℤ := if o then x else m - x
  have hφ : ∀ o, Injective (φ o) := fun o a b h => by cases o <;> simp only [φ, Bool.false_eq_true, if_false, if_true] at h <;> omega
  have hφ' : ∀ o, Injective (φ' o) := fun o a b h => by cases o <;> simp only [φ', Bool.false_eq_true, if_false, if_true] at h <;> omega
  have key (l : Lf) : ∑ t : Fin (m+1), S.g t / Wd S (S.lo l) * (ind (¬ Gd (L:=L) (w:=w) (Bk:=Bk) S X₀ (.inl (l, t))) * Om (L:=L) (w:=w) (Bk:=Bk) S ω (.inl (l, t))) ≤
      (4*R + 2*B) / Wd S (S.lo l) + exc (φ (S.lo l) (S.e l)) / Wd S (S.lo l) + exc (φ' (S.lo l) (S.e l)) / Wd S (S.lo l) := by
    let A : Finset (Fin (m+1)) := univ.filter fun t => S.e l < t.val
    let x (t : Fin (m+1)) : ℕ := ats m (S.lo l) t
    let d (t : Fin (m+1)) : ℕ := t.val - S.e l
    have ht (t : Fin (m+1)) : t.val ≤ m := Nat.lt_succ_iff.1 t.isLt
    have hx (t) : x t ≤ m := ats_le (ht t)
    have hd (t) : d t ≤ m := (Nat.sub_le _ _).trans (ht t)
    have hA {t} (h : t ∈ A) : S.e l < t.val := (mem_filter.1 h).2
    have ix : ∀ a ∈ A, ∀ b ∈ A, x a = x b → a = b := fun a _ b _ h => Fin.ext (by have h1 := congrArg (ats m (S.lo l)) h; rwa [ats_ats (ht a), ats_ats (ht b)] at h1)
    have id : ∀ a ∈ A, ∀ b ∈ A, d a = d b → a = b := fun a ha b hb h => Fin.ext (by have h1 := hA ha; have h2 := hA hb; dsimp only [d] at h; omega)
    have s1 := self_sum hC hω (A:=A) 1 (v:=x) (fun a _ => hx a) ix
    have s4 := self_sum hC hω (A:=A) 2 (v:=d) (fun a _ => hd a) id
    have s2 : ∑ a ∈ A, ω (ob 1 (x a)) * ind ((ob 2 (d a) : Nm m) ∈ X₀) ≤ R + exc (φ (S.lo l) (S.e l)) := by
      cases ho : S.lo l
      · refine rel_sum hC hω 1 2 (fun a _ => hx a) (fun a _ => hd a) ix (α:=1) (β:=1) (t:=m - S.e l) (.inl rfl) (.inl rfl) fun a ha => ?_
        have h1 := hA ha; have h2 := ht a
        simp only [x, d, ats, ho, Bool.false_eq_true, if_false]; omega
      · refine rel_sum hC hω 1 2 (fun a _ => hx a) (fun a _ => hd a) ix (α:=1) (β:=-1) (t:=-S.e l) (.inl rfl) (.inr (.inl rfl)) fun a ha => ?_
        have h1 := hA ha; have h2 := ht a
        simp only [x, d, ats, ho, if_true]; omega
    have s3 : ∑ a ∈ A, ω (ob 2 (d a)) * ind ((ob 1 (x a) : Nm m) ∈ X₀) ≤ R + exc (φ' (S.lo l) (S.e l)) := by
      cases ho : S.lo l
      · refine rel_sum hC hω 2 1 (fun a _ => hd a) (fun a _ => hx a) id (α:=1) (β:=1) (t:=m - S.e l) (.inl rfl) (.inl rfl) fun a ha => ?_
        have h1 := hA ha; have h2 := ht a
        simp only [x, d, ats, ho, Bool.false_eq_true, if_false]; omega
      · refine rel_sum hC hω 2 1 (fun a _ => hd a) (fun a _ => hx a) id (α:=1) (β:=-1) (t:=S.e l) (.inl rfl) (.inr (.inl rfl)) fun a ha => ?_
        have h1 := hA ha; have h2 := ht a
        simp only [x, d, ats, ho, if_true]; omega
    have s5 : ∑ a ∈ A, 2*B * ind (x a = d a) ≤ 2*B := by
      have h1 : ∑ a ∈ A, ind (x a = d a) ≤ 1 := by
        have h2 : ∑ a ∈ A, ind (x a = d a) = ((A.filter fun a => x a = d a).card : ℝ) := (sum_congr rfl fun a _ => ind_eq _).trans (sum_boole _ _)
        rw [h2]
        refine Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => Fin.ext ?_)
        obtain ⟨a1, a2⟩ := mem_filter.1 ha
        obtain ⟨b1, b2⟩ := mem_filter.1 hb
        have a3 := hA a1; have b3 := hA b1; have a4 := ht a; have b4 := ht b; have h5 := he l
        cases ho : S.lo l <;> simp only [x, d, ats, ho, Bool.false_eq_true, if_false, if_true] at a2 b2 <;> omega
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by linarith only [hB0]) h1
    rw [← add_div, ← add_div, div_eq_inv_mul]
    have hW : 0 ≤ (Wd S (S.lo l))⁻¹ := inv_nonneg.2 (Wd_nonneg _)
    refine le_trans (b:=∑ a ∈ A, (Wd S (S.lo l))⁻¹ * (ω (ob 1 (x a)) * ind ((ob 1 (x a) : Nm m) ∈ X₀) + ω (ob 1 (x a)) * ind ((ob 2 (d a) : Nm m) ∈ X₀) +
        ω (ob 2 (d a)) * ind ((ob 1 (x a) : Nm m) ∈ X₀) + ω (ob 2 (d a)) * ind ((ob 2 (d a) : Nm m) ∈ X₀) + 2*B * ind (x a = d a))) ?_ ?_
    · rw [sum_filter]
      refine sum_le_sum fun t _ => ?_
      have o1 := hω (ob 1 (x t)); have o2 := hω (ob 2 (d t)); have o3 := hB (ob 1 (x t)); have o4 := hB (ob 2 (d t))
      have i1 := ind_nonneg ((ob 1 (x t) : Nm m) ∈ X₀); have i2 := ind_nonneg ((ob 2 (d t) : Nm m) ∈ X₀); have i3 := ind_nonneg (x t = d t)
      by_cases h0 : S.g t = 0
      · rw [h0, zero_div, zero_mul]
        split
        · exact mul_nonneg hW (by positivity)
        · exact le_rfl
      rw [if_pos ((hS.e0 l).trans_lt (hS.gH _ h0)), div_eq_inv_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hW
      have i4 : ind (¬ Gd (L:=L) (w:=w) (Bk:=Bk) S X₀ (.inl (l, t))) ≤ ind ((ob 1 (x t) : Nm m) ∈ X₀) + ind ((ob 2 (d t) : Nm m) ∈ X₀) + ind (x t = d t) := by
        refine (ind_mono (q:=(((ob 1 (x t) : Nm m) ∈ X₀ ∨ (ob 2 (d t) : Nm m) ∈ X₀) ∨ x t = d t)) fun h => ?_).trans ((ind_or _ _).trans (add_le_add_right (ind_or _ _) _))
        refine Classical.byContradiction fun h1 => h ⟨fun v hv hv' => h1 (.inl ?_), fun h2 => h1 (.inr h2), h0⟩
        rcases mem_insert.1 hv with h3 | h3
        · exact .inl (h3 ▸ hv')
        · exact .inr (mem_singleton.1 h3 ▸ hv')
      have i5 := ind_nonneg (¬ Gd (L:=L) (w:=w) (Bk:=Bk) S X₀ (.inl (l, t)))
      show S.g t * (_ * (ω (ob 1 (x t)) + ω (ob 2 (d t)))) ≤ _
      have hs : 0 ≤ ω (ob 1 (x t)) + ω (ob 2 (d t)) := add_nonneg o1 o2
      refine (mul_le_of_le_one_left (mul_nonneg i5 hs) (hg _)).trans ((mul_le_mul_of_nonneg_right i4 hs).trans ?_)
      have h7 := mul_le_mul_of_nonneg_left (add_le_add o3 o4) i3
      refine le_trans (le_of_eq (by ring)) (add_le_add_left (h7.trans (le_of_eq (by ring : _ = 2*B * ind (x t = d t)))) (ω (ob 1 (x t)) * ind ((ob 1 (x t) : Nm m) ∈ X₀) + ω (ob 1 (x t)) * ind ((ob 2 (d t) : Nm m) ∈ X₀) +
        ω (ob 2 (d t)) * ind ((ob 1 (x t) : Nm m) ∈ X₀) + ω (ob 2 (d t)) * ind ((ob 2 (d t) : Nm m) ∈ X₀)))
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hW
      simp only [sum_add_distrib]
      linarith only [s1, s2, s3, s4, s5]
  refine (sum_le_sum fun l _ => key l).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have h1 := sum_side (S:=S) (F:=fun _ => 4*R + 2*B) fun _ => show 0 ≤ 4*R + 2*B by linarith only [hR, hB0]
  have h2 := site_sum hC.exc0 hC.tot hδ hp hφ
  have h3 := site_sum hC.exc0 hC.tot hδ hp hφ'
  linarith only [h1, h2, h3]

/-! ### Blocks -/

/-- Two slots of a block satisfy a linear relation, with a constant that depends on the parity of the base. -/
theorem slot_rel (m L J : ℕ) (hw : 0 < w) (a b : Bool × ℕ) : ∃ α β : ℤ, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = -1 ∨ β = 2 ∨ β = -2) ∧
    ∀ (σ : Fin L → Fin w) (s : ℕ), s + 2*w + 2 + J ≤ m → α * (sv m s σ b : ℤ) + β * (sv m s σ a : ℤ) = α * (sv m (s%2) σ b : ℤ) + β * (sv m (s%2) σ a : ℤ) := by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  have o1 (σ : Fin L → Fin w) := off_lt hw σ i
  have o2 (σ : Fin L → Fin w) := off_lt hw σ (i+1)
  have o3 (σ : Fin L → Fin w) := off_lt hw σ j
  have o4 (σ : Fin L → Fin w) := off_lt hw σ (j+1)
  cases a <;> cases b <;> simp only [sv, Bool.false_eq_true, if_false, if_true, slab, slen]
  · by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;> simp only [hi, hj, if_true, if_false]
    · exact ⟨1, -1, .inl rfl, .inr (.inl rfl), fun σ s hs => by have := o1 σ; have := o3 σ; omega⟩
    · exact ⟨1, 1, .inl rfl, .inl rfl, fun σ s hs => by have := o1 σ; have := o3 σ; omega⟩
    · exact ⟨1, 1, .inl rfl, .inl rfl, fun σ s hs => by have := o1 σ; have := o3 σ; omega⟩
    · exact ⟨1, -1, .inl rfl, .inr (.inl rfl), fun σ s hs => by have := o1 σ; have := o3 σ; omega⟩
  · by_cases hi : i % 2 = 0 <;> simp only [hi, if_true, if_false]
    · exact ⟨1, 2, .inl rfl, .inr (.inr (.inl rfl)), fun σ s hs => by have := o1 σ; have := o3 σ; have := o4 σ; omega⟩
    · exact ⟨1, -2, .inl rfl, .inr (.inr (.inr rfl)), fun σ s hs => by have := o1 σ; have := o3 σ; have := o4 σ; omega⟩
  · by_cases hj : j % 2 = 0 <;> simp only [hj, if_true, if_false]
    · exact ⟨2, 1, .inr rfl, .inl rfl, fun σ s hs => by have := o1 σ; have := o2 σ; have := o3 σ; omega⟩
    · exact ⟨2, -1, .inr rfl, .inr (.inl rfl), fun σ s hs => by have := o1 σ; have := o2 σ; have := o3 σ; omega⟩
  · exact ⟨1, -1, .inl rfl, .inr (.inl rfl), fun σ s hs => by have := o1 σ; have := o2 σ; have := o3 σ; have := o4 σ; omega⟩

/-- Exceptional constants, averaged over the offsets. -/
theorem exc_mean (hT : ∀ F : Finset ℤ, ∑ t ∈ F, exc t ≤ E) {a b : Bool × ℕ} (ha : a ∈ slt L) (hb : b ∈ slt L) (hab : a ≠ b) {α β : ℤ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {r : ℕ} (hr : r + 2*w + 2 + J ≤ m) : ∑ σ, (offs (Fin L) w hw).mass σ * exc (α * (sv m r σ b : ℤ) + β * (sv m r σ a : ℤ)) ≤ E/w := by
  have key (j : Fin L) (h : ∀ (σ : Fin L → Fin w) (x x' : Fin w), α * (sv m r (update σ j x) b : ℤ) + β * (sv m r (update σ j x) a : ℤ) =
      α * (sv m r (update σ j x') b : ℤ) + β * (sv m r (update σ j x') a : ℤ) → x = x') : ∑ σ, (offs (Fin L) w hw).mass σ * exc (α * (sv m r σ b : ℤ) + β * (sv m r σ a : ℤ)) ≤ E/w := by
    refine le_trans (RandomTree.Colour.resample (fun _ : Fin L => unif w hw) j fun σ => exc (α * (sv m r σ b : ℤ) + β * (sv m r σ a : ℤ))).ge ?_
    refine mean_bd (hw:=hw) fun σ => ?_
    show ∑ x : Fin w, 1/(w:ℝ) * exc (α * (sv m r (update σ j x) b : ℤ) + β * (sv m r (update σ j x) a : ℤ)) ≤ _
    rw [← mul_sum, ← sum_image (f:=exc) (g:=fun x : Fin w => α * (sv m r (update σ j x) b : ℤ) + β * (sv m r (update σ j x) a : ℤ)) fun x _ x' _ h1 => h σ x x' h1, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hT _) (Nat.cast_nonneg _)
  rcases crd_ne hab with ⟨j, hj, hj'⟩ | ⟨j, hj, hj'⟩
  · refine key ⟨j, slt_crd ha hj⟩ fun σ x x' h => ?_
    rw [sv_keep r σ (a:=b) hj' x, sv_keep r σ (a:=b) hj' x'] at h
    exact sv_inj hw hr σ hj (by exact_mod_cast mul_left_cancel₀ hβ (add_left_cancel h))
  · refine key ⟨j, slt_crd hb hj⟩ fun σ x x' h => ?_
    rw [sv_keep r σ (a:=a) hj' x, sv_keep r σ (a:=a) hj' x'] at h
    exact sv_inj hw hr σ hj (by exact_mod_cast mul_left_cancel₀ hα (add_right_cancel h))
/-- For bases of one parity a slot determines the base. -/
theorem slot_inj (hw : 0 < w) (σ : Fin L → Fin w) (a : Bool × ℕ) {s s' : ℕ} (hs : s + 2*w + 2 + J ≤ m) (hs' : s' + 2*w + 2 + J ≤ m) (hp : s % 2 = s' % 2)
    (h : sv m s σ a = sv m s' σ a) : s = s' := by
  obtain ⟨a, i⟩ := a
  have o1 := off_lt hw σ i; have o2 := off_lt hw σ (i+1)
  cases a
  · simp only [sv, Bool.false_eq_true, if_false, slab] at h
    split at h <;> omega
  · simp only [sv, if_true, slen] at h
    omega

/-- Bases of one parity. -/
def Bs (m w J r : ℕ) : Finset (Fin (m+1)) := univ.filter fun s => s.val + 2*w + 2 + J ≤ m ∧ s.val % 2 = r

theorem sum_par (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) {F : Fin (m+1) → ℝ} (hF : ∀ s, 0 ≤ F s) :
    ∑ s : Fin (m+1), S.b s * F s ≤ 1/L * (∑ s ∈ Bs m w J 0, F s + ∑ s ∈ Bs m w J 1, F s) := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  rw [Bs, Bs, sum_filter, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h1 := hF s
  by_cases h0 : S.b s = 0
  · rw [h0, zero_mul]
    exact mul_nonneg (by positivity) (add_nonneg (by split; exact h1; exact le_rfl) (by split; exact h1; exact le_rfl))
  · have h2 := hS.br s h0
    refine mul_le_mul ((hS.bP s).trans (div_le_div_of_nonneg_right (hP _) hL.le)) ?_ h1 (by positivity)
    rcases Nat.mod_two_eq_zero_or_one s.val with h3 | h3
    · rw [if_pos ⟨h2, h3⟩, if_neg fun h => by omega, add_zero]
    · rw [if_neg fun h => by omega, if_pos ⟨h2, h3⟩, zero_add]

theorem slot_self (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hω : ∀ v, 0 ≤ ω v) (hC : Clr X₀ ω R E exc) (σ : Fin L → Fin w) (a : Bool × ℕ) :
    ∑ s : Fin (m+1), S.b s * (ω (slO m s σ a) * ind (slO m s σ a ∈ X₀)) ≤ 1/L * (R + R) := by
  have key (r : ℕ) : ∑ s ∈ Bs m w J r, ω (slO m s σ a) * ind (slO m s σ a ∈ X₀) ≤ R := by
    have hv {s} (hs : s ∈ Bs m w J r) := (mem_filter.1 hs).2
    exact self_sum hC hω _ (fun s hs => sv_le hS.hw (hv hs).1 σ a) fun s hs s' hs' h1 => Fin.ext (slot_inj hS.hw σ a (hv hs).1 (hv hs').1 ((hv hs).2.trans (hv hs').2.symm) h1)
  exact (sum_par hS hP fun s => mul_nonneg (hω _) (ind_nonneg _)).trans (mul_le_mul_of_nonneg_left (add_le_add (key 0) (key 1)) (by positivity))

theorem slot_core (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hω : ∀ v, 0 ≤ ω v) (hC : Clr X₀ ω R E exc) (σ : Fin L → Fin w) (a b : Bool × ℕ)
    {α β : ℤ} (hα : α = 1 ∨ α = 2) (hβ : β = 1 ∨ β = -1 ∨ β = 2 ∨ β = -2)
    (h : ∀ s : ℕ, s + 2*w + 2 + J ≤ m → α * (sv m s σ b : ℤ) + β * (sv m s σ a : ℤ) = α * (sv m (s%2) σ b : ℤ) + β * (sv m (s%2) σ a : ℤ)) :
    ∑ s : Fin (m+1), S.b s * (ω (slO m s σ a) * ind (slO m s σ b ∈ X₀)) ≤
      1/L * ((R + exc (α * (sv m 0 σ b : ℤ) + β * (sv m 0 σ a : ℤ))) + (R + exc (α * (sv m 1 σ b : ℤ) + β * (sv m 1 σ a : ℤ)))) := by
  have key (r : ℕ) : ∑ s ∈ Bs m w J r, ω (slO m s σ a) * ind (slO m s σ b ∈ X₀) ≤ R + exc (α * (sv m r σ b : ℤ) + β * (sv m r σ a : ℤ)) := by
    have hv {s} (hs : s ∈ Bs m w J r) := (mem_filter.1 hs).2
    exact rel_sum hC hω _ _ (fun s hs => sv_le hS.hw (hv hs).1 σ a) (fun s hs => sv_le hS.hw (hv hs).1 σ b)
      (fun s hs s' hs' h1 => Fin.ext (slot_inj hS.hw σ a (hv hs).1 (hv hs').1 ((hv hs).2.trans (hv hs').2.symm) h1)) hα hβ fun s hs => by
        have h2 := h s (hv hs).1
        rw [(hv hs).2] at h2
        exact h2
  exact (sum_par hS hP fun s => mul_nonneg (hω _) (ind_nonneg _)).trans (mul_le_mul_of_nonneg_left (add_le_add (key 0) (key 1)) (by positivity))
theorem slot_all (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hω : ∀ v, 0 ≤ ω v) (hM : ∑ v, ω v ≤ M) (σ : Fin L → Fin w) (a : Bool × ℕ) :
    ∑ s : Fin (m+1), S.b s * ω (slO m s σ a) ≤ 2*M/L := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have key (r : ℕ) : ∑ s ∈ Bs m w J r, ω (slO m s σ a) ≤ M := by
    have hv {s} (hs : s ∈ Bs m w J r) := (mem_filter.1 hs).2
    exact (sum_inj hω (fun s hs => sv_le hS.hw (hv hs).1 σ a) (fun s hs s' hs' h1 => Fin.ext (slot_inj hS.hw σ a (hv hs).1 (hv hs').1 ((hv hs).2.trans (hv hs').2.symm) h1))).trans hM
  refine (sum_par hS hP fun s => hω _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (key 0) (key 1)) (by positivity)).trans (le_of_eq (by ring))

/-- Agreement of two slots of one kind does not depend on the base. -/
theorem coll_same (hw : 0 < w) (σ : Fin L → Fin w) {a b : Bool × ℕ} (hab : a.1 = b.1) {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) (h : sv m s σ a = sv m s σ b) : sv m 0 σ a = sv m 0 σ b := by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  dsimp only at hab
  subst hab
  have o1 := off_lt hw σ i; have o2 := off_lt hw σ (i+1); have o3 := off_lt hw σ j; have o4 := off_lt hw σ (j+1)
  cases a
  · simp only [sv, Bool.false_eq_true, if_false, slab] at h ⊢
    split at h <;> split at h <;> (simp only [*, if_true, if_false]; omega)
  · simp only [sv, if_true, slen] at h ⊢
    omega

/-- A label and a length of a block agree for at most two bases. -/
theorem coll_diff (hw : 0 < w) (σ : Fin L → Fin w) (i j : ℕ) : ∃ A : Finset ℕ, A.card ≤ 2 ∧ ∀ s, s + 2*w + 2 + J ≤ m → sv m s σ (false, i) = sv m s σ (true, j) → s ∈ A := by
  have o1 := off_lt hw σ i; have o2 := off_lt hw σ j; have o3 := off_lt hw σ (j+1)
  simp only [sv, Bool.false_eq_true, if_false, if_true, slab, slen]
  by_cases hi : i % 2 = 0 <;> simp only [hi, if_true, if_false]
  · refine ⟨{2*(m - off σ j - off σ (j+1) - off σ i)/3, (2*(m - off σ j - off σ (j+1) - off σ i)+2)/3}, card_le_two, fun s hs h => ?_⟩
    rw [mem_insert, mem_singleton]; omega
  · refine ⟨{2*(off σ i - off σ j - off σ (j+1)), 2*(off σ i - off σ j - off σ (j+1)) + 1}, card_le_two, fun s hs h => ?_⟩
    rw [mem_insert, mem_singleton]; omega

theorem slot_coll (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hω : ∀ v, 0 ≤ ω v) (hB : ∀ v, ω v ≤ B) (hB0 : 0 ≤ B) (hM : ∑ v, ω v ≤ M) (σ : Fin L → Fin w) (c a b : Bool × ℕ) :
    ∑ s : Fin (m+1), S.b s * (ω (slO m s σ c) * ind (sv m s σ a = sv m s σ b)) ≤ ind (sv m 0 σ a = sv m 0 σ b) * (2*M/L) + 2*(B/L) := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have hM0 : 0 ≤ M := (sum_nonneg fun v _ => hω v).trans hM
  have hi := ind_nonneg (sv m 0 σ a = sv m 0 σ b)
  by_cases hab : a.1 = b.1
  · refine le_trans (b:=ind (sv m 0 σ a = sv m 0 σ b) * ∑ s : Fin (m+1), S.b s * ω (slO m s σ c)) ?_
      ((mul_le_mul_of_nonneg_left (slot_all hS hP hω hM σ c) hi).trans (le_add_of_nonneg_right (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    by_cases h0 : S.b s = 0
    · rw [h0]; simp
    · have h1 := mul_le_mul_of_nonneg_left (ind_mono (coll_same hS.hw σ hab (hS.br s h0))) (mul_nonneg (hS.b0 s) (hω (slO m s σ c)))
      refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq (by ring)))
  · have h1 : ∃ A : Finset ℕ, A.card ≤ 2 ∧ ∀ s, s + 2*w + 2 + J ≤ m → sv m s σ a = sv m s σ b → s ∈ A := by
      obtain ⟨a, i⟩ := a
      obtain ⟨b, j⟩ := b
      cases a <;> cases b
      · exact absurd rfl hab
      · exact coll_diff hS.hw σ i j
      · exact (coll_diff hS.hw σ j i).imp fun A hA => ⟨hA.1, fun s hs h => hA.2 s hs h.symm⟩
      · exact absurd rfl hab
    obtain ⟨A, hA, hA'⟩ := h1
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => (mul_assoc _ _ _).symm)) ((sum_few (B:=B/L) (fun s h h0 => hA' s (hS.br s fun h2 => h0 (by rw [h2, zero_mul])) h) (fun s _ => ?_) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)).trans (le_add_of_nonneg_left (by positivity))))
    refine (mul_le_mul ((hS.bP s).trans (div_le_div_of_nonneg_right (hP _) hL.le)) (hB _) (hω _) (by positivity)).trans (le_of_eq (by ring))

/-- Probability that two slots agree. -/
theorem coll_prob {s : ℕ} (hs : s + 2*w + 2 + J ≤ m) {a b : Bool × ℕ} (ha : a ∈ slt L) (hb : b ∈ slt L) (h : a ≠ b) :
    prob (offs (Fin L) w hw) (fun σ => sv m s σ a = sv m s σ b) ≤ 1/w := by
  have key {a b : Bool × ℕ} (ha : a ∈ slt L) (h : ∃ j ∈ crd a, j ∉ crd b) : prob (offs (Fin L) w hw) (fun σ => sv m s σ a = sv m s σ b) ≤ 1/w := by
    obtain ⟨j, hj, hj'⟩ := h
    have h1 := one_offset hw (⟨j, slt_crd ha hj⟩ : Fin L) (Q:=fun σ => sv m s σ a = sv m s σ b) (Q':=fun _ => True) (k:=1) (fun σ => ?_) fun _ _ _ => trivial
    · refine h1.trans ?_
      rw [Nat.cast_one]
      exact mul_le_of_le_one_right (by positivity) (prob_one_le _ _)
    · refine ⟨univ.filter fun i => sv m s (update σ ⟨j, slt_crd ha hj⟩ i) a = sv m s σ b, card_le_one.2 fun i hi i' hi' => ?_, fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      · exact sv_inj hw hs σ (j:=⟨j, slt_crd ha hj⟩) hj ((mem_filter.1 hi).2.trans (mem_filter.1 hi').2.symm)
      · exact hi.trans (sv_keep s σ (j:=⟨j, slt_crd ha hj⟩) hj' i)
  rcases crd_ne h with h1 | h1
  · exact key ha h1
  · refine le_trans (le_of_eq ?_) (key hb h1)
    congr 1
    funext σ
    exact propext eq_comm

/-- Averages of sums. -/
theorem avg_sum {κ : Type} (p : RandomTree.Colour.Law (Fin L → Fin w)) (s : Finset κ) {f : κ → (Fin L → Fin w) → ℝ} {B N : ℝ} (hB : 0 ≤ B) (hN : (s.card : ℝ) ≤ N)
    (h : ∀ i ∈ s, ∑ σ, p.mass σ * f i σ ≤ B) : ∑ σ, p.mass σ * ∑ i ∈ s, f i σ ≤ N * B := by
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ B h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hN hB
theorem avg_add (p : RandomTree.Colour.Law (Fin L → Fin w)) {f g : (Fin L → Fin w) → ℝ} {a b : ℝ} (hf : ∑ σ, p.mass σ * f σ ≤ a) (hg : ∑ σ, p.mass σ * g σ ≤ b) :
    ∑ σ, p.mass σ * (f σ + g σ) ≤ a + b := by
  simp only [mul_add, sum_add_distrib]; exact add_le_add hf hg
theorem avg_const (p : RandomTree.Colour.Law (Fin L → Fin w)) (a : ℝ) : ∑ σ, p.mass σ * a ≤ a := by rw [← sum_mul, p.total, one_mul]
theorem avg_mul (p : RandomTree.Colour.Law (Fin L → Fin w)) {f : (Fin L → Fin w) → ℝ} {a c : ℝ} (hc : 0 ≤ c) (hf : ∑ σ, p.mass σ * f σ ≤ a) : ∑ σ, p.mass σ * (c * f σ) ≤ c * a := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hf hc)
  rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring

theorem blk_loss (hS : S.Ok m L w J H Bk T Ψ) (hP : ∀ k, Ψ k ≤ 1) (hω : ∀ v, 0 ≤ ω v) (hB : ∀ v, ω v ≤ B) (hB0 : 0 ≤ B) (hR : 0 ≤ R) (hM : ∑ v, ω v ≤ M) (hC : Clr X₀ ω R E exc)
    (hv : 1 + 2*w + 2 + J ≤ m) :
    ∑ β : Bk, ∑ s : Fin (m+1), ∑ σ : Fin L → Fin w, wtE S hw (.inr (β, s, σ)) * (ind (¬ Gd S X₀ (.inr (β, s, σ) : Edg m L w Lf Bk)) * Om S ω (.inr (β, s, σ) : Edg m L w Lf Bk)) ≤
      8*L*R + 8*L*(E/w) + 16*L^2*(M/w + B) := by
  have hL : (0:ℝ) < L := by exact_mod_cast hS.L0
  have hw0 : (0:ℝ) < w := by exact_mod_cast hw
  have hM0 : 0 ≤ M := (sum_nonneg fun v _ => hω v).trans hM
  have hE0 : 0 ≤ E := (sum_nonneg fun t _ => hC.exc0 t).trans (hC.tot ∅)
  let D : Finset ((Bool × ℕ) × (Bool × ℕ)) := (slt L ×ˢ slt L).filter fun p => p.1 ≠ p.2
  let F (s : Fin (m+1)) (σ : Fin L → Fin w) : ℝ := ∑ c ∈ slt L, (∑ b ∈ slt L, ω (slO m s σ c) * ind (slO m s σ b ∈ X₀) + ∑ p ∈ D, ω (slO m s σ c) * ind (sv m s σ p.1 = sv m s σ p.2))
  have hF (s σ) : 0 ≤ F s σ := sum_nonneg fun c _ => add_nonneg (sum_nonneg fun _ _ => mul_nonneg (hω _) (ind_nonneg _)) (sum_nonneg fun _ _ => mul_nonneg (hω _) (ind_nonneg _))
  refine le_trans (b:=∑ β : Bk, ∑ s : Fin (m+1), ∑ σ, S.b s / Fintype.card Bk * (offs (Fin L) w hw).mass σ * F s σ) ?_ ((sum_blocks (Bk:=Bk) (hw:=hw) (F:=F) hF hS.b0).trans ?_)
  · refine sum_le_sum fun β _ => sum_le_sum fun s _ => sum_le_sum fun σ _ => ?_
    show S.b s / _ * _ * _ ≤ _
    by_cases h0 : S.b s = 0
    · rw [h0]; simp
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (hS.b0 _) (Nat.cast_nonneg _)) ((offs (Fin L) w hw).pos σ))
    have h1 : ind (¬ Gd S X₀ (.inr (β, s, σ) : Edg m L w Lf Bk)) ≤ ∑ b ∈ slt L, ind (slO m s σ b ∈ X₀) + ∑ p ∈ D, ind (sv m s σ p.1 = sv m s σ p.2) := by
      refine (ind_mono (q:=(∃ b ∈ slt L, slO m s σ b ∈ X₀) ∨ ∃ p ∈ D, sv m s σ p.1 = sv m s σ p.2) fun h => ?_).trans ((ind_or _ _).trans (add_le_add (ind_ex _ _) (ind_ex _ _)))
      refine Classical.byContradiction fun h1 => h ⟨fun v hv hv' => h1 (.inl ?_), fun a ha b hb hab h2 => h1 (.inr ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩, h2⟩), h0⟩
      obtain ⟨b, hb, h2⟩ := mem_blk.1 hv
      exact ⟨b, hb, h2 ▸ hv'⟩
    refine (mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => hω _)).trans (le_of_eq ?_)
    show _ * ∑ a ∈ slt L, ω (slO m s σ a) = _
    simp only [F]
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [add_mul, sum_mul, sum_mul]
    exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_comm _ _) (sum_congr rfl fun _ _ => mul_comm _ _)
  · have hs2 : ((slt L).card : ℝ) ≤ 2*L := by exact_mod_cast slt_card
    have hD : (D.card : ℝ) ≤ (2*L)*(2*L) := by
      have h3 := (card_filter_le (slt L ×ˢ slt L) fun p => p.1 ≠ p.2).trans ((card_product _ _).le.trans (Nat.mul_le_mul slt_card slt_card))
      exact_mod_cast h3
    choose α β hα hβ hrel using slot_rel m L J hS.hw
    let X (c b : Bool × ℕ) (r : ℕ) (σ : Fin L → Fin w) : ℝ := if c = b then 0 else exc (α c b * (sv m r σ b : ℤ) + β c b * (sv m r σ c : ℤ))
    have h1 (σ : Fin L → Fin w) : ∑ s : Fin (m+1), S.b s * F s σ ≤ ∑ c ∈ slt L, (∑ b ∈ slt L, 1/L * ((R + X c b 0 σ) + (R + X c b 1 σ)) +
        ∑ p ∈ D, (2*M/L * ind (sv m 0 σ p.1 = sv m 0 σ p.2) + 2*(B/L))) := by
      simp only [F, mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      simp only [mul_add, mul_sum, sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [sum_comm]
        simp only [← sum_add_distrib, ← mul_add]
        refine sum_le_sum fun b _ => ?_
        by_cases hcb : c = b
        · subst hcb
          simp only [X, if_true, add_zero]
          exact slot_self hS hP hω hC σ c
        · simp only [X, if_neg hcb]
          exact slot_core hS hP hω hC σ c b (hα c b) (hβ c b) (hrel c b σ)
      · rw [sum_comm, ← sum_add_distrib]
        exact sum_le_sum fun p _ => (slot_coll hS hP hω hB hB0 hM σ c p.1 p.2).trans (le_of_eq (by ring))
    refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h1 σ) ((offs (Fin L) w hw).pos σ)).trans ?_
    have h2 : ∀ c ∈ slt L, ∀ b ∈ slt L, ∀ r < 2, ∑ σ, (offs (Fin L) w hw).mass σ * X c b r σ ≤ E/w := fun c hc b hb r hr => by
      by_cases hcb : c = b
      · simp only [X, if_pos hcb, mul_zero, sum_const_zero]; positivity
      · simp only [X, if_neg hcb]
        exact exc_mean (J:=J) hC.tot hc hb hcb (by rcases hα c b with h | h <;> omega) (by rcases hβ c b with h | h | h | h <;> omega) (by omega)
    have h3 := avg_sum (offs (Fin L) w hw) (slt L) (B:=2*L * (1/L * ((R + E/w) + (R + E/w))) + (2*L)*(2*L) * (2*M/L * (1/w) + 2*(B/L)))
      (f:=fun c σ => ∑ b ∈ slt L, 1/L * ((R + X c b 0 σ) + (R + X c b 1 σ)) + ∑ p ∈ D, (2*M/L * ind (sv m 0 σ p.1 = sv m 0 σ p.2) + 2*(B/L))) (by positivity) hs2 fun c hc => by
        refine avg_add _ (avg_sum _ _ (by positivity) hs2 fun b hb => avg_mul _ (by positivity) (avg_add _ (avg_add _ (avg_const _ _) (h2 c hc b hb 0 two_pos)) (avg_add _ (avg_const _ _) (h2 c hc b hb 1 one_lt_two))))
          (avg_sum _ _ (by positivity) hD fun p hp => avg_add _ (avg_mul _ (by positivity) ?_) (avg_const _ _))
        obtain ⟨h6, h7⟩ := mem_filter.1 hp
        obtain ⟨h8, h9⟩ := mem_product.1 h6
        rw [prob_ind]
        exact coll_prob (J:=J) (by omega) h8 h9 h7
    refine h3.trans (le_of_eq ?_)
    field_simp; ring
end LargeTrees.Place.Med

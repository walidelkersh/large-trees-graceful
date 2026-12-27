import LargeTrees.Place.FamilyPairWeights
import LargeTrees.Place.Plan

/-!
# Numerical conditions for a family

`graceful_of_fam`: a family of translated placements over a fixed start whose ideal loads satisfy the
numerical conditions `Fam.Numbers` makes the tree graceful. Everything random is done here.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι}
  {i : I} {U : Fin n} {X : Fin (m+1) → Fin w} {r : ℕ} [Fintype I] (hw : 0 < w)

/-- Ideal load of the label `x` by the vertices in `T`. -/
def LV (F : Fam m H n w I ι) (T : Fin (m+1) → Prop) (x : ℕ) : ℝ :=
  ∑ i, ∑ U, F.φ i U * ∑ v ∈ (F.Z i).filter T, win (F.step i) w (F.P i U v) x

/-- Ideal load of the length `d` by the edges in `S`. -/
def LD (F : Fam m H n w I ι) (S : I → Finset (Sym2 (Fin (m+1)))) (d : ℕ) : ℝ :=
  ∑ i, ∑ U, F.φ i U * ∑ a ∈ S i, prob (offs (Fin (m+1)) w hw) fun X => F.len i U X a = d

/-- Numerical conditions. -/
structure Numbers (F : Fam m H n w I ι) (J : ℕ) (R : Finset (Fin (m+1)))
    (nb : Fin (m+1) → Fin (m+1)) (ρ₁ η γ : ℝ) : Prop where
  tot : ∑ i, ∑ U, F.φ i U ≤ 2*m
  lA : ∀ x : Fin (m+1), x.val ≠ 0 → F.LV (fun v => v ∈ F.Λ.image F.par) x ≤ F.C.q
  lO : ∀ x : Fin (m+1), x.val ≠ 0 →
    F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = none) x ≤ F.C.rO x ∧ F.C.θ ≤ F.C.rO x
  lQ : ∀ j, ∀ x : Fin (m+1),
    F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = some j) x ≤ F.C.t j x
  lD : ∀ d : Fin (m+1), d.val ≠ 0 → F.LD hw F.free d ≤ F.C.rD d ∧ F.C.θ ≤ F.C.rD d
  lI : ∀ k, ∑ i ∈ univ.filter (fun i => F.κ i = k), ∑ U, F.φ i U ≤ 1
  start : (F.Y₀.card : ℝ) ≤ ρ₁/4*J
  leaves : (F.Λ.card : ℝ) ≤ F.C.q*m + ρ₁/2*m
  free : ((F.Λᶜ \ F.Y₀).card : ℝ) ≤ ∑ i, ∑ U, F.φ i U*(F.Z i).card + ρ₁/4*m
  anch : F.C.q*m ≤
    ∑ i, ∑ U, F.φ i U*((F.Z i).filter fun u => u ∈ F.Λ.image F.par).card + ρ₁/4*J
  len : ∀ k, J ≤ k → k ≤ m → ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), (1 - F.C.pd d) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), F.LD hw F.new d + ρ₁/8*k
  top : ((((Icc 1 m).filter fun d => m < d + J) \ lengths F.G F.Y₀ F.f₀).card : ℝ) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m < d + J), F.LD hw F.new d + η/2*m
  rep : ∀ d, d ≤ m → m < d + J → d ∉ lengths F.G F.Y₀ F.f₀ → γ*m ≤ ((R.filter fun r =>
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ F.Y₀.image F.f₀ ∧ distLabel x (F.f₀ r) = d).card : ℝ)
  ord : ∀ T : Finset I, Set.InjOn F.κ ↑T → ∀ Q ⊆ R, ∀ v ∈ F.Λᶜ \ (F.Y₀ ∪ T.biUnion F.Z ∪ Q.image nb),
    (previous F.G (F.Y₀ ∪ T.biUnion F.Z ∪ Q.image nb) v).card ≤ 2
  parity : (∃ v ∈ F.Λᶜ, Even (F.G.degree v) ∧ v ∉ F.Y₀ ∧ (∀ i, v ∉ F.Z i) ∧ v ∉ R.image nb) ∨
      ((∀ v ∈ F.Λᶜ, Even (F.G.degree v) → v ∈ F.Y₀) ∧
        (∑ v ∈ F.Λᶜ.filter (fun v => Even (F.G.degree v)), (F.f₀ v).val) % 2 = 0)

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem prob_lb (h : F.Fit r) (hφ : F.φ i U ≠ 0) {v : Fin (m+1)} (hv : v ∈ F.Z i) (x : ℕ) :
    prob (offs (Fin (m+1)) w hw) (fun X => (F.lb i U X v).val = x) = win (F.step i) w (F.P i U v) x := by
  simp only [lb_val h hφ hv]
  rw [prob_offs hw v fun j => F.P i U v + F.step i*j.val = x]
  unfold win
  split
  next h1 =>
    obtain ⟨j₀, h0, h1⟩ := h1
    have h2 : (univ.filter fun j : Fin w => F.P i U v + F.step i*j.val = x) = {⟨j₀, h0⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      exact ⟨fun h2 => Nat.eq_of_mul_eq_mul_left (h.stp i).1 (Nat.add_left_cancel (h2.trans h1.symm)),
        fun h2 => by rw [h2]; exact h1⟩
    have h3 : (univ.filter fun j : Fin w => F.P i U v + F.step i*j.val = x).card = 1 := by rw [h2, card_singleton]
    have h4 := (Nat.cast_inj (R:=ℝ)).2 h3
    rw [Nat.cast_one] at h4
    convert congrArg (· / (w:ℝ)) h4
  next h1 =>
    have h2 : (univ.filter fun j : Fin w => F.P i U v + F.step i*j.val = x) = ∅ :=
      filter_false_of_mem fun j _ hj => h1 ⟨j.val, j.isLt, hj⟩
    have h3 : (univ.filter fun j : Fin w => F.P i U v + F.step i*j.val = x).card = 0 := by rw [h2, card_empty]
    have h4 := (Nat.cast_inj (R:=ℝ)).2 h3
    rw [Nat.cast_zero] at h4
    have h5 : ((univ.filter fun j : Fin w => F.P i U v + F.step i*j.val = x).card : ℝ)/w = 0 := by rw [h4, zero_div]
    convert h5

omit [Fintype ι] in
theorem load_eq (h : F.Fit r) (t : Tok m H ι) : load F.s (F.wt hw) t ≤ ∑ i, ∑ U, F.φ i U *
    prob (offs (Fin (m+1)) w hw) (fun X => t ∈ F.toks i U X) := by
  refine (sum_E (F:=F) hw fun i U X => if t ∈ F.toks i U X then (1:ℝ) else 0).trans_le ?_
  refine sum_le_sum fun i _ => sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (h.nn i U)
  rw [prob_eq]
  refine RandomTree.Colour.mono _ fun X => ?_
  split
  · exact le_rfl
  · split <;> norm_num

omit [Fintype ι] in
/-- Load of a label or a length. -/
theorem load_le (h : F.Fit r) (t : Tok m H ι) (ht : ∀ k, t ≠ .I k)
    (T : Fin (m+1) → Prop) (S : I → Finset (Sym2 (Fin (m+1)))) (d : ℕ)
    (h1 : ∀ i U X, ∀ v ∈ F.Z i, F.tk i U X (.inl v) = t → T v ∧ (F.lb i U X v).val = d)
    (h2 : ∀ i U X, ∀ a ∈ F.free i, F.tk i U X (.inr a) = t → a ∈ S i ∧ F.len i U X a = d) :
    load F.s (F.wt hw) t ≤ F.LV T d + F.LD hw S d := by
  refine (load_eq hw h t).trans ?_
  unfold LV LD
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  by_cases hφ : F.φ i U = 0
  · simp only [hφ, zero_mul, add_zero, le_refl]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h.nn i U)
  refine (prob_union _ _ (F.atoms i) (fun a X => F.tk i U X a = t) fun X hX => mem_toks ht hX).trans ?_
  unfold atoms
  rw [sum_disj_sum]
  refine add_le_add ?_ ?_
  · rw [sum_filter]
    refine sum_le_sum fun v hv => ?_
    by_cases hT : T v
    · rw [if_pos hT, ← prob_lb hw h hφ hv]
      exact prob_le _ fun X hX => (h1 i U X v hv hX).2
    · rw [if_neg hT]
      exact (prob_zero _ fun X hX => hT (h1 i U X v hv hX).1).le
  · calc _ ≤ ∑ a ∈ F.free i, if a ∈ S i then
        prob (offs (Fin (m+1)) w hw) (fun X => F.len i U X a = d) else 0 := sum_le_sum fun a ha => by
          by_cases hS : a ∈ S i
          · rw [if_pos hS]; exact prob_le _ fun X hX => (h2 i U X a ha hX).2
          · rw [if_neg hS]; exact (prob_zero _ fun X hX => hS (h2 i U X a ha hX).1).le
      _ = ∑ a ∈ (F.free i).filter (· ∈ S i), prob (offs (Fin (m+1)) w hw)
          (fun X => F.len i U X a = d) := (sum_filter _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.1 ha).2)
          fun a _ _ => prob_nn _ _

omit [Fintype ι] [DecidableEq ι] in
theorem LV_false (d : ℕ) : F.LV (fun _ => False) d = 0 := by
  simp only [LV, filter_False, sum_empty, mul_zero, sum_const_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem LD_empty (d : ℕ) : F.LD hw (fun _ => ∅) d = 0 := by
  simp only [LD, sum_empty, mul_zero, sum_const_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem len_pos (h : F.Fit r) (hφ : F.φ i U ≠ 0) (hO : F.Ok i U X) {a : Sym2 (Fin (m+1))}
    (ha : a ∈ F.new i) : F.len i U X a ≠ 0 := by
  have hv := valid h hφ hO
  induction a using Sym2.inductionOn with
  | _ p q =>
    obtain ⟨h1, h2, h3⟩ := mem_internal.1 (mem_sdiff.1 ha).1
    have h4 : over F.f₀ (F.Z i) (F.lb i U X) p ≠ over F.f₀ (F.Z i) (F.lb i U X) q := fun he =>
      h1.ne (hv.inj (mem_coe.2 h2) (mem_coe.2 h3) he)
    have h5 : (over F.f₀ (F.Z i) (F.lb i U X) p).val ≠ (over F.f₀ (F.Z i) (F.lb i U X) q).val :=
      fun he => h4 (Fin.ext he)
    show distLabel (over F.f₀ (F.Z i) (F.lb i U X) p) (over F.f₀ (F.Z i) (F.lb i U X) q) ≠ 0
    unfold distLabel; omega

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem blk_val {t : Tok m H ι} {z : Fin (m+1)} (hz : z ∈ F.C.blk t) :
    z.val / F.C.B = tval t / F.C.B := by
  cases t with
  | I k => exact absurd hz (not_mem_empty _)
  | _ => exact (mem_filter.1 hz).2

omit [Fintype ι] in
/-- The family gives a plan. -/
theorem plan (h : F.Fit r) {J : ℕ} {R : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)}
    {ρ₁ η γ : ℝ} (hN : F.Numbers hw J R nb ρ₁ η γ) {r' : ℕ} (hr : r ≤ r') :
    Plan F.C F.s (F.wt hw) r' where
  good e t ht := by
    rcases mem_insert.1 ht with rfl | ht
    · trivial
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    rcases a with v | a
    · have hv := inl_mem_disjSum.1 ha
      have h0 : (F.lb e.1.1 e.1.2.1 e.1.2.2 v).val ≠ 0 := fun h1 => by
        obtain ⟨y, hy, hy0⟩ := h.zero
        exact h.awayL _ _ e.2.1 _ v hv (mem_image.2 ⟨y, hy, Fin.ext (hy0.trans h1.symm)⟩)
      show F.C.good (F.tv v _)
      unfold tv
      split
      · exact h0
      next h1 =>
        cases h2 : F.ct v with
        | none => exact ⟨h0, (hN.lO _ h0).2⟩
        | some j => exact e.2.2.2 v hv h1 j h2
    · have h1 := len_pos h e.2.1 e.2.2 (free_new (inr_mem_disjSum.1 ha))
      have h2 : (ob 2 (F.len e.1.1 e.1.2.1 e.1.2.2 a) : Nm m).2.val ≠ 0 := by
        rw [ob_val (len_le a)]; exact h1
      exact ⟨h2, (hN.lD _ h2).2⟩
  apart e t ht t' ht' hne := by
    rw [disjoint_left]
    intro z hz hz'
    rcases mem_insert.1 ht with rfl | ht
    · exact absurd hz (not_mem_empty _)
    rcases mem_insert.1 ht' with rfl | ht'
    · exact absurd hz' (not_mem_empty _)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ht'
    have h1 := blk_val hz
    have h2 := blk_val hz'
    rw [tk_val] at h1 h2
    exact e.2.2.1 a ha a' ha' (fun h3 => hne (by rw [h3])) (h1.symm.trans h2)
  nonempty e := ⟨_, mem_insert_self _ _⟩
  rank e := ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)).trans ((h.rk _).trans hr)
  wnn e := mul_nonneg (h.nn _ _) ((offs (Fin (m+1)) w hw).pos _)
  load t ht := by
    have tvA {v x x'} (h1 : (F.tv v x : Tok m H ι) = .A x') : v ∈ F.Λ.image F.par ∧ x = x' := by
      unfold tv at h1
      split at h1
      next h2 => exact ⟨h2, Tok.A.inj h1⟩
      · cases h2 : F.ct v <;> rw [h2] at h1 <;> simp at h1
    have tvO {v x x'} (h1 : (F.tv v x : Tok m H ι) = .O x') :
        (v ∉ F.Λ.image F.par ∧ F.ct v = none) ∧ x = x' := by
      unfold tv at h1
      split at h1
      · simp at h1
      next h2 =>
        cases h3 : F.ct v <;> rw [h3] at h1
        · exact ⟨⟨h2, rfl⟩, Tok.O.inj h1⟩
        · simp at h1
    have tvQ {v x x' j} (h1 : (F.tv v x : Tok m H ι) = .Q j x') :
        (v ∉ F.Λ.image F.par ∧ F.ct v = some j) ∧ x = x' := by
      unfold tv at h1
      split at h1
      · simp at h1
      next h2 =>
        cases h3 : F.ct v <;> rw [h3] at h1
        · simp at h1
        · obtain ⟨h4, h5⟩ := Tok.Q.inj h1
          exact ⟨⟨h2, by rw [h4]⟩, h5⟩
    have tvD {v x x'} (h1 : (F.tv v x : Tok m H ι) = .D x') : False := by
      unfold tv at h1
      split at h1
      · simp at h1
      · cases h2 : F.ct v <;> rw [h2] at h1 <;> simp at h1
    cases t with
    | A x =>
      refine (load_le hw h _ (by simp) (fun v => v ∈ F.Λ.image F.par) (fun _ => ∅) x
        (fun i U X v hv h1 => ⟨(tvA h1).1, congrArg Fin.val (tvA h1).2⟩)
        fun i U X a ha h1 => by simp [tk] at h1).trans ?_
      rw [LD_empty, add_zero]; exact hN.lA x ht
    | O x =>
      refine (load_le hw h _ (by simp) (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = none) (fun _ => ∅) x
        (fun i U X v hv h1 => ⟨(tvO h1).1, congrArg Fin.val (tvO h1).2⟩)
        fun i U X a ha h1 => by simp [tk] at h1).trans ?_
      rw [LD_empty, add_zero]; exact (hN.lO x ht.1).1
    | D d =>
      refine (load_le hw h _ (by simp) (fun _ => False) F.free d
        (fun i U X v hv h1 => (tvD h1).elim) fun i U X a ha h1 => ⟨ha, ?_⟩).trans ?_
      · have h2 := congrArg tval h1
        rw [tk_val] at h2
        exact h2
      · rw [LV_false, zero_add]; exact (hN.lD d ht.1).1
    | Q j x =>
      refine (load_le hw h _ (by simp) (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = some j) (fun _ => ∅) x
        (fun i U X v hv h1 => ⟨(tvQ h1).1, congrArg Fin.val (tvQ h1).2⟩)
        fun i U X a ha h1 => by simp [tk] at h1).trans ?_
      rw [LD_empty, add_zero]; exact hN.lQ j x
    | I k =>
      refine (load_eq hw h _).trans (le_trans ?_ (hN.lI k))
      rw [sum_filter]
      refine sum_le_sum fun i _ => ?_
      split
      · exact sum_le_sum fun U _ => mul_le_of_le_one_right (h.nn i U) (prob_one_le _ _)
      next h1 =>
        refine le_of_eq (sum_eq_zero fun U _ => mul_eq_zero_of_right _ (prob_zero _ fun X hX => ?_))
        rcases mem_insert.1 hX with h2 | h2
        · exact h1 (Tok.I.inj h2).symm
        · obtain ⟨a, _, h3⟩ := mem_image.1 h2
          exact tk_ne a k h3

omit [Fintype ι] [DecidableEq ι] in
/-- Collisions cost little in every bounded sum. -/
theorem lower (h : F.Fit r) (htot : ∑ i, ∑ U, F.φ i U ≤ 2*m) {δ c : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hloss : ∀ i U, F.φ i U ≠ 0 → prob (offs (Fin (m+1)) w hw) (fun X => ¬ F.Ok i U X) ≤ δ)
    (f : I → Fin n → (Fin (m+1) → Fin w) → ℝ) (hf : ∀ i U X, f i U X ≤ c) :
    ∑ i, ∑ U, F.φ i U * mean (offs (Fin (m+1)) w hw) (f i U) ≤
      ∑ e : F.E, F.wt hw e * f e.1.1 e.1.2.1 e.1.2.2 + 2*m*(c*δ) := by
  rw [sum_E hw f]
  have h1 (i U) : F.φ i U * mean (offs (Fin (m+1)) w hw) (f i U) ≤ F.φ i U *
      mean (offs (Fin (m+1)) w hw) (fun X => if F.Ok i U X then f i U X else 0) + F.φ i U*(c*δ) := by
    by_cases hφ : F.φ i U = 0
    · simp only [hφ, zero_mul, add_zero, le_refl]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h.nn i U)
    have h2 := mul_le_mul_of_nonneg_left (hloss i U hφ) hc
    refine le_trans ?_ (add_le_add_left h2 _)
    rw [prob_eq]
    have h3 : c * mean (offs (Fin (m+1)) w hw) (fun X => if ¬ F.Ok i U X then (1:ℝ) else 0) =
        mean (offs (Fin (m+1)) w hw) fun X => c * if ¬ F.Ok i U X then (1:ℝ) else 0 := by
      simp only [mean, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h3, ← RandomTree.Colour.add]
    refine RandomTree.Colour.mono _ fun X => ?_
    by_cases hO : F.Ok i U X
    · rw [if_pos hO, if_neg (not_not.2 hO), mul_zero, add_zero]
    · rw [if_neg hO, if_pos hO, mul_one, zero_add]; exact hf i U X
  refine (sum_le_sum fun i _ => sum_le_sum fun U _ => h1 i U).trans ?_
  simp only [sum_add_distrib, ← sum_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right htot (by positivity)) _

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem new_card (h : F.Fit r) (i : I) : (F.new i).card ≤ 2*r := by
  have h1 : (F.free i).card + (F.Z i).card + 1 ≤ r := by
    have := h.rk i
    unfold atoms at this
    rw [card_disjSum] at this
    omega
  have h2 : F.new i ⊆ F.free i ∪ (F.Z i).biUnion fun v => (F.Y₀.filter fun y => F.G.Adj v y).image
      fun y => s(v, y) := fun a ha => by
    by_cases hf : a ∈ F.free i
    · exact mem_union_left _ hf
    · have h3 : ∃ v ∈ F.Z i, ∃ y, a = s(v, y) ∧ F.cov v y := by
        by_contra h4
        exact hf (mem_filter.2 ⟨ha, h4⟩)
      obtain ⟨v, hv, y, rfl, hc⟩ := h3
      exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_image.2 ⟨y, mem_filter.2 ⟨hc.1,
        (mem_internal.1 (mem_sdiff.1 ha).1).1⟩, rfl⟩⟩)
  have h3 : ((F.Z i).biUnion fun v => (F.Y₀.filter fun y => F.G.Adj v y).image fun y => s(v, y)).card ≤
      (F.Z i).card * 1 := card_biUnion_le_card_mul _ _ _ fun v hv => card_image_le.trans
    (card_le_one.2 fun y hy y' hy' => h.one i v hv y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1
      (mem_filter.1 hy).2 (mem_filter.1 hy').2)
  have := (card_le_card h2).trans (card_union_le _ _)
  omega

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
/-- Number of new lengths in a range. -/
theorem fresh_count (h : F.Fit r) (e : F.E) (Q : ℕ → Prop) [DecidablePred Q] :
    ((fresh F.G F.Y₀ F.f₀ (F.z e) (F.g e)).filter Q).card =
      ((F.new e.1.1).filter fun a => Q (F.len e.1.1 e.1.2.1 e.1.2.2 a)).card := by
  have h1 : (fresh F.G F.Y₀ F.f₀ (F.z e) (F.g e)).filter Q = ((F.new e.1.1).filter fun a =>
      Q (F.len e.1.1 e.1.2.1 e.1.2.2 a)).image (F.len e.1.1 e.1.2.1 e.1.2.2) := by
    show ((F.new e.1.1).image (F.len e.1.1 e.1.2.1 e.1.2.2)).filter Q = _
    rw [filter_image]
  rw [h1]
  exact card_image_of_injOn fun a ha b hb he => len_inj h e.2.2 (mem_filter.1 (mem_coe.1 ha)).1
    (mem_filter.1 (mem_coe.1 hb)).1 he

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem mean_count (Q : ℕ → Prop) [DecidablePred Q] (W : Finset ℕ) (hW : ∀ d ∈ W, Q d) :
    ∑ d ∈ W, ∑ a ∈ F.new i, prob (offs (Fin (m+1)) w hw) (fun X => F.len i U X a = d) ≤
      mean (offs (Fin (m+1)) w hw) fun X => (((F.new i).filter fun a => Q (F.len i U X a)).card : ℝ) := by
  have h1 (X : Fin (m+1) → Fin w) : (((F.new i).filter fun a => Q (F.len i U X a)).card : ℝ) =
      ∑ a ∈ F.new i, if Q (F.len i U X a) then (1:ℝ) else 0 := (sum_boole _ _).symm
  simp only [h1, prob_eq]
  unfold mean
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ((offs (Fin (m+1)) w hw).pos X)
  rw [sum_ite_eq]
  by_cases h2 : F.len i U X a ∈ W
  · rw [if_pos h2, if_pos (hW _ h2)]
  · rw [if_neg h2]; split <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem mean_LD (Q : ℕ → Prop) [DecidablePred Q] (W : Finset ℕ) (hW : ∀ d ∈ W, Q d) (h : F.Fit r) :
    ∑ d ∈ W, F.LD hw F.new d ≤ ∑ i, ∑ U, F.φ i U * mean (offs (Fin (m+1)) w hw)
      fun X => (((F.new i).filter fun a => Q (F.len i U X a)).card : ℝ) := by
  unfold LD
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mean_count hw Q W hW) (h.nn i U)

omit [Fintype ι] in
/-- Shortfalls of the plan. -/
theorem loads (h : F.Fit r) {J : ℕ} {R : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)}
    {ρ₁ η γ δ : ℝ} (hN : F.Numbers hw J R nb ρ₁ η γ) (hρ : 0 ≤ ρ₁) (hδ : 0 ≤ δ) (hJm : J ≤ m)
    (hloss : ∀ i U, F.φ i U ≠ 0 → prob (offs (Fin (m+1)) w hw) (fun X => ¬ F.Ok i U X) ≤ δ)
    (h1 : 8*(r*δ) ≤ η) (h2 : 8*(η*m) ≤ ρ₁*J) {η' : ℝ} (h3 : η ≤ η') :
    Loads F.C F.G F.Λ F.par F.Y₀ F.f₀ R nb F.s (F.wt hw) F.z F.g J (2*r) ρ₁ η' γ := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hη : 0 ≤ η := le_trans (by positivity) h1
  have hJ' : ρ₁*J ≤ ρ₁*m := mul_le_mul_of_nonneg_left (by exact_mod_cast hJm) hρ
  have hZ (i) : ((F.Z i).card : ℝ) ≤ 2*r := by
    have h4 := h.rk i
    unfold atoms at h4
    rw [card_disjSum] at h4
    exact_mod_cast (by omega : (F.Z i).card ≤ 2*r)
  have herr : 2*m*(2*r*δ) ≤ η/2*m := by
    have := mul_le_mul_of_nonneg_right h1 hm
    linarith only [this]
  have low := fun f hf => lower (F:=F) hw h hN.tot (by positivity : (0:ℝ) ≤ 2*r) hδ hloss f hf
  have hnew (Q : ℕ → Prop) [DecidablePred Q] (i U X) :
      (((F.new i).filter fun a => Q (F.len i U X a)).card : ℝ) ≤ 2*r := by
    exact_mod_cast (card_filter_le _ _).trans (new_card h i)
  refine ⟨?_, fun e => ⟨?_, ?_⟩, hN.start, hN.leaves, ?_, ?_, fun k hk hk' => ?_, ?_, hN.rep, ?_, ?_⟩
  · have h4 := sum_E (F:=F) hw fun _ _ _ => (1:ℝ)
    simp only [mul_one] at h4
    rw [h4]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun U _ => ?_) hN.tot
    rw [← prob_eq]
    exact mul_le_of_le_one_right (h.nn i U) (prob_one_le _ _)
  · have h4 := h.rk e.1.1
    unfold atoms at h4
    rw [card_disjSum] at h4
    show (F.Z e.1.1).card ≤ 2*r
    omega
  · exact card_image_le.trans (new_card h _)
  · have h4 := low (fun i _ _ => ((F.Z i).card : ℝ)) fun i _ _ => hZ i
    simp only [constant] at h4
    show _ ≤ ∑ e : F.E, F.wt hw e * ((F.Z e.1.1).card : ℝ) + _
    linarith only [h4, hN.free, herr, h2, hJ', mul_nonneg hη hm]
  · have h4 := low (fun i _ _ => (((F.Z i).filter fun u => u ∈ F.Λ.image F.par).card : ℝ))
      fun i _ _ => (Nat.cast_le.2 (card_filter_le _ _)).trans (hZ i)
    simp only [constant] at h4
    show _ ≤ ∑ e : F.E, F.wt hw e * (((F.Z e.1.1).filter fun u => u ∈ F.Λ.image F.par).card : ℝ) + _
    linarith only [h4, hN.anch, herr, h2, mul_nonneg hη hm]
  · have h4 := low (fun i U X => (((F.new i).filter fun a => m ≤ F.len i U X a + k).card : ℝ))
      (hnew fun d => m ≤ d + k)
    have h5 := mean_LD hw (fun d => m ≤ d + k) ((Icc 1 m).filter fun d => m ≤ d + k)
      (fun d hd => (mem_filter.1 hd).2) h
    have h6 : ∑ e : F.E, F.wt hw e * (upTo F.G F.Y₀ F.f₀ (F.z e) (F.g e) k : ℝ) = ∑ e : F.E, F.wt hw e *
        (((F.new e.1.1).filter fun a => m ≤ F.len e.1.1 e.1.2.1 e.1.2.2 a + k).card : ℝ) :=
      sum_congr rfl fun e _ => by
        unfold upTo; congr 2; convert fresh_count h e fun d => m ≤ d + k
    rw [h6]
    have h7 : ρ₁*J ≤ ρ₁*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hρ
    linarith only [h4, h5, hN.len k hk hk', herr, h2, h7, mul_nonneg hη hm]
  · have h4 := low (fun i U X => (((F.new i).filter fun a => m < F.len i U X a + J).card : ℝ))
      (hnew fun d => m < d + J)
    have h5 := mean_LD hw (fun d => m < d + J) ((Icc 1 m).filter fun d => m < d + J)
      (fun d hd => (mem_filter.1 hd).2) h
    have h6 : ∑ e : F.E, F.wt hw e * (((fresh F.G F.Y₀ F.f₀ (F.z e) (F.g e)).filter
        fun d => m < d + J).card : ℝ) = ∑ e : F.E, F.wt hw e *
        (((F.new e.1.1).filter fun a => m < F.len e.1.1 e.1.2.1 e.1.2.2 a + J).card : ℝ) :=
      sum_congr rfl fun e _ => by congr 2; convert fresh_count h e fun d => m < d + J
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right h3 hm
    linarith only [h4, h5, hN.top, herr, h7]
  · intro M hM Q hQ v hv
    have h4 : M.biUnion F.z = (M.image fun e => e.1.1).biUnion F.Z := by
      rw [image_biUnion]; rfl
    rw [h4] at hv ⊢
    refine hN.ord _ (fun i hi i' hi' he => ?_) Q hQ v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hi)
    obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hi')
    by_cases h5 : a = a'
    · rw [h5]
    · refine (disjoint_left.1 (hM a ha a' ha' h5) (mem_insert_self _ _) ?_).elim
      show Tok.I (F.κ a.1.1) ∈ insert (Tok.I (F.κ a'.1.1)) _
      rw [he]; exact mem_insert_self _ _
  · exact hN.parity.imp_left fun ⟨v, h1, h2, h3, h4, h5⟩ => ⟨v, h1, h2, h3, fun e => h4 _, h5⟩

end Fam

/-- **Numerical conditions suffice.** -/
theorem graceful_of_fam {q K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/4) (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ (H r A : ℕ) (K₀ K₁ K₂ K' : ℝ), 1 ≤ r → 0 < K₀ → 0 < K₁ →
    0 < K₂ → 0 < K' → ∃ B₀ : ℕ, ∀ B ≥ B₀, 0 < B → ∀ θ : ℝ, 0 < θ → ∃ ν : ℝ, 0 < ν ∧
    ∃ w₀ m₀ : ℕ, ∀ w ≥ w₀, ∀ hw : 0 < w, ∀ m ≥ m₀, 1 ≤ m → ∀ J : ℕ, ξ*m ≤ J → 4*J ≤ m →
    ∀ (n : ℕ) (I ι : Type) [Fintype I] [Fintype ι] [DecidableEq ι] (F : Fam m H n w I ι),
    F.C.B = B → F.C.q = q → F.C.θ = θ → (∀ j, F.C.a j ≤ A) →
    (∀ d : ℕ, 1 ≤ d → d + J ≤ m → |F.C.pd d - q*(1 + τ*(1 - 2*d/m))| ≤ q*(K*τ^2)) →
    F.Fit r → F.Spread K₀ K₁ K₂ K' ν → ∀ (R : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)),
    Ready F.G F.Λ F.Y₀ F.z R nb → Pendant F.G F.Λ F.par → F.G.IsTree →
    F.Numbers hw J R nb ρ₁ η γ → Graceful F.G := by
  obtain ⟨τ₀, h0, h1⟩ := graceful_of_plan hq hq1 hK
  refine ⟨τ₀, h0, fun τ ht hτ => ?_⟩
  obtain ⟨ρ₁, hρ₁, h2⟩ := h1 τ ht hτ
  refine ⟨ρ₁, hρ₁, fun ξ hξ hξ1 γ hγ => ?_⟩
  obtain ⟨η', hη', h3⟩ := h2 ξ hξ hξ1 γ hγ
  obtain ⟨η, hηd⟩ : ∃ η, η = min η' (ρ₁*ξ/8) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min hη' (by positivity)
  have hη1 : η ≤ η' := by rw [hηd]; exact min_le_left _ _
  have hη2 : 8*η ≤ ρ₁*ξ := by
    have : η ≤ ρ₁*ξ/8 := by rw [hηd]; exact min_le_right _ _
    linarith only [this]
  refine ⟨η, hη, fun H r A K₀ K₁ K₂ K' hr hK₀ hK₁ hK₂ hK' => ?_⟩
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (16*r*(r*(r*(A+1)))/η)
  refine ⟨B₀, fun B hBB hB θ hθ => ?_⟩
  obtain ⟨q₀, hq₀, m₁, _, h4⟩ := h3 H B (2*r) θ (by omega) hB hθ
  obtain ⟨w₁, hw₁⟩ := exists_nat_ge (16*r*(r^2*(2*B)+r*(2*(A+1)))/η)
  obtain ⟨w₂, hw₂⟩ := exists_nat_ge (3*(K₁*(r^2*(4*K'*K₀)))/q₀)
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (3*(K₂*(r*(2*K'*K₀)))/q₀)
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨q₀/(24*(K'*K₀)), by positivity, max w₁ w₂, max m₁ m₂, ?_⟩
  intro w hww hw m hm hm1 J hJ hJ4 n I ι _ _ _ F hFB hFq hFθ hFA hpd hfit hs R nb hR hΛ hT hN
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  have e1 : (w₁:ℝ) ≤ w := by exact_mod_cast (le_max_left _ _).trans hww
  have e2 : (w₂:ℝ) ≤ w := by exact_mod_cast (le_max_right _ _).trans hww
  have e3 : (m₂:ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have e4 : (B₀:ℝ) ≤ B := by exact_mod_cast hBB
  -- collisions
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = η/(8*r) := ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [hδd]; positivity
  have hloss : ∀ i U, F.φ i U ≠ 0 → prob (offs (Fin (m+1)) w hw) (fun X => ¬ F.Ok i U X) ≤ δ := by
    intro i U hφ
    refine (Fam.loss hw hfit hφ hFA).trans ?_
    rw [hFB]
    have f1 : (((r*w/B+2)*(A+1) : ℕ):ℝ) ≤ (r*w/B+2)*(A+1) := by
      have f0 : (((r*w/B : ℕ)):ℝ) ≤ r*w/B := by exact_mod_cast Nat.cast_div_le (α:=ℝ) (m:=r*w) (n:=B)
      push_cast
      exact mul_le_mul_of_nonneg_right (add_le_add_right f0 _) (by positivity)
    have f2 : (((r*w/B+2)*(A+1) : ℕ):ℝ)/w ≤ r*(A+1)/B + 2*(A+1)/w := by
      refine (div_le_div_of_nonneg_right f1 hw'.le).trans (le_of_eq ?_)
      field_simp; ring
    have f3 : r*(r*(A+1)/B) ≤ η/(16*r) := by
      have := (div_le_iff₀ hη).1 (hB₀.trans e4)
      rw [le_div_iff₀ (by positivity), mul_comm (r:ℝ), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ hB']
      linarith only [this]
    have f4 : (r^2*(2*B)+r*(2*(A+1)))/w ≤ η/(16*r) := by
      have := (div_le_iff₀ hη).1 (hw₁.trans e1)
      rw [div_le_div_iff₀ hw' (by positivity)]
      linarith only [this]
    have f5 : (r:ℝ)^2*(2*B/w) + r*(r*(A+1)/B + 2*(A+1)/w) =
        r*(r*(A+1)/B) + (r^2*(2*B)+r*(2*(A+1)))/w := by field_simp; ring
    have f6 : η/(16*r) + η/(16*r) = δ := by rw [hδd]; field_simp; ring
    refine (add_le_add_left (mul_le_mul_of_nonneg_left f2 hr0.le) _).trans ?_
    rw [f5, ← f6]
    exact add_le_add f3 f4
  have hηJ : 8*(η*m) ≤ ρ₁*J := by
    have h7 := mul_le_mul_of_nonneg_left hJ hρ₁.le
    have h8 := mul_le_mul_of_nonneg_right hη2 hm'.le
    linarith only [h7, h8]
  refine h4 m ((le_max_left _ _).trans hm) J hJ hJ4 F.C hFB hFq hFθ hpd F.G F.Λ F.Y₀ R F.par F.f₀ nb
    F.E ι F.s (F.wt hw) F.z F.g hT hΛ (Fam.plan hw hfit hN (by omega)) (fun u v huv => ?_)
    (Fam.pieces hfit) hR (Fam.loads hw hfit hN hρ₁.le hδ (by omega) hloss (by
      rw [hδd]; exact le_of_eq (by field_simp; ring)) hηJ hη1)
  refine (Fam.link_le hw hfit hs hm1 hK₀.le hK'.le hK₁.le hK₂.le (by positivity) huv).trans ?_
  have f1 : K₁*(r^2*(4*K'*K₀/w)) ≤ q₀/3 := by
    have := (div_le_iff₀ hq₀).1 (hw₂.trans e2)
    rw [show K₁*(r^2*(4*K'*K₀/w)) = K₁*(r^2*(4*K'*K₀))/w by ring, div_le_div_iff₀ hw' (by norm_num)]
    linarith only [this]
  have f2 : 8*K'*K₀*(q₀/(24*(K'*K₀))) = q₀/3 := by field_simp; ring
  have f3 : K₂*(r*(2*K'*K₀/m)) ≤ q₀/3 := by
    have := (div_le_iff₀ hq₀).1 (hm₂.trans e3)
    rw [show K₂*(r*(2*K'*K₀/m)) = K₂*(r*(2*K'*K₀))/m by ring, div_le_div_iff₀ hm' (by norm_num)]
    linarith only [this]
  rw [f2]
  linarith only [f1, f3]

end LargeTrees.Place

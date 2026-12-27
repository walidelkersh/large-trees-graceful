import LargeTrees.Place.FamilyLosses

/-!
# Pair weights of a family

Two different tokens lie in a common placement with small total weight (`Fam.link_le`): two offsets are
prescribed, or the tokens are the label and the contact length of one vertex, or one is the index.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι}
  {i : I} {U : Fin n} {X : Fin (m+1) → Fin w} {r : ℕ} [Fintype I]

/-- Spread of positions and weights. -/
structure Spread (F : Fam m H n w I ι) (K₀ K₁ K₂ K ν : ℝ) : Prop where
  phi : ∀ i U, F.φ i U ≤ K₀/m
  card : (Fintype.card I : ℝ) ≤ K₁*m
  dup : ∀ k, ((univ.filter fun i => F.κ i = k).card : ℝ) ≤ K₂
  win : ∀ i, ∀ a ∈ F.atoms i, ∀ d, ((univ.filter fun U : Fin n =>
    F.φ i U ≠ 0 ∧ ∃ X, F.num i U X a = d).card : ℝ) ≤ K*w
  con : ∀ y ∈ F.Y₀, ((univ.filter fun z : I × Fin (m+1) =>
    z.2 ∈ F.Z z.1 ∧ s(z.2, y) ∈ F.free z.1).card : ℝ) ≤ ν*m

/-- Integer of a token. -/
def tval : Tok m H ι → ℕ
  | .A x => x
  | .O x => x
  | .D x => x
  | .Q _ x => x
  | .I _ => 0

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem tv_val (v x : Fin (m+1)) : tval (F.tv v x) = x.val := by
  unfold tv
  split
  · rfl
  · cases F.ct v <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem len_le (a : Sym2 (Fin (m+1))) : F.len i U X a ≤ m := by
  induction a using Sym2.inductionOn with
  | _ u v => exact dist_le _ _

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem tk_val (a : Fin (m+1) ⊕ Sym2 (Fin (m+1))) : tval (F.tk i U X a) = F.num i U X a := by
  rcases a with v | a
  · exact tv_val _ _
  · exact ob_val (len_le a)

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem tk_ne (a : Fin (m+1) ⊕ Sym2 (Fin (m+1))) (k : ι) : F.tk i U X a ≠ .I k := by
  rcases a with v | a
  · show F.tv v _ ≠ _
    unfold tv
    split
    · simp
    · cases F.ct v <;> simp
  · simp [tk]

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem tk_off {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))} {u : Fin (m+1)} (hu : ¬ vs a u) (j : Fin w) :
    F.tk i U (update X u j) a = F.tk i U X a := by
  have h := num_off (F:=F) (i:=i) (U:=U) (X:=X) hu j
  rcases a with v | a
  · have h1 : F.lb i U (update X u j) v = F.lb i U X v := Fin.ext h
    show F.tv v _ = F.tv v _
    rw [h1]
  · have h1 : F.len i U (update X u j) a = F.len i U X a := h
    show Tok.D _ = Tok.D _
    rw [h1]

variable (hw : 0 < w)

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem atom_end {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))} (ha : a ∈ F.atoms i) :
    ∃ u ∈ F.Z i, vs a u := by
  rcases a with v | b
  · exact ⟨v, inl_mem_disjSum.1 ha, rfl⟩
  · obtain ⟨v, hv, u, rfl, _⟩ := new_ends (free_new (inr_mem_disjSum.1 ha))
    exact ⟨v, hv, Sym2.mem_mk_left _ _⟩

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
/-- One prescribed atom. -/
theorem prob_tk (h : F.Fit r) (hφ : F.φ i U ≠ 0) {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ F.atoms i) (t : Tok m H ι) {u : Fin (m+1)} (hu : u ∈ F.Z i) (hau : vs a u) (X) :
    ∃ S : Finset (Fin w), S.card ≤ 2 ∧ ∀ j, F.tk i U (update X u j) a = t → j ∈ S :=
  ⟨_, (num_card (X:=X) h hφ ha hu hau {tval t}).trans (by rw [card_singleton]), fun j hj =>
    mem_filter.2 ⟨mem_univ _, mem_singleton.2 (by rw [← tk_val, hj])⟩⟩

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem prob_one (h : F.Fit r) (hφ : F.φ i U ≠ 0) {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ F.atoms i) (t : Tok m H ι) :
    prob (offs (Fin (m+1)) w hw) (fun X => F.tk i U X a = t) ≤ 2/w := by
  obtain ⟨u, hu, hau⟩ := atom_end ha
  have h1 := one_offset hw u (Q:=fun X => F.tk i U X a = t) (Q':=fun _ => True)
    (prob_tk h hφ ha t hu hau) fun _ _ _ => trivial
  have h2 := mul_le_mul_of_nonneg_left (prob_one_le (offs (Fin (m+1)) w hw) fun _ => True)
    (by positivity : (0:ℝ) ≤ ((2:ℕ):ℝ)/w)
  rw [mul_one] at h2
  exact h1.trans h2

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem prob_two (h : F.Fit r) (hφ : F.φ i U ≠ 0) {a a' : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ F.atoms i) (ha' : a' ∈ F.atoms i) (t t' : Tok m H ι) {u : Fin (m+1)} (hu : u ∈ F.Z i)
    (h1 : vs a u) (h2 : ¬ vs a' u) :
    prob (offs (Fin (m+1)) w hw) (fun X => F.tk i U X a = t ∧ F.tk i U X a' = t') ≤ 2/w*(2/w) := by
  obtain ⟨u', hu', hau'⟩ := atom_end ha'
  refine two_offsets hw (u:=u') (v:=u) (k:=2) (k':=2) (Q':=fun X => F.tk i U X a' = t') (fun X => ?_)
    (fun X j hj => ?_) (prob_tk h hφ ha' t' hu' hau')
  · obtain ⟨S, h3, h4⟩ := prob_tk h hφ ha t hu h1 X
    exact ⟨S, h3, fun j hj => h4 j hj.1⟩
  · exact (tk_off h2 j).symm.trans hj.2

variable {K₀ K₁ K₂ K ν : ℝ}

omit [Fintype ι] in
/-- Sum over the times at which an atom has a prescribed value. -/
theorem sum_times (hs : F.Spread K₀ K₁ K₂ K ν) (hm : 0 < m) (hK₀ : 0 ≤ K₀)
    {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))} (ha : a ∈ F.atoms i) (t : Tok m H ι)
    (Q : Fin n → (Fin (m+1) → Fin w) → Prop) (hQ : ∀ U X, Q U X → F.tk i U X a = t) {β : ℝ}
    (hβ : 0 ≤ β) (hp : ∀ U, F.φ i U ≠ 0 → prob (offs (Fin (m+1)) w hw) (Q U) ≤ β) :
    ∑ U, F.φ i U * prob (offs (Fin (m+1)) w hw) (Q U) ≤ K*w*(K₀/m*β) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc : 0 ≤ K₀/m*β := by positivity
  let T := univ.filter fun U : Fin n => F.φ i U ≠ 0 ∧ ∃ X, F.num i U X a = tval t
  have h1 (U) : F.φ i U * prob (offs (Fin (m+1)) w hw) (Q U) ≤ if U ∈ T then K₀/m*β else 0 := by
    by_cases h2 : F.φ i U = 0
    · rw [h2, zero_mul]; split <;> first | exact hc | exact le_rfl
    · by_cases h3 : ∃ X, Q U X
      · obtain ⟨X, hX⟩ := h3
        rw [if_pos (mem_filter.2 ⟨mem_univ _, h2, X, by rw [← tk_val, hQ U X hX]⟩)]
        exact mul_le_mul (hs.phi i U) (hp U h2) (prob_nn _ _) (by positivity)
      · have h4 : prob (offs (Fin (m+1)) w hw) (Q U) = 0 := prob_zero _ fun X h5 => h3 ⟨X, h5⟩
        rw [h4, mul_zero]; split <;> first | exact hc | exact le_rfl
  refine (sum_le_sum fun U _ => h1 U).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hs.win i a ha (tval t)) hc

omit [Fintype ι] in
/-- Pair weight as a mean. -/
theorem link_eq (h : F.Fit r) (t t' : Tok m H ι) : link F.s (F.wt hw) t t' ≤ ∑ i, ∑ U, F.φ i U *
    prob (offs (Fin (m+1)) w hw) (fun X => t ∈ F.toks i U X ∧ t' ∈ F.toks i U X) := by
  have h1 : link F.s (F.wt hw) t t' = ∑ e : F.E, F.wt hw e *
      (fun i U X => if t ∈ F.toks i U X ∧ t' ∈ F.toks i U X then (1:ℝ) else 0) e.1.1 e.1.2.1 e.1.2.2 := by
    unfold link load inc
    refine sum_congr rfl fun e _ => ?_
    show F.wt hw e * (if t ∈ F.toks _ _ _ then (1:ℝ) else 0) * (if t' ∈ F.toks _ _ _ then (1:ℝ) else 0) = _
    by_cases h1 : t ∈ F.toks e.1.1 e.1.2.1 e.1.2.2 <;>
      by_cases h2 : t' ∈ F.toks e.1.1 e.1.2.1 e.1.2.2 <;> simp [h1, h2]
  rw [h1]
  refine (sum_E (F:=F) hw fun i U X => if t ∈ F.toks i U X ∧ t' ∈ F.toks i U X then (1:ℝ) else 0).trans_le ?_
  refine sum_le_sum fun i _ => sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (h.nn i U)
  rw [prob_eq]
  refine RandomTree.Colour.mono _ fun X => ?_
  split
  · exact le_rfl
  · split <;> norm_num

omit [Fintype ι] [Fintype I] in
theorem mem_toks {t : Tok m H ι} (ht : ∀ k, t ≠ .I k) (h : t ∈ F.toks i U X) :
    ∃ a ∈ F.atoms i, F.tk i U X a = t := by
  rcases mem_insert.1 h with h | h
  · exact absurd h (ht _)
  · exact mem_image.1 h

/-- Index and another token. -/
theorem link_index (h : F.Fit r) (hs : F.Spread K₀ K₁ K₂ K ν) (hm : 0 < m) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K)
    (k : ι) {t : Tok m H ι} (ht : t ≠ .I k) :
    ∑ i, ∑ U, F.φ i U * prob (offs (Fin (m+1)) w hw)
      (fun X => .I k ∈ F.toks i U X ∧ t ∈ F.toks i U X) ≤ K₂*(r*(2*K*K₀/m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hI {i U X} (h1 : Tok.I k ∈ F.toks i U X) : F.κ i = k := by
    rcases mem_insert.1 h1 with h1 | h1
    · exact (Tok.I.inj h1).symm
    · obtain ⟨a, _, h2⟩ := mem_image.1 h1
      exact absurd h2 (tk_ne a k)
  have h1 (i) : ∑ U, F.φ i U * prob (offs (Fin (m+1)) w hw)
      (fun X => .I k ∈ F.toks i U X ∧ t ∈ F.toks i U X) ≤ if F.κ i = k then r*(2*K*K₀/m) else 0 := by
    split
    next h2 =>
      by_cases h3 : ∃ k', t = .I k'
      · obtain ⟨k', rfl⟩ := h3
        refine le_trans (le_of_eq (sum_eq_zero fun U _ => ?_)) (by positivity)
        refine mul_eq_zero_of_right _ (prob_zero _ ?_)
        rintro X ⟨h4, h5⟩
        refine ht ?_
        rcases mem_insert.1 h5 with h5 | h5
        · rw [h5, hI h4]
        · obtain ⟨a, _, h6⟩ := mem_image.1 h5
          exact absurd h6 (tk_ne a k')
      · push_neg at h3
        have h4 (U) : F.φ i U * prob (offs (Fin (m+1)) w hw)
            (fun X => .I k ∈ F.toks i U X ∧ t ∈ F.toks i U X) ≤ ∑ a ∈ F.atoms i, F.φ i U *
              prob (offs (Fin (m+1)) w hw) (fun X => F.tk i U X a = t) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (prob_union _ _ _ _ fun X hX => mem_toks h3 hX.2) (h.nn i U)
        refine (sum_le_sum fun U _ => h4 U).trans ?_
        rw [sum_comm]
        have h5 (a) (ha : a ∈ F.atoms i) := sum_times hw hs hm hK₀ ha t
          (fun U X => F.tk i U X a = t) (fun _ _ h => h) (by positivity : (0:ℝ) ≤ 2/w)
          fun U hU => prob_one hw h hU ha t
        refine (sum_le_sum h5).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have h6 : K*w*(K₀/m*(2/w)) = 2*K*K₀/m := by field_simp; ring
        rw [h6]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ _).trans (h.rk i)) (by positivity)
    next h2 =>
      refine le_of_eq (sum_eq_zero fun U _ => ?_)
      exact mul_eq_zero_of_right _ (prob_zero _ fun X h3 => h2 (hI h3.1))
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hs.dup k) (by positivity)

omit [Fintype ι] in
/-- Two labels or lengths. -/
theorem link_pair (h : F.Fit r) (hs : F.Spread K₀ K₁ K₂ K ν) (hm : 0 < m) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K)
    {t t' : Tok m H ι} (ht : ∀ k, t ≠ .I k) (ht' : ∀ k, t' ≠ .I k) (hne : t ≠ t') :
    ∑ i, ∑ U, F.φ i U * prob (offs (Fin (m+1)) w hw)
      (fun X => t ∈ F.toks i U X ∧ t' ∈ F.toks i U X) ≤
        K₁*(r^2*(4*K*K₀/w)) + 8*K*K₀*ν := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  let At := Fin (m+1) ⊕ Sym2 (Fin (m+1))
  let d := tval t
  let d' := tval t'
  let Y' := F.Y₀.filter fun y => (F.f₀ y).val = d + d' ∨ (F.f₀ y).val = d - d' ∨ (F.f₀ y).val = d' - d
  let Y₂ := F.Y₀.filter fun y => ((F.f₀ y).val + d = d' ∨ (F.f₀ y).val + d' = d) ∨ (F.f₀ y).val = d + d'
  let N (y : Fin (m+1)) := univ.filter fun z : I × Fin (m+1) => z.2 ∈ F.Z z.1 ∧ s(z.2, y) ∈ F.free z.1
  let T : Finset (I × At × At) := Y₂.biUnion fun y =>
    (N y).image (fun z => (z.1, .inl z.2, .inr s(z.2, y))) ∪
      (N y).image fun z => (z.1, .inr s(z.2, y), .inl z.2)
  have hY : Y₂.card ≤ 2 := by
    have h1 : Y₂.card ≤ ({d' - d + (d - d'), d + d'} : Finset ℕ).card :=
      card_le_card_of_injOn (fun y => (F.f₀ y).val) (fun y hy => by
        have h2 := (mem_filter.1 (mem_coe.1 hy)).2
        refine mem_coe.2 (mem_insert.2 ?_)
        rw [mem_singleton]
        dsimp only
        omega) fun y hy y' hy' he => h.base.inj (mem_coe.2 (mem_filter.1 (mem_coe.1 hy)).1)
          (mem_coe.2 (mem_filter.1 (mem_coe.1 hy')).1) (Fin.ext he)
    exact h1.trans card_le_two
  have hT : (T.card : ℝ) ≤ 4*(ν*m) := by
    have hν : 0 ≤ ν*m := by
      obtain ⟨y, hy, _⟩ := h.zero
      exact (Nat.cast_nonneg _).trans (hs.con y hy)
    have h1 : (T.card : ℝ) ≤ ∑ y ∈ Y₂, (2*(ν*m) : ℝ) := by
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun y hy => ?_
      have h2 := (card_union_le ((N y).image (fun z => ((z.1, .inl z.2, .inr s(z.2, y)) : I × At × At)))
        ((N y).image fun z => ((z.1, .inr s(z.2, y), .inl z.2) : I × At × At))).trans
        (add_le_add card_image_le card_image_le)
      have h3 := (Nat.cast_le (α:=ℝ)).2 h2
      push_cast at h3
      have h4 : ((N y).card : ℝ) ≤ ν*m := hs.con y (mem_filter.1 hy).1
      linarith only [h3, h4]
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (Y₂.card : ℝ) ≤ 2 := by exact_mod_cast hY
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hν] : (0:ℝ) ≤ 2*(ν*m))
    linarith only [h1, h3]
  have key (i) (z : At × At) (hz : z ∈ F.atoms i ×ˢ F.atoms i) : ∑ U, F.φ i U *
      prob (offs (Fin (m+1)) w hw) (fun X => F.tk i U X z.1 = t ∧ F.tk i U X z.2 = t') ≤
      4*K*K₀/(m*w) + if (i, z) ∈ T then 2*K*K₀/m else 0 := by
    obtain ⟨a, a'⟩ := z
    obtain ⟨ha, ha'⟩ := mem_product.1 hz
    dsimp only at ha ha' ⊢
    have g0 : 0 ≤ 4*K*K₀/(m*w) := by positivity
    have g1 : (0:ℝ) ≤ if (i, a, a') ∈ T then 2*K*K₀/m else 0 := by split <;> positivity
    have gen (hp : ∀ U, F.φ i U ≠ 0 → prob (offs (Fin (m+1)) w hw)
        (fun X => F.tk i U X a = t ∧ F.tk i U X a' = t') ≤ 2/w*(2/w)) : ∑ U, F.φ i U *
      prob (offs (Fin (m+1)) w hw) (fun X => F.tk i U X a = t ∧ F.tk i U X a' = t') ≤
        4*K*K₀/(m*w) := by
      refine (sum_times hw hs hm hK₀ ha t (fun U X => F.tk i U X a = t ∧ F.tk i U X a' = t')
        (fun _ _ h => h.1) (by positivity) hp).trans (le_of_eq ?_)
      field_simp; ring
    by_cases haa : a = a'
    · subst haa
      refine le_trans (le_of_eq (sum_eq_zero fun U _ => ?_)) (add_nonneg g0 g1)
      exact mul_eq_zero_of_right _ (prob_zero _ fun X h1 => hne (h1.1.symm.trans h1.2))
    rcases cross h ha ha' haa with ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨v, hv, y, hy, hf, h1⟩
    · exact (gen fun U hU => prob_two hw h hU ha ha' t t' hu h1 h2).trans (le_add_of_nonneg_right g1)
    · exact (gen fun U hU => (prob_le _ fun _ h3 => h3.symm).trans
        (prob_two hw h hU ha' ha t' t hu h1 h2)).trans (le_add_of_nonneg_right g1)
    · by_cases h2 : (i, a, a') ∈ T
      · rw [if_pos h2]
        refine le_trans ?_ (le_add_of_nonneg_left g0)
        refine (sum_times hw hs hm hK₀ ha t (fun U X => F.tk i U X a = t ∧ F.tk i U X a' = t')
          (fun _ _ h => h.1) (by positivity : (0:ℝ) ≤ 2/w) fun U hU =>
          (prob_le _ fun _ h3 => h3.1).trans (prob_one hw h hU ha t)).trans (le_of_eq ?_)
        field_simp; ring
      · refine le_trans (le_of_eq (sum_eq_zero fun U _ => ?_)) (add_nonneg g0 g1)
        refine mul_eq_zero_of_right _ (prob_zero _ ?_)
        rintro X ⟨h3, h4⟩
        apply h2
        have h5 : F.num i U X a = d := by rw [← tk_val, h3]
        have h6 : F.num i U X a' = d' := by rw [← tk_val, h4]
        have hl : F.len i U X s(v, y) = distLabel (F.lb i U X v) (F.f₀ y) := by
          show distLabel (over F.f₀ (F.Z i) (F.lb i U X) v) (over F.f₀ (F.Z i) (F.lb i U X) y) = _
          rw [over_in hv, over_out h hy]
        have hN : (i, v) ∈ N y := mem_filter.2 ⟨mem_univ _, hv, hf⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, mem_union_left _ (mem_image.2 ⟨_, hN, rfl⟩)⟩
          change (F.lb i U X v).val = d at h5
          change F.len i U X s(v, y) = d' at h6
          rw [hl] at h6; unfold distLabel at h6; omega
        · refine mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, mem_union_right _ (mem_image.2 ⟨_, hN, rfl⟩)⟩
          change (F.lb i U X v).val = d' at h6
          change F.len i U X s(v, y) = d at h5
          rw [hl] at h5; unfold distLabel at h5; omega
  have h1 (i) : ∑ U, F.φ i U * prob (offs (Fin (m+1)) w hw)
      (fun X => t ∈ F.toks i U X ∧ t' ∈ F.toks i U X) ≤ ∑ z ∈ F.atoms i ×ˢ F.atoms i,
        (4*K*K₀/(m*w) + if (i, z) ∈ T then 2*K*K₀/m else 0) := by
    refine le_trans ?_ (sum_le_sum (key i))
    rw [sum_comm]
    refine sum_le_sum fun U _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (prob_union _ _ _ _ fun X hX => ?_) (h.nn i U)
    obtain ⟨a, ha, h2⟩ := mem_toks ht hX.1
    obtain ⟨a', ha', h3⟩ := mem_toks ht' hX.2
    exact ⟨(a, a'), mem_product.2 ⟨ha, ha'⟩, h2, h3⟩
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · have h2 (i) : ∑ _z ∈ F.atoms i ×ˢ F.atoms i, 4*K*K₀/(m*w) ≤ r^2*(4*K*K₀/(m*w)) := by
      rw [sum_const, nsmul_eq_mul, card_product]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : (F.atoms i).card ≤ r := (Nat.le_succ _).trans (h.rk i)
      rw [sq]
      exact_mod_cast Nat.mul_le_mul h3 h3
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    refine (mul_le_mul_of_nonneg_right hs.card (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  · have h2 : ∑ i, ∑ z ∈ F.atoms i ×ˢ F.atoms i, (if (i, z) ∈ T then 2*K*K₀/m else 0) ≤
        ∑ p : I × At × At, if p ∈ T then 2*K*K₀/m else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by
        split <;> positivity
    refine h2.trans ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

/-- **Pair weights are small.** -/
theorem link_le (h : F.Fit r) (hs : F.Spread K₀ K₁ K₂ K ν) (hm : 0 < m) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hν : 0 ≤ ν) {t t' : Tok m H ι} (hne : t ≠ t') :
    link F.s (F.wt hw) t t' ≤ K₁*(r^2*(4*K*K₀/w)) + 8*K*K₀*ν + K₂*(r*(2*K*K₀/m)) := by
  have g1 : 0 ≤ K₁*((r:ℝ)^2*(4*K*K₀/w)) + 8*K*K₀*ν := by positivity
  have g2 : 0 ≤ K₂*((r:ℝ)*(2*K*K₀/m)) := by positivity
  refine (link_eq hw h t t').trans ?_
  by_cases h1 : ∃ k, t = .I k
  · obtain ⟨k, rfl⟩ := h1
    exact (link_index hw h hs hm hK₀ hK k hne.symm).trans (le_add_of_nonneg_left g1)
  · by_cases h2 : ∃ k, t' = .I k
    · obtain ⟨k, rfl⟩ := h2
      refine le_trans (le_of_eq ?_) ((link_index hw h hs hm hK₀ hK k hne).trans (le_add_of_nonneg_left g1))
      simp only [and_comm]
    · push_neg at h1 h2
      exact (link_pair hw h hs hm hK₀ hK h1 h2 hne).trans (le_add_of_nonneg_right g2)

end Fam
end LargeTrees.Place

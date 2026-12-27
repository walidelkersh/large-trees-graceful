import LargeTrees.Place.Families
import LargeTrees.Place.Offsets

/-!
# Collisions and loads of a family

`Fam.loss`: a placement has a collision with small probability. `Fam.sum_E` turns sums over
collision-free placements into means, `Fam.load_le` bounds token loads by the ideal loads.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- Share of the window at `p` with step `e` that lies at `x`. -/
def win (e w p x : ℕ) : ℝ := if ∃ j < w, p + e*j = x then 1/(w:ℝ) else 0

theorem win_nn (e w p x : ℕ) : 0 ≤ win e w p x := by unfold win; split <;> positivity

/-- Few translated offsets have a small residue. -/
theorem residue_card (w p B A : ℕ) (hB : 0 < B) {e : ℕ} (he : 1 ≤ e) :
    (univ.filter fun j : Fin w => (p + e*j.val) % B ≤ A).card ≤ (e*w/B+2)*(A+1) := by
  rw [← card_range (e*w/B+2), ← card_range (A+1), ← card_product]
  refine card_le_card_of_injOn (fun j => ((p + e*j.val)/B - p/B, (p + e*j.val) % B)) (fun j hj => ?_)
    fun j _ j' _ h => ?_
  · refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hj).2)⟩)
    have h1 : (p + e*j.val)/B ≤ p/B + e*w/B + 1 := by
      have h2 := Nat.div_add_mod p B
      have h3 := Nat.div_add_mod (e*w) B
      have h4 := Nat.mod_lt p hB
      have h5 := Nat.mod_lt (e*w) hB
      have h6 := Nat.mul_lt_mul_of_pos_left j.isLt he
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB]
      have h7 : (p/B + e*w/B + 1 + 1)*B = B*(p/B) + B*(e*w/B) + 2*B := by ring
      show _ < (p/B + e*w/B + 1 + 1)*B
      omega
    show (p + e*j.val)/B - p/B < e*w/B + 2
    generalize (p + e*j.val)/B = x1 at h1 ⊢
    generalize p/B = x2 at h1 ⊢
    generalize e*w/B = x3 at h1 ⊢
    omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have h3 : p/B ≤ (p + e*j.val)/B := Nat.div_le_div_right (Nat.le_add_right _ _)
    have h4 : p/B ≤ (p + e*j'.val)/B := Nat.div_le_div_right (Nat.le_add_right _ _)
    have h5 : (p + e*j.val)/B = (p + e*j'.val)/B := by omega
    have h6 := Nat.div_add_mod (p + e*j.val) B
    have h7 := Nat.div_add_mod (p + e*j'.val) B
    rw [h5, h2] at h6
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left he (by omega))

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι}
  {i : I} {U : Fin n} {X : Fin (m+1) → Fin w} {r : ℕ}

/-- Vertices of an atom. -/
def vs : Fin (m+1) ⊕ Sym2 (Fin (m+1)) → Fin (m+1) → Prop :=
  Sum.elim (fun v u => u = v) fun a u => u ∈ a

omit [Fintype ι] [DecidableEq ι] in
theorem lb_val (h : F.Fit r) (hφ : F.φ i U ≠ 0) {v : Fin (m+1)} (hv : v ∈ F.Z i) :
    (F.lb i U X v).val = F.P i U v + F.step i*(X v).val := by
  have h1 := h.fit i U hφ v hv
  have h2 := Nat.mul_lt_mul_of_pos_left (X v).isLt (h.stp i).1
  exact Nat.mod_eq_of_lt (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem lb_off {u v : Fin (m+1)} (hv : v ≠ u) (j : Fin w) :
    F.lb i U (update X u j) v = F.lb i U X v := by
  simp only [lb, update_of_ne hv]

omit [Fintype ι] [DecidableEq ι] in
theorem over_off {u v : Fin (m+1)} (hv : v ≠ u) (j : Fin w) :
    over F.f₀ (F.Z i) (F.lb i U (update X u j)) v = over F.f₀ (F.Z i) (F.lb i U X) v := by
  unfold over; rw [lb_off hv]

omit [Fintype ι] [DecidableEq ι] in
theorem num_off {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))} {u : Fin (m+1)} (hu : ¬ vs a u) (j : Fin w) :
    F.num i U (update X u j) a = F.num i U X a := by
  rcases a with v | a
  · show (F.lb _ _ _ v).val = (F.lb _ _ _ v).val
    rw [lb_off fun h => hu h.symm]
  · induction a using Sym2.inductionOn with
    | _ p q =>
      have h1 : p ≠ u := fun h => hu (h ▸ Sym2.mem_mk_left _ _)
      have h2 : q ≠ u := fun h => hu (h ▸ Sym2.mem_mk_right _ _)
      show distLabel (over _ _ _ p) (over _ _ _ q) = distLabel (over _ _ _ p) (over _ _ _ q)
      rw [over_off h1, over_off h2]

omit [Fintype ι] [DecidableEq ι] in
theorem free_new {a : Sym2 (Fin (m+1))} (ha : a ∈ F.free i) : a ∈ F.new i := (mem_filter.1 ha).1

omit [Fintype ι] [DecidableEq ι] in
/-- A moving end takes each value at most twice. -/
theorem num_card (h : F.Fit r) (hφ : F.φ i U ≠ 0) {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ F.atoms i) {u : Fin (m+1)} (hu : u ∈ F.Z i) (hau : vs a u) (T : Finset ℕ) :
    (univ.filter fun j => F.num i U (update X u j) a ∈ T).card ≤ 2*T.card := by
  rcases a with v | a
  · obtain rfl : u = v := hau
    refine (card_le_card fun j hj => ?_).trans ((shift_card (w:=w) (F.P i U u) (h.stp i).1 T).trans (by omega))
    have h1 := (mem_filter.1 hj).2
    have h2 : F.num i U (update X u j) (.inl u) = F.P i U u + F.step i*j.val := by
      show (F.lb _ _ _ u).val = _
      rw [lb_val h hφ hu, update_self]
    rw [h2] at h1
    exact mem_filter.2 ⟨mem_univ _, h1⟩
  · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 (show u ∈ a from hau)
    have hadj := (mem_internal.1 (mem_sdiff.1 (free_new (inr_mem_disjSum.1 ha))).1).1
    have h2 (j) : F.num i U (update X u j) (.inr s(u, q)) =
        max (F.P i U u + F.step i*j.val) (over F.f₀ (F.Z i) (F.lb i U X) q).val -
          min (F.P i U u + F.step i*j.val) (over F.f₀ (F.Z i) (F.lb i U X) q).val := by
      show distLabel (over _ _ _ u) (over _ _ _ q) = _
      rw [over_off hadj.ne.symm, over_in hu]
      have h3 : (F.lb i U (update X u j) u).val = F.P i U u + F.step i*j.val := by rw [lb_val h hφ hu, update_self]
      unfold distLabel
      omega
    simp only [h2]
    have h3 : (univ.filter fun j : Fin w => max (F.P i U u + F.step i*j.val)
        (over F.f₀ (F.Z i) (F.lb i U X) q).val - min (F.P i U u + F.step i*j.val)
          (over F.f₀ (F.Z i) (F.lb i U X) q).val ∈ T) ⊆ T.biUnion fun d => univ.filter fun j : Fin w =>
        max (F.P i U u + F.step i*j.val) (over F.f₀ (F.Z i) (F.lb i U X) q).val -
          min (F.P i U u + F.step i*j.val) (over F.f₀ (F.Z i) (F.lb i U X) q).val = d := fun j hj =>
      mem_biUnion.2 ⟨_, (mem_filter.1 hj).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ fun d _ => dist_card _ _ d (h.stp i).1

omit [Fintype ι] [DecidableEq ι] in
/-- Two atoms have an end of their own, or are the label and the contact of one vertex. -/
theorem cross (h : F.Fit r) {a a' : Fin (m+1) ⊕ Sym2 (Fin (m+1))} (ha : a ∈ F.atoms i)
    (ha' : a' ∈ F.atoms i) (hne : a ≠ a') :
    (∃ u ∈ F.Z i, vs a u ∧ ¬ vs a' u) ∨ (∃ u ∈ F.Z i, vs a' u ∧ ¬ vs a u) ∨
      ∃ v ∈ F.Z i, ∃ y ∈ F.Y₀, s(v, y) ∈ F.free i ∧
        ((a = .inl v ∧ a' = .inr s(v, y)) ∨ (a = .inr s(v, y) ∧ a' = .inl v)) := by
  have hd {u} (h1 : u ∈ F.Z i) (h2 : u ∈ F.Y₀) : False := disjoint_left.1 (h.out i) h1 h2
  have mixed {v b} (hv : v ∈ F.Z i) (hb : b ∈ F.free i) : (∃ u ∈ F.Z i, u ∈ b ∧ ¬ u = v) ∨
      ∃ y ∈ F.Y₀, b = s(v, y) := by
    obtain ⟨p, hp, q, rfl, hadj, hq⟩ := new_ends (free_new hb)
    by_cases h1 : p = v
    · subst h1
      rcases hq with hq | hq
      · exact Or.inl ⟨q, hq, Sym2.mem_mk_right _ _, hadj.ne.symm⟩
      · exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl ⟨p, hp, Sym2.mem_mk_left _ _, h1⟩
  rcases a with v | b <;> rcases a' with v' | b'
  · exact Or.inl ⟨v, inl_mem_disjSum.1 ha, rfl, fun h1 => hne (congrArg _ h1)⟩
  · have hv := inl_mem_disjSum.1 ha
    have hb := inr_mem_disjSum.1 ha'
    rcases mixed hv hb with h1 | ⟨y, hy, rfl⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨v, hv, y, hy, hb, Or.inl ⟨rfl, rfl⟩⟩)
  · have hv := inl_mem_disjSum.1 ha'
    have hb := inr_mem_disjSum.1 ha
    rcases mixed hv hb with h1 | ⟨y, hy, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨v', hv, y, hy, hb, Or.inr ⟨rfl, rfl⟩⟩)
  · have hb := inr_mem_disjSum.1 ha
    have hb' := inr_mem_disjSum.1 ha'
    have hne : b ≠ b' := fun h1 => hne (congrArg _ h1)
    obtain ⟨p, hp, q, rfl, hadj, hq⟩ := new_ends (free_new hb)
    obtain ⟨p', hp', q', rfl, hadj', hq'⟩ := new_ends (free_new hb')
    by_cases h1 : p ∈ s(p', q')
    · by_cases h2 : q ∈ s(p', q')
      · exact absurd ((Sym2.mem_and_mem_iff hadj.ne).1 ⟨h1, h2⟩).symm hne
      · rcases hq with hq | hq
        · exact Or.inl ⟨q, hq, Sym2.mem_mk_right _ _, h2⟩
        · rcases Sym2.mem_iff.1 h1 with rfl | rfl
          · rcases hq' with hq' | hq'
            · refine Or.inr (Or.inl ⟨q', hq', Sym2.mem_mk_right _ _, fun h3 => ?_⟩)
              rcases Sym2.mem_iff.1 h3 with h3 | h3
              · exact hadj'.ne h3.symm
              · exact hd hq' (h3 ▸ hq)
            · exact absurd (by rw [h.one i p hp q hq q' hq' hadj hadj']) hne
          · refine Or.inr (Or.inl ⟨p', hp', Sym2.mem_mk_left _ _, fun h3 => ?_⟩)
            rcases Sym2.mem_iff.1 h3 with h3 | h3
            · exact hadj'.ne h3
            · exact hd hp' (h3 ▸ hq)
    · exact Or.inl ⟨p, hp, Sym2.mem_mk_left _ _, h1⟩

variable (hw : 0 < w)

omit [Fintype ι] [DecidableEq ι] in
/-- **Collisions are rare.** -/
theorem loss (h : F.Fit r) (hφ : F.φ i U ≠ 0) {A : ℕ} (hA : ∀ j, F.C.a j ≤ A) :
    prob (offs (Fin (m+1)) w hw) (fun X => ¬ F.Ok i U X) ≤
      (r:ℝ)^2*(2*F.C.B/w) + r*((((r*w/F.C.B+2)*(A+1) : ℕ):ℝ)/w) := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hB := F.C.B0
  have hr : ((F.atoms i).card : ℝ) ≤ r := by exact_mod_cast (Nat.le_succ _).trans (h.rk i)
  have hZ : ((F.Z i).card : ℝ) ≤ r := by
    refine le_trans ?_ hr
    unfold atoms; rw [card_disjSum]; push_cast; linarith only [(Nat.cast_nonneg (F.free i).card : (0:ℝ) ≤ _)]
  let D := (F.atoms i ×ˢ F.atoms i).filter fun z => z.1 ≠ z.2
  let W : ((Fin (m+1) ⊕ Sym2 (Fin (m+1))) × (Fin (m+1) ⊕ Sym2 (Fin (m+1)))) ⊕ Fin (m+1) →
      (Fin (m+1) → Fin w) → Prop := Sum.elim
    (fun z X => F.num i U X z.1 / F.C.B = F.num i U X z.2 / F.C.B)
    (fun v X => (F.P i U v + F.step i*(X v).val) % F.C.B ≤ A)
  refine (prob_union _ _ (D.disjSum (F.Z i)) W fun X hX => ?_).trans ?_
  · unfold Ok at hX
    rw [not_and_or] at hX
    rcases hX with hX | hX
    · push_neg at hX
      obtain ⟨a, ha, a', ha', hne, he⟩ := hX
      exact ⟨.inl (a, a'), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2 ⟨ha, ha'⟩, hne⟩), he⟩
    · push_neg at hX
      obtain ⟨v, hv, _, j, _, hj⟩ := hX
      refine ⟨.inr v, inr_mem_disjSum.2 hv, ?_⟩
      show (F.P i U v + F.step i*(X v).val) % F.C.B ≤ A
      rw [← lb_val h hφ hv]
      exact hj.trans (hA j)
  · rw [sum_disj_sum]
    refine add_le_add ?_ ?_
    · have h1 (z) (hz : z ∈ D) : prob (offs (Fin (m+1)) w hw) (W (.inl z)) ≤ 2*F.C.B/w := by
        obtain ⟨hz, hne⟩ := mem_filter.1 hz
        obtain ⟨ha, ha'⟩ := mem_product.1 hz
        have one {a a'} (ha : a ∈ F.atoms i) {u} (hu : u ∈ F.Z i) (h1 : vs a u) (h2 : ¬ vs a' u) :
            prob (offs (Fin (m+1)) w hw) (fun X => F.num i U X a / F.C.B = F.num i U X a' / F.C.B) ≤
              2*F.C.B/w := by
          refine (one_offset hw u (k:=2*F.C.B) (Q':=fun _ => True) (fun X => ?_)
            fun _ _ _ => trivial).trans ?_
          · let c := F.num i U X a' / F.C.B
            refine ⟨_, (num_card (X:=X) h hφ ha hu h1
              (Ico (c*F.C.B) (c*F.C.B + F.C.B))).trans (by rw [Nat.card_Ico]; omega), fun j h3 => ?_⟩
            rw [num_off h2] at h3
            refine mem_filter.2 ⟨mem_univ _, mem_Ico.2 ?_⟩
            have h4 := Nat.div_add_mod (F.num i U (update X u j) a) F.C.B
            have h5 := Nat.mod_lt (F.num i U (update X u j) a) hB
            rw [h3, mul_comm] at h4
            show c*F.C.B ≤ _ ∧ _ < c*F.C.B + _
            have h6 : F.num i U X a' / F.C.B * F.C.B = c*F.C.B := rfl
            omega
          · have h3 := mul_le_mul_of_nonneg_left (prob_one_le (offs (Fin (m+1)) w hw) fun _ => True)
              (by positivity : (0:ℝ) ≤ ((2*F.C.B : ℕ):ℝ)/w)
            rw [mul_one] at h3
            refine h3.trans (le_of_eq ?_)
            push_cast; rfl
        rcases cross h ha ha' hne with ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨v, hv, y, hy, hf, h1⟩
        · exact one ha hu h1 h2
        · exact (prob_le _ fun _ h3 => h3.symm).trans (one ha' hu h1 h2)
        · refine (prob_le (V:=fun _ => False) _ fun X h3 => ?_).trans ?_
          · have h4 := h.gap i U hφ X v hv y hy hf
            rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [W, Sum.elim_inl, h1, h2] at h3
            · exact h4 h3
            · exact h4 h3.symm
          · rw [prob_eq]
            simp only [if_false]
            rw [constant]; positivity
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : D.card ≤ (F.atoms i).card * (F.atoms i).card :=
        (card_filter_le _ _).trans (card_product _ _).le
      have h3 := (Nat.cast_le (α:=ℝ)).2 h2
      push_cast at h3
      have h4 := mul_le_mul hr hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [sq]; exact h3.trans h4
    · have h1 (v) (_ : v ∈ F.Z i) : prob (offs (Fin (m+1)) w hw) (W (.inr v)) ≤
          (((r*w/F.C.B+2)*(A+1) : ℕ):ℝ)/w := by
        rw [show W (.inr v) = fun X => (F.P i U v + F.step i*(X v).val) % F.C.B ≤ A from rfl,
          prob_offs hw v fun j => (F.P i U v + F.step i*j.val) % F.C.B ≤ A]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hw'.le
        refine le_trans ?_ (Nat.mul_le_mul_right (A+1) (Nat.add_le_add_right
          (Nat.div_le_div_right (Nat.mul_le_mul_right w (h.stp i).2)) 2))
        convert residue_card w (F.P i U v) F.C.B A hB (h.stp i).1
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hZ (by positivity)

variable [Fintype I]

/-- Weight of a placement. -/
def wt (F : Fam m H n w I ι) (e : F.E) : ℝ :=
  F.φ e.1.1 e.1.2.1 * (offs (Fin (m+1)) w hw).mass e.1.2.2

omit [Fintype ι] [DecidableEq ι] in
/-- Sums over collision-free placements. -/
theorem sum_E (f : I → Fin n → (Fin (m+1) → Fin w) → ℝ) :
    ∑ e : F.E, F.wt hw e * f e.1.1 e.1.2.1 e.1.2.2 = ∑ i, ∑ U, F.φ i U *
      mean (offs (Fin (m+1)) w hw) fun X => if F.Ok i U X then f i U X else 0 := by
  let q : I × Fin n × (Fin (m+1) → Fin w) → ℝ := fun e =>
    F.φ e.1 e.2.1 * (offs (Fin (m+1)) w hw).mass e.2.2 * f e.1 e.2.1 e.2.2
  have h1 : ∑ e : F.E, q e.1 = ∑ e ∈ univ.filter (fun e : I × Fin n × (Fin (m+1) → Fin w) =>
      F.φ e.1 e.2.1 ≠ 0 ∧ F.Ok e.1 e.2.1 e.2.2), q e := (sum_subtype _ (fun e => by simp) q).symm
  show ∑ e : F.E, q e.1 = _
  rw [h1, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  dsimp only [q]
  by_cases h2 : F.φ i U = 0
  · rw [if_neg fun h3 => h3.1 h2, h2, zero_mul]
  · by_cases h3 : F.Ok i U X
    · rw [if_pos ⟨h2, h3⟩, if_pos h3]; ring
    · rw [if_neg fun h4 => h3 h4.2, if_neg h3, mul_zero, mul_zero]

end Fam
end LargeTrees.Place

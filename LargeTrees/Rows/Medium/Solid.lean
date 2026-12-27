import LargeTrees.Rows.Medium.Copies

/-!
# The ordinary objects of a medium pile are solid
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {I : Finset (Md C m)} {M g W : ℝ}

omit [Fintype C] in
theorem cls_pc (c : C) : (med u).cls (pc c) = (0, decide ((u c).val % 2 = 1)) := rfl
omit [Fintype C] in
theorem cls_lb (y : Fin (m+1)) : (med u).cls (lb y) = (1, decide (y.val % 2 = 1)) := rfl
omit [Fintype C] in
theorem cls_ln (d : Fin (m+1)) : (med u).cls (ln d) = (2, decide (d.val % 2 = 1)) := rfl

theorem grp_pc (b : Bool) : (med u).grp I (0, b) = (univ.filter fun c : C => pc c ∈ I ∧ decide ((u c).val % 2 = 1) = b).image pc := by
  ext v
  simp only [Obj.grp, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, h1⟩
    rcases v with c | y | d
    · exact ⟨c, ⟨h, (Prod.ext_iff.1 h1).2⟩, rfl⟩
    · exact absurd (Prod.ext_iff.1 h1).1 (show (1 : Fin 3) ≠ 0 by decide)
    · exact absurd (Prod.ext_iff.1 h1).1 (show (2 : Fin 3) ≠ 0 by decide)
  · rintro ⟨c, ⟨h, h1⟩, rfl⟩
    exact ⟨h, by rw [cls_pc, h1]⟩

omit [Fintype C] in
theorem grp_lb (b : Bool) : (med u).grp I (1, b) = (univ.filter fun y : Fin (m+1) => (lb y : Md C m) ∈ I ∧ decide (y.val % 2 = 1) = b).image lb := by
  ext v
  simp only [Obj.grp, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, h1⟩
    rcases v with c | y | d
    · exact absurd (Prod.ext_iff.1 h1).1 (show (0 : Fin 3) ≠ 1 by decide)
    · exact ⟨y, ⟨h, (Prod.ext_iff.1 h1).2⟩, rfl⟩
    · exact absurd (Prod.ext_iff.1 h1).1 (show (2 : Fin 3) ≠ 1 by decide)
  · rintro ⟨y, ⟨h, h1⟩, rfl⟩
    exact ⟨h, by rw [cls_lb, h1]⟩

omit [Fintype C] in
theorem grp_ln (b : Bool) : (med u).grp I (2, b) = (univ.filter fun y : Fin (m+1) => (ln y : Md C m) ∈ I ∧ decide (y.val % 2 = 1) = b).image ln := by
  ext v
  simp only [Obj.grp, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, h1⟩
    rcases v with c | y | d
    · exact absurd (Prod.ext_iff.1 h1).1 (show (0 : Fin 3) ≠ 2 by decide)
    · exact absurd (Prod.ext_iff.1 h1).1 (show (1 : Fin 3) ≠ 2 by decide)
    · exact ⟨d, ⟨h, (Prod.ext_iff.1 h1).2⟩, rfl⟩
  · rintro ⟨y, ⟨h, h1⟩, rfl⟩
    exact ⟨h, by rw [cls_ln, h1]⟩

theorem same_par {a b : ℕ} {β : Bool} (ha : decide (a % 2 = 1) = β) (hb : decide (b % 2 = 1) = β) : a % 2 = b % 2 := by
  have h : (a % 2 = 1) ↔ (b % 2 = 1) := by rw [← ha] at hb; exact (decide_eq_decide.1 hb).symm
  omega

/-- Few rows through one object. -/
theorem MFull.degs (h : MFull u I M g W) {Z : Finset (Md C m × Md C m × Md C m)} (hZ : Z ⊆ rowsM u I) (s : Md C m) :
    ((∀ e ∈ Z, e.1 = s) → (Z.card : ℝ) ≤ ((m+1 : ℕ) : ℝ)) ∧ ((∀ e ∈ Z, e.2.1 = s) → (Z.card : ℝ) ≤ M) ∧
      ((∀ e ∈ Z, e.2.2 = s) → (Z.card : ℝ) ≤ 2 * M) := by
  let K : Finset C := univ.filter fun c => pc c ∈ I
  have hK (x c) (hx : rw' u x c ∈ Z) : c ∈ K := mem_filter.2 ⟨mem_univ _, (mem_rowsM.1 (hZ hx)).2 (by simp [rw', tri])⟩
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : Z.card ≤ m+1 := by
      rw [← Fintype.card_fin (m+1), ← card_univ]
      refine card_le_card_of_injOn (fun e => Sum.elim (fun _ => 0) (Sum.elim id id) e.2.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      intro e he e' he' h3
      obtain ⟨x, c, rfl⟩ := row_form (mem_rowsM.1 (hZ he)).1
      obtain ⟨x', c', rfl⟩ := row_form (mem_rowsM.1 (hZ he')).1
      have h4 : c = c' := pc_inj ((h1 _ he).trans (h1 _ he').symm)
      have h5 : x = x' := h3
      rw [h4, h5]
    exact_mod_cast h2
  · refine le_trans (Nat.cast_le.2 (?_ : Z.card ≤ K.card)) h.copies
    by_cases hs : ∃ x₀ : Fin (m+1), s = lb x₀
    · obtain ⟨x₀, rfl⟩ := hs
      refine (card_le_card (t:=K.image fun c => rw' u x₀ c) fun e he => ?_).trans card_image_le
      obtain ⟨x, c, rfl⟩ := row_form (mem_rowsM.1 (hZ he)).1
      have h4 : x = x₀ := lb_inj (h1 _ he)
      exact mem_image.2 ⟨c, hK x c he, by rw [h4]⟩
    · have : Z = ∅ := eq_empty_of_forall_not_mem fun e he => by
        obtain ⟨x, c, rfl⟩ := row_form (mem_rowsM.1 (hZ he)).1
        exact hs ⟨x, (h1 _ he).symm⟩
      rw [this]; exact Nat.zero_le _
  · have h2 : Z.card ≤ 2 * K.card := by
      by_cases hs : ∃ d : Fin (m+1), s = ln d
      · obtain ⟨d, rfl⟩ := hs
        refine (card_le_card (t:=K.image (fun c => rw' u (pl (u c) d) c) ∪ K.image fun c => rw' u (mi (u c) d) c) fun e he => ?_).trans
          ((card_union_le _ _).trans (by have := card_image_le (s:=K) (f:=fun c => rw' u (pl (u c) d) c); have := card_image_le (s:=K) (f:=fun c => rw' u (mi (u c) d) c); omega))
        obtain ⟨x, c, rfl⟩ := row_form (mem_rowsM.1 (hZ he)).1
        have h4 : dst x (u c) = d := ln_inj (h1 _ he)
        have h5 := congrArg Fin.val h4
        simp only [dst] at h5
        rcases Nat.le_total (u c).val x.val with h6 | h6
        · refine mem_union_left _ (mem_image.2 ⟨c, hK x c he, ?_⟩)
          dsimp only
          congr 1
          exact Fin.ext (by simp only [pl]; omega)
        · refine mem_union_right _ (mem_image.2 ⟨c, hK x c he, ?_⟩)
          dsimp only
          congr 1
          exact Fin.ext (by simp only [mi]; omega)
      · have : Z = ∅ := eq_empty_of_forall_not_mem fun e he => by
          obtain ⟨x, c, rfl⟩ := row_form (mem_rowsM.1 (hZ he)).1
          exact hs ⟨dst x (u c), (h1 _ he).symm⟩
        rw [this]; exact Nat.zero_le _
    have h3 : (Z.card : ℝ) ≤ 2 * K.card := by exact_mod_cast h2
    linarith only [h3, h.copies]

/-- Constant of the solid property. -/
def solC (γ B : ℝ) : ℝ := (B + 4) + B + (4 + B^2) / γ + (4 * B + B^2 * (B + 4 * ((4 + B^2) / γ))) / γ^2 + (2 + 2*B)

/-- **The solid property.** -/
theorem MFull.solid (h : MFull u I M g W) {γ B : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (hm : 1 ≤ m) (hM : M ≤ B * m) (hg : γ * m ≤ g)
    (hW : W ≤ B) (hW0 : 0 ≤ W) (hcls : ∀ j, γ * m ≤ (((med u).grp I j).card : ℝ)) :
    (med u).Solid I (rowsM u I) (γ^2) (solC γ B) m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith only [hm1]
  have hg0 : 0 < g := (by positivity : 0 < γ * m).trans_le hg
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans h.copies
  have t1 : 0 ≤ (4 + B^2) / γ := by positivity
  have t2 : 0 ≤ (4 * B + B^2 * (B + 4 * ((4 + B^2) / γ))) / γ^2 := by positivity
  have hW₂ : (2 * ((m+1 : ℕ) : ℝ) + M * W) / g ≤ (4 + B^2) / γ := by
    rw [div_le_div_iff₀ hg0 hγ]
    have h1 : M * W ≤ B * m * B := mul_le_mul hM hW hW0 (by positivity)
    calc _ ≤ ((4 + B^2) * m) * γ := mul_le_mul_of_nonneg_right (by linarith only [h1, hN]) hγ.le
      _ = (4 + B^2) * (γ * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have hS (pot : Md C m → ℝ) := Sg_nonneg (u:=u) (I:=I) pot
  refine ⟨fun e he => mem_rowsM.1 he, ?_, fun j => ?_, fun pot j => ?_, fun θ => ?_⟩
  · have h1 : I.card ≤ (univ.filter fun c : C => pc c ∈ I).card + (m+1) + (m+1) := by
      have h2 : I ⊆ ((univ.filter fun c : C => pc c ∈ I).image pc ∪ univ.image lb) ∪ univ.image ln := fun v hv => by
        rcases v with c | y | d
        · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨y, mem_univ _, rfl⟩))
        · exact mem_union_right _ (mem_image.2 ⟨d, mem_univ _, rfl⟩)
      refine (card_le_card h2).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add card_image_le ?_)) ?_))
      · exact card_image_le.trans (by simp)
      · exact card_image_le.trans (by simp)
    have h2 : (I.card : ℝ) ≤ ((univ.filter fun c : C => pc c ∈ I).card : ℝ) + ((m+1 : ℕ) : ℝ) + ((m+1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (B + 4) * m ≤ solC γ B * m := mul_le_mul_of_nonneg_right (by unfold solC; linarith only [t1, t2, hB]) hm0.le
    linarith only [h2, h3, h.copies, hM, hN]
  · refine (mul_le_mul_of_nonneg_right ?_ hm0.le).trans (hcls j)
    rw [sq]; exact mul_le_of_le_one_left hγ.le hγ1
  · have fin {c : ℝ} (hc : c ≤ solC γ B) : c * Sg u I pot ≤ solC γ B * ∑ e ∈ rowsM u I, |tot pot e| := mul_le_mul_of_nonneg_right hc (hS pot)
    obtain ⟨i, b⟩ := j
    fin_cases i
    · show ∑ s ∈ (med u).grp I (0, b), ∑ t ∈ (med u).grp I (0, b), _ ≤ _
      rw [grp_pc, sum_image pc_inj.injOn]
      simp only [sum_image (pc_inj (m:=m)).injOn]
      refine (h.copy_spread hg0 pot (fun c hc => (mem_filter.1 hc).2.1) fun c hc c' hc' => same_par (mem_filter.1 hc).2.2 (mem_filter.1 hc').2.2).trans (fin ?_)
      refine le_trans ?_ (show (4 * B + B^2 * (B + 4 * ((4 + B^2) / γ))) / γ^2 ≤ solC γ B by unfold solC; linarith only [t1, hB])
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : 2 * M * ((m+1 : ℕ) : ℝ) ≤ 4 * B * m^2 := by
        calc _ ≤ 2 * (B * m) * (2 * m) := mul_le_mul (mul_le_mul_of_nonneg_left hM zero_le_two) hN (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      have a2 : M^2 * (W + 4 * ((2 * ((m+1 : ℕ) : ℝ) + M * W) / g)) ≤ (B * m)^2 * (B + 4 * ((4 + B^2) / γ)) :=
        mul_le_mul (pow_le_pow_left₀ hM0 hM 2) (by linarith only [hW, hW₂]) (by positivity) (by positivity)
      have a3 : (γ * m)^2 ≤ g^2 := pow_le_pow_left₀ (by positivity) hg 2
      calc _ ≤ ((4 * B + B^2 * (B + 4 * ((4 + B^2) / γ))) * m^2) * γ^2 := mul_le_mul_of_nonneg_right (by linarith only [a1, a2]) (by positivity)
        _ = (4 * B + B^2 * (B + 4 * ((4 + B^2) / γ))) * (γ * m)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a3 (by positivity)
    · show ∑ s ∈ (med u).grp I (1, b), ∑ t ∈ (med u).grp I (1, b), _ ≤ _
      rw [grp_lb, sum_image lb_inj.injOn]
      simp only [sum_image (lb_inj (C:=C) (m:=m)).injOn]
      exact (h.lab pot _ (fun c hc => (mem_filter.1 hc).2.1) fun c hc c' hc' => same_par (mem_filter.1 hc).2.2 (mem_filter.1 hc').2.2).trans
        (fin (by unfold solC; linarith only [t1, t2, hB, hW]))
    · show ∑ s ∈ (med u).grp I (2, b), ∑ t ∈ (med u).grp I (2, b), _ ≤ _
      rw [grp_ln, sum_image ln_inj.injOn]
      simp only [sum_image (ln_inj (C:=C) (m:=m)).injOn]
      exact (h.len_spread hg0 pot (fun c hc => (mem_filter.1 hc).2.1) fun c hc c' hc' => same_par (mem_filter.1 hc).2.2 (mem_filter.1 hc').2.2).trans
        (fin (hW₂.trans (by unfold solC; linarith only [t2, hB])))
  · have d1 : ((m+1 : ℕ) : ℝ) ≤ solC γ B * m := hN.trans (mul_le_mul_of_nonneg_right (by unfold solC; linarith only [t1, t2, hB]) hm0.le)
    have d2 : 2 * M ≤ solC γ B * m := by
      have h1 : (2 * B) * m ≤ solC γ B * m := mul_le_mul_of_nonneg_right (by unfold solC; linarith only [t1, t2, hB]) hm0.le
      linarith only [h1, hM]
    let Z := (rowsM u I).filter fun e => (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2
    have hZ : Z ⊆ rowsM u I := filter_subset _ _
    refine ⟨Z, hZ, fun e he => ?_, ?_, fun s Z' hZ' h1 => ((h.degs (hZ'.trans hZ) s).1 h1).trans d1,
      fun s Z' hZ' h1 => ((h.degs (hZ'.trans hZ) s).2.1 h1).trans (by linarith only [d2, hM0]), fun s Z' hZ' h1 => ((h.degs (hZ'.trans hZ) s).2.2 h1).trans d2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 he
      have h5 := (mem_rowsM.1 h1).2
      exact ⟨mem_filter.2 ⟨h5 (by simp [tri]), h2⟩, mem_filter.2 ⟨h5 (by simp [tri]), h3⟩, mem_filter.2 ⟨h5 (by simp [tri]), h4⟩⟩
    · let K : Finset C := univ.filter fun c => pc c ∈ I ∧ decide ((u c).val % 2 = 1) = θ.1
      have hK : γ * m ≤ (K.card : ℝ) := by
        have h1 := hcls (0, θ.1)
        rw [grp_pc, card_image_of_injective _ pc_inj] at h1
        exact h1
      let β : ℕ := if θ.2 then 1 else 0
      have hβ : β < 2 := by dsimp only [β]; split <;> norm_num
      let L (c : C) : Finset (Fin (m+1)) := univ.filter fun y => lb y ∈ I ∧ ln (dst y (u c)) ∈ I ∧ y.val % 2 = β
      have h2 : (K.sigma L).card ≤ Z.card := by
        refine card_le_card_of_injOn (fun z => rw' u z.2 z.1) (fun z hz => ?_) fun z _ z' _ hzz => ?_
        · obtain ⟨z1, z2⟩ := mem_sigma.1 (mem_coe.1 hz)
          obtain ⟨-, a1, a2⟩ := mem_filter.1 z1
          obtain ⟨-, b1, b2, b3⟩ := mem_filter.1 z2
          refine mem_coe.2 (mem_filter.2 ⟨rw'_mem a1 b1 b2, Prod.ext rfl a2, ?_, ?_⟩)
          · refine Prod.ext rfl ?_
            show decide (z.2.val % 2 = 1) = θ.2
            rw [b3]; dsimp only [β]; cases θ.2 <;> simp
          · refine Prod.ext rfl ?_
            show decide ((dst z.2 (u z.1)).val % 2 = 1) = xor θ.1 θ.2
            have h3 : (dst z.2 (u z.1)).val % 2 = ((u z.1).val + z.2.val) % 2 := by simp only [dst]; omega
            rw [h3, ← a2]
            dsimp only [β] at b3
            rcases Nat.mod_two_eq_zero_or_one (u z.1).val with h4 | h4 <;> cases hθ : θ.2 <;> simp only [hθ] at b3 <;>
              simp [h4, Nat.add_mod] <;> simp_all
        · have h3 : z.1 = z'.1 := pc_inj (Prod.ext_iff.1 hzz).1
          have h4 : z.2 = z'.2 := lb_inj (Prod.ext_iff.1 (Prod.ext_iff.1 hzz).2).1
          obtain ⟨a, b⟩ := z
          obtain ⟨a', b'⟩ := z'
          dsimp only at h3 h4
          subst h3 h4
          rfl
      have h3 : (K.card : ℝ) * g ≤ ((K.sigma L).card : ℝ) := by
        rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun c hc => h.cop c (mem_filter.1 hc).2.1 β hβ
      calc γ^2 * (m:ℝ)^2 = (γ * m) * (γ * m) := by ring
        _ ≤ K.card * g := mul_le_mul hK hg (by positivity) (Nat.cast_nonneg _)
        _ ≤ _ := h3.trans (Nat.cast_le.2 h2)

end LargeTrees.Rows

import LargeTrees.Rows.Medium.FractionalTiling
import LargeTrees.Rows.Medium.LoadsAfterEdits
import LargeTrees.Rows.Medium.ThreeSubsets

/-!
# Lists of rows from counts of copies

`MList`: many copies of a set `H` have a prescribed neighbour in `X`. All lists needed for the tiling of a medium pile follow.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J l : ℕ} {u : C → Fin (m+1)} {H : Finset C} {X : Finset (Nm m)} {c : ℝ}

/-- Long lists of copies in `H` for the objects of `As`, and of lengths at every position. -/
structure MList (u : C → Fin (m+1)) (J : ℕ) (H : Finset C) (c : ℝ) (As X : Finset (Nm m)) : Prop where
  par : ∀ b < 2, c * m ≤ ((H.filter fun a => (u a).val % 2 = b).card : ℝ)
  lab : ∀ y, ((1 : Fin 3), y) ∈ As → c * m ≤ ((H.filter fun a => 5 * (dst y (u a)).val ≤ 2 * m ∧ ((2 : Fin 3), dst y (u a)) ∈ X).card : ℝ)
  two : ∀ d d' : Fin (m+1), 10 * d.val ≤ 9 * m → 10 * d'.val ≤ 9 * m → ((2 : Fin 3), d) ∈ As → ((2 : Fin 3), d') ∈ As → c * m ≤ ((H.filter fun a =>
    ((u a).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u a) d) ∈ X) ∧ (u a).val + d'.val ≤ m ∧ ((1 : Fin 3), pl (u a) d') ∈ X).card : ℝ)
  far : ∀ d : Fin (m+1), d.val + J ≤ m → ((2 : Fin 3), d) ∈ As → c * ((m - d.val : ℕ) : ℝ) ≤ ((H.filter fun a =>
    (u a).val + d.val ≤ m ∧ Dp (u a) d ∧ ((1 : Fin 3), pl (u a) d) ∈ X).card : ℝ)
  mid : ∀ d d₂ : Fin (m+1), 5 * d.val ≤ m → 5 * d₂.val ≤ 2 * m → ((2 : Fin 3), d) ∈ As → ((2 : Fin 3), d₂) ∈ As → c * m ≤ ((H.filter fun a => (9 * m ≤ 20 * (u a).val ∧ 20 * (u a).val ≤ 11 * m) ∧
    ((1 : Fin 3), pl (u a) d) ∈ X ∧ ((1 : Fin 3), mi (u a) d₂) ∈ X).card : ℝ)
  dl : ∀ a : Fin (m+1), 1 ≤ a.val → ∀ b < 2, c * m ≤ (((wd m).filter fun d =>
    ((2 : Fin 3), d) ∈ X ∧ ((1 : Fin 3), xo a d) ∈ X ∧ d.val % 2 = b).card : ℝ)

theorem Eo_pc (a : C) : pc a ∈ Eo (ME X : Finset (Md C m)) := mem_filter.2 ⟨ME_pc a, fun _ h => absurd h pc_ne_ln⟩
theorem Eo_lb {y : Fin (m+1)} : (lb y : Md C m) ∈ Eo (ME X) ↔ ((1 : Fin 3), y) ∈ X :=
  ⟨fun h => ME_lb.1 (mem_filter.1 h).1, fun h => mem_filter.2 ⟨ME_lb.2 h, fun _ h => absurd h lb_ne_ln⟩⟩
theorem Eo_ln {d : Fin (m+1)} : (ln d : Md C m) ∈ Eo (ME X) ↔ ((2 : Fin 3), d) ∈ X ∧ 10 * d.val ≤ 9 * m :=
  ⟨fun h => ⟨ME_ln.1 (mem_filter.1 h).1, (mem_filter.1 h).2 d rfl⟩, fun h => mem_filter.2 ⟨ME_ln.2 h.1, fun _ h1 => ln_inj h1 ▸ h.2⟩⟩
theorem Es_pc (a : C) : pc a ∈ Es (ME X : Finset (Md C m)) := mem_filter.2 ⟨ME_pc a, fun _ h => absurd h pc_ne_ln⟩
theorem Es_lb {y : Fin (m+1)} : (lb y : Md C m) ∈ Es (ME X) ↔ ((1 : Fin 3), y) ∈ X :=
  ⟨fun h => ME_lb.1 (mem_filter.1 h).1, fun h => mem_filter.2 ⟨ME_lb.2 h, fun _ h => absurd h lb_ne_ln⟩⟩
theorem Es_ln {d : Fin (m+1)} : (ln d : Md C m) ∈ Es (ME X) ↔ ((2 : Fin 3), d) ∈ X ∧ 5 * d.val ≤ 2 * m :=
  ⟨fun h => ⟨ME_ln.1 (mem_filter.1 h).1, (mem_filter.1 h).2 d rfl⟩, fun h => mem_filter.2 ⟨ME_ln.2 h.1, fun _ h1 => ln_inj h1 ▸ h.2⟩⟩

theorem dst_xo (a : Fin (m+1)) {d : Fin (m+1)} (hd : d ∈ wd m) : dst (xo a d) a = d := by
  have h := xo_spec a hd
  exact Fin.ext (by simp only [dst]; omega)
theorem xo_par (a : Fin (m+1)) {d : Fin (m+1)} (hd : d ∈ wd m) : (xo a d).val % 2 = (a.val + d.val) % 2 := by
  have h := xo_spec a hd
  omega
theorem dst_pl' {a d : Fin (m+1)} (h : a.val + d.val ≤ m) : dst (pl a d) a = d := Fin.ext (by simp only [dst, pl]; omega)

omit [Fintype C] in
theorem tri_rw {x : Fin (m+1)} {a : C} {z : Md C m} : z ∈ tri (rw' u x a) ↔ z = pc a ∨ z = lb x ∨ z = ln (dst x (u a)) := by simp [tri, rw']

/-- Rows through one object. -/
theorem MList.rows {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (hln : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m) (hA : X ⊆ As)
    {s : Md C m} (hs : s ∈ ME X) : ∃ F : Finset (Md C m × Md C m × Md C m), (∀ e ∈ F, (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
      (∀ z ∈ tri e, z ≠ s → z ∈ Es (ME X)) ∧ ∀ d a, s = ln d → e.1 = pc a → Dp (u a) d) ∧
      ((∀ d, s ≠ ln d) → c * m ≤ F.card) ∧ ∀ d, s = ln d → c * ((m - d.val : ℕ) : ℝ) ≤ F.card := by
  rcases s with a | y | d
  · change pc a ∈ _ at hs
    refine ⟨((wd m).filter fun d => ((2 : Fin 3), d) ∈ X ∧ ((1 : Fin 3), xo (u a) d) ∈ X ∧ d.val % 2 = 0).image fun d => rw' u (xo (u a) d) a, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨d, hd, rfl⟩ := mem_image.1 he
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 hd
      refine ⟨rw'_row _ _, tri_rw.2 (.inl rfl), fun z hz hzs => ?_, fun d' a' h4 => absurd h4 pc_ne_ln⟩
      rcases tri_rw.1 hz with rfl | rfl | rfl
      · exact absurd rfl hzs
      · exact Es_lb.2 h3
      · rw [dst_xo _ h1]; exact Es_ln.2 ⟨h2, by have := (mem_filter.1 h1).2; omega⟩
    · intro _
      rw [card_image_of_injOn fun d hd d' hd' he => ?_]
      · exact h.dl (u a) (hp a) 0 two_pos
      · have h1 := (mem_filter.1 (mem_coe.1 hd)).1
        have h2 := (mem_filter.1 (mem_coe.1 hd')).1
        exact xo_inj (u a) h1 h2 (lb_inj (congrArg (fun e : Md C m × Md C m × Md C m => e.2.1) he))
    · exact fun d hd => absurd hd pc_ne_ln
  · change lb y ∈ _ at hs
    refine ⟨(H.filter fun a => 5 * (dst y (u a)).val ≤ 2 * m ∧ ((2 : Fin 3), dst y (u a)) ∈ X).image fun a => rw' u y a, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      obtain ⟨-, h2, h3⟩ := mem_filter.1 ha
      refine ⟨rw'_row _ _, tri_rw.2 (.inr (.inl rfl)), fun z hz hzs => ?_, fun d' a' h4 => absurd h4 lb_ne_ln⟩
      rcases tri_rw.1 hz with rfl | rfl | rfl
      · exact Es_pc a
      · exact absurd rfl hzs
      · exact Es_ln.2 ⟨h3, h2⟩
    · intro _
      rw [card_image_of_injective _ fun a a' he => pc_inj (congrArg (fun e : Md C m × Md C m × Md C m => e.1) he)]
      exact h.lab y (hA (ME_lb.1 hs))
    · exact fun d hd => absurd hd lb_ne_ln
  · change ln d ∈ _ at hs
    refine ⟨(H.filter fun a => (u a).val + d.val ≤ m ∧ Dp (u a) d ∧ ((1 : Fin 3), pl (u a) d) ∈ X).image fun a => rw' u (pl (u a) d) a, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      obtain ⟨-, h2, h3, h4⟩ := mem_filter.1 ha
      refine ⟨rw'_row _ _, tri_rw.2 (.inr (.inr (by rw [dst_pl' h2]; rfl))), fun z hz hzs => ?_, fun d' a' h5 h6 => ?_⟩
      · rcases tri_rw.1 hz with rfl | rfl | rfl
        · exact Es_pc a
        · exact Es_lb.2 h4
        · rw [dst_pl' h2] at hzs; exact absurd rfl hzs
      · rw [← ln_inj h5, ← pc_inj h6]; exact h3
    · exact fun h1 => absurd rfl (h1 d)
    · intro d' hd'
      rw [← ln_inj hd', card_image_of_injective _ fun a a' he => pc_inj (congrArg (fun e : Md C m × Md C m × Md C m => e.1) he)]
      exact h.far d (hln d (ME_ln.1 hs)) (hA (ME_ln.1 hs))

/-- Classes. -/
theorem MList.classes {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (hc : 0 < c * m) (j : Cls) :
    c * m ≤ (((med u).grp (Es (ME X)) j).card : ℝ) := by
  obtain ⟨a₀, -⟩ : (H.filter fun a => (u a).val % 2 = 0).Nonempty := card_pos.1 (Nat.cast_pos.1 (hc.trans_le (h.par 0 two_pos)))
  obtain ⟨i, b⟩ := j
  obtain ⟨n, hn, hb⟩ : ∃ n < 2, ∀ x : ℕ, x % 2 = n → decide (x % 2 = 1) = b := by
    cases b
    · exact ⟨0, by norm_num, fun x hx => by simp [hx]⟩
    · exact ⟨1, by norm_num, fun x hx => by simp [hx]⟩
  fin_cases i
  · refine (h.par n hn).trans (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn pc (fun a ha => mem_coe.2 (mem_filter.2 ⟨Es_pc a, ?_⟩)) fun a _ a' _ he => pc_inj he
    rw [cls_pc, hb _ (mem_filter.1 (mem_coe.1 ha)).2]; rfl
  · refine (h.dl (u a₀) (hp a₀) ((n + (u a₀).val) % 2) (Nat.mod_lt _ two_pos)).trans (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn (fun d => lb (xo (u a₀) d)) (fun d hd => mem_coe.2 (mem_filter.2 ?_)) fun d hd d' hd' he =>
      xo_inj (u a₀) (mem_filter.1 (mem_coe.1 hd)).1 (mem_filter.1 (mem_coe.1 hd')).1 (lb_inj he)
    obtain ⟨h1, -, h2, h3⟩ := mem_filter.1 (mem_coe.1 hd)
    refine ⟨Es_lb.2 h2, ?_⟩
    have h4 := xo_par (u a₀) h1
    rw [cls_lb, hb _ (by omega)]; rfl
  · refine (h.dl (u a₀) (hp a₀) n hn).trans (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn ln (fun d hd => mem_coe.2 (mem_filter.2 ?_)) fun d hd d' hd' he => ln_inj he
    obtain ⟨h1, h2, -, h3⟩ := mem_filter.1 (mem_coe.1 hd)
    refine ⟨Es_ln.2 ⟨h2, by have := (mem_filter.1 h1).2; omega⟩, ?_⟩
    rw [cls_ln, hb _ h3]; rfl

/-- Labels at a copy. -/
theorem MList.cop {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (a : C) {b : ℕ} (hb : b < 2) :
    c * m ≤ ((univ.filter fun y : Fin (m+1) => lb y ∈ Eo (ME X : Finset (Md C m)) ∧ ln (dst y (u a)) ∈ Eo (ME X : Finset (Md C m)) ∧ y.val % 2 = b).card : ℝ) := by
  refine (h.dl (u a) (hp a) ((b + (u a).val) % 2) (Nat.mod_lt _ two_pos)).trans (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn (xo (u a)) (fun d hd => mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)) fun d hd d' hd' he =>
    xo_inj (u a) (mem_filter.1 (mem_coe.1 hd)).1 (mem_filter.1 (mem_coe.1 hd')).1 he
  obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hd)
  have h5 := xo_par (u a) h1
  have h6 := (mem_filter.1 h1).2
  exact ⟨Eo_lb.2 h3, by rw [dst_xo _ h1]; exact Eo_ln.2 ⟨h2, by omega⟩, by omega⟩

/-- Typed rows. -/
theorem MList.types {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (hc : 0 ≤ c) (ty : Bool × Bool) :
    c^2 * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Es (ME X) ∧
      (med u).cls e.1 = entry ty 0 ∧ (med u).cls e.2.1 = entry ty 1 ∧ (med u).cls e.2.2 = entry ty 2).card : ℝ) := by
  let n (b : Bool) : ℕ := if b then 1 else 0
  have hn (b) : n b < 2 := by cases b <;> simp [n]
  have hb (b : Bool) (x : ℕ) (hx : x % 2 = n b) : decide (x % 2 = 1) = b := by cases b <;> simp [n] at hx <;> simp [hx]
  let F : Finset (C × Fin (m+1)) := (H.filter fun a => (u a).val % 2 = n ty.1).sigma (fun a => (wd m).filter fun d =>
    ((2 : Fin 3), d) ∈ X ∧ ((1 : Fin 3), xo (u a) d) ∈ X ∧ d.val % 2 = n (xor ty.1 ty.2)) |>.map (Equiv.sigmaEquivProd C (Fin (m+1))).toEmbedding
  have hF : ((F.card : ℕ) : ℝ) = ∑ a ∈ H.filter fun a => (u a).val % 2 = n ty.1, (((wd m).filter fun d =>
      ((2 : Fin 3), d) ∈ X ∧ ((1 : Fin 3), xo (u a) d) ∈ X ∧ d.val % 2 = n (xor ty.1 ty.2)).card : ℝ) := by
    rw [card_map, card_sigma, Nat.cast_sum]
  have hcm : 0 ≤ c * m := mul_nonneg hc (Nat.cast_nonneg _)
  have h1 : c^2 * (m:ℝ)^2 ≤ F.card := by
    rw [hF]
    calc c^2 * (m:ℝ)^2 = (c*m) * (c*m) := by ring
      _ ≤ ((H.filter fun a => (u a).val % 2 = n ty.1).card : ℝ) * (c*m) := mul_le_mul_of_nonneg_right (h.par _ (hn _)) hcm
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun a _ => h.dl (u a) (hp a) _ (hn _)
  refine h1.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun z => rw' u (xo (u z.1) z.2) z.1) (fun z hz => ?_) fun z hz z' hz' he => ?_))
  all_goals
    have hmem {z : C × Fin (m+1)} (hz : z ∈ (F : Set _)) : (u z.1).val % 2 = n ty.1 ∧ z.2 ∈ wd m ∧ ((2 : Fin 3), z.2) ∈ X ∧
        ((1 : Fin 3), xo (u z.1) z.2) ∈ X ∧ z.2.val % 2 = n (xor ty.1 ty.2) := by
      obtain ⟨⟨a, d⟩, h2, rfl⟩ := mem_map.1 (mem_coe.1 hz)
      obtain ⟨h3, h4⟩ := mem_sigma.1 h2
      exact ⟨(mem_filter.1 h3).2, mem_filter.1 h4⟩
  · obtain ⟨h2, h3, h4, h5, h6⟩ := hmem hz
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, rw'_row _ _, fun v hv => ?_, ?_, ?_, ?_⟩)
    · rcases tri_rw.1 hv with rfl | rfl | rfl
      · exact Es_pc _
      · exact Es_lb.2 h5
      · rw [dst_xo _ h3]; exact Es_ln.2 ⟨h4, by have := (mem_filter.1 h3).2; omega⟩
    · show (med u).cls (pc z.1) = _
      rw [cls_pc, hb _ _ h2]; rfl
    · show (med u).cls (lb (xo (u z.1) z.2)) = _
      have h7 := xo_par (u z.1) h3
      have h8 : (xo (u z.1) z.2).val % 2 = n ty.2 := by
        rw [h7, Nat.add_mod, h2, h6]
        obtain ⟨b1, b2⟩ := ty
        cases b1 <;> cases b2 <;> simp [n]
      rw [cls_lb, hb _ _ h8]; rfl
    · show (med u).cls (ln (dst (xo (u z.1) z.2) (u z.1))) = _
      rw [dst_xo _ h3, cls_ln, hb _ _ h6]; rfl
  · have h2 : z.1 = z'.1 := pc_inj (congrArg (fun e : Md C m × Md C m × Md C m => e.1) he)
    have h3 := lb_inj (congrArg (fun e : Md C m × Md C m × Md C m => e.2.1) he)
    rw [h2] at h3
    exact Prod.ext h2 (xo_inj _ (hmem hz).2.1 (hmem hz').2.1 h3)

/-- **Long lists.** -/
theorem MList.long {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (hln : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m) (hA : X ⊆ As) (hm : 1 ≤ m)
    (hc : 0 < c) {ξ t g : ℝ} (hJ : ξ * m ≤ J) (hξ : ξ ≤ 1) (ht : 0 ≤ t) {θ : C → ℝ} {G : ℕ → Finset C} (hθ : ∀ a, 0 ≤ θ a)
    (hH : ∀ a ∈ H, a ∈ G (2*l) ∧ t / m ≤ θ a) (g1 : g ≤ c * ξ) (g2 : g ≤ c * t) (g3 : g ≤ c^2) : LongLists u θ G l (ME X) g := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hcξ : g * m ≤ c * m := mul_le_mul_of_nonneg_right (g1.trans (mul_le_of_le_one_right hc.le hξ)) hm0.le
  refine ⟨fun a b ⟨a', ha'⟩ => ?_, fun d d₂ hd hd₂ hw hw₂ => ?_, fun s hs => ?_, fun ty => ?_, fun j => hcξ.trans (h.classes hp (by positivity) j)⟩
  · refine hcξ.trans ((h.dl a (ha' ▸ hp a') b.val b.2).trans (Nat.cast_le.2 (card_le_card fun d hd => ?_)))
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hd
    have h5 := (mem_filter.1 h1).2
    exact mem_filter.2 ⟨h1, Eo_ln.2 ⟨h2, by omega⟩, Eo_lb.2 h3, h4⟩
  · have h1 := h.mid d d₂ hd hd₂ (hA (ME_ln.1 hw)) (hA (ME_ln.1 hw₂))
    refine g2.trans ?_
    calc c * t = c * m * (t/m) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        refine (card_nsmul_le_sum _ _ _ fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => ?_)
        · obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 ha
          rw [if_pos ⟨Eo_lb.2 h4, Eo_lb.2 h5⟩, vt, if_pos ⟨(hH a h2).1, h3⟩]
          exact (hH a h2).2
        · split; exact vt_nonneg hθ a; exact le_rfl
  · obtain ⟨F, h1, h2, h3⟩ := h.rows hp hln hA hs
    refine le_trans (b:=(F.card : ℝ)) ?_ (Nat.cast_le.2 (card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (h1 e he).1, (h1 e he).2.1, (h1 e he).2.2.1⟩))
    by_cases h4 : ∃ d, s = ln d
    · obtain ⟨d, rfl⟩ := h4
      refine le_trans ?_ (h3 d rfl)
      have h5 := hln d (ME_ln.1 hs)
      have h6 : (J:ℝ) ≤ ((m - d.val : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      calc g * m ≤ c * ξ * m := mul_le_mul_of_nonneg_right g1 hm0.le
        _ = c * (ξ * m) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hJ.trans h6) hc.le
    · push_neg at h4
      exact hcξ.trans (h2 h4)
  · exact (mul_le_mul_of_nonneg_right g3 (sq_nonneg _)).trans (h.types hp hc.le ty)

/-- Lists for the fractional tiling. -/
theorem MList.fit {As : Finset (Nm m)} (h : MList u J H c As X) (hp : ∀ a, 1 ≤ (u a).val) (hln : ∀ d : Fin (m+1), ((2 : Fin 3), d) ∈ X → d.val + J ≤ m) (hA : X ⊆ As) (hm : 1 ≤ m)
    (hc : 0 < c) {γ : ℝ} (hγ : 20 * γ ≤ c) :
    (∀ s ∈ Eo (ME X), 2 * γ * m ≤ ((Ls u (Eo (ME X)) s).card : ℝ)) ∧
    (∀ d, ln d ∈ (ME X : Finset (Md C m)) → ln d ∉ Eo (ME X : Finset (Md C m)) → 2 * γ * ((m - d.val : ℕ) : ℝ) ≤ ((Ls u (Eo (ME X)) (ln d)).card : ℝ)) ∧
    (∀ d d' : Fin (m+1), ln d ∈ Eo (ME X : Finset (Md C m)) → ln d' ∈ Eo (ME X : Finset (Md C m)) → 2 * γ * m ≤ ((univ.filter fun a : C => pc a ∈ Eo (ME X) ∧
      ((u a).val + d.val ≤ m ∧ lb (pl (u a) d) ∈ Eo (ME X : Finset (Md C m))) ∧ (u a).val + d'.val ≤ m ∧ lb (pl (u a) d') ∈ Eo (ME X : Finset (Md C m))).card : ℝ)) ∧
    (∀ a : C, ∀ b : ℕ, b < 2 → 2 * γ * m ≤ ((univ.filter fun y : Fin (m+1) => lb y ∈ Eo (ME X : Finset (Md C m)) ∧ ln (dst y (u a)) ∈ Eo (ME X : Finset (Md C m)) ∧ y.val % 2 = b).card : ℝ)) ∧
    ∀ j, 2 * γ * m ≤ (((med u).grp (Eo (ME X)) j).card : ℝ) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hc2 : 2 * γ ≤ c := by linarith only [hγ, hc]
  have hcm : 2 * γ * m ≤ c * m := mul_le_mul_of_nonneg_right hc2 hm0.le
  have hsub {s : Md C m} (hs : s ∈ ME X) : ∃ n : ℝ, n ≤ ((Ls u (Eo (ME X)) s).card : ℝ) ∧ ((∀ d, s ≠ ln d) → c * m ≤ n) ∧ ∀ d, s = ln d → c * ((m - d.val : ℕ) : ℝ) ≤ n := by
    obtain ⟨F, h1, h2, h3⟩ := h.rows hp hln hA hs
    exact ⟨F.card, Nat.cast_le.2 (card_le_card fun e he => mem_Ls.2 ⟨(h1 e he).1, (h1 e he).2.1, fun z hz hzs => Es_sub _ ((h1 e he).2.2.1 z hz hzs),
      fun d a _ h4 h5 => (h1 e he).2.2.2 d a h4 h5⟩), h2, h3⟩
  refine ⟨fun s hs => ?_, fun d hd _ => ?_, fun d d' hd hd' => ?_, fun a b hb => hcm.trans (h.cop hp a hb), fun j => ?_⟩
  · obtain ⟨n, h1, h2, h3⟩ := hsub (Eo_sub _ hs)
    refine le_trans ?_ h1
    by_cases h4 : ∃ d, s = ln d
    · obtain ⟨d, rfl⟩ := h4
      refine le_trans ?_ (h3 d rfl)
      have h5 := (Eo_ln.1 hs).2
      have h6 : (m:ℝ) ≤ 10 * ((m - d.val : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 10 * (m - d.val) by omega)
      have h7 := mul_le_mul_of_nonneg_right hγ hm0.le
      have h8 := mul_le_mul_of_nonneg_left h6 hc.le
      linarith only [h7, h8]
    · push_neg at h4
      exact hcm.trans (h2 h4)
  · obtain ⟨n, h1, -, h3⟩ := hsub hd
    exact (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)).trans ((h3 d rfl).trans h1)
  · refine hcm.trans ((h.two d d' (Eo_ln.1 hd).2 (Eo_ln.1 hd').2 (hA (Eo_ln.1 hd).1) (hA (Eo_ln.1 hd').1)).trans (Nat.cast_le.2 (card_le_card fun a ha => ?_)))
    obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_univ _, Eo_pc a, ⟨h1, Eo_lb.2 h2⟩, h3, Eo_lb.2 h4⟩
  · refine hcm.trans ((h.classes hp (by positivity) j).trans (Nat.cast_le.2 (card_le_card fun s hs => ?_)))
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨Es_sub _ h1, h2⟩

end LargeTrees.Rows

import LargeTrees.LongChains.Hubs.BundledSlots
import LargeTrees.LongChains.Hubs.MainRowLoads
import LargeTrees.LongChains.Hubs.NewLabelCollisions

/-!
# Class 4: the main rows as a family with hubs

`rowFamX`: rows as a family for any trials. `HGeo`: what the collision count needs from the hub labels and the ties. `HShp`: shape of a family with bundles. **`main_hub`**: the main rows with links to small hubs and bundles for the big hubs are a tame family
with `HBun`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H : ℕ} {J₀ E₀ St : Type} [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {qs L : ℕ}

/-- **Rows as a family**, for any trials. -/
def rowFamX (X₀ : Finset (Fin 4 × Fin H)) (av : Fin 4 × Fin H → (I → A) → Prop) (tx : Fin 4 × Fin H → Finset I) (px : Fin 4 × Fin H → ℝ) {n r : ℕ} {c p₀ b : ℝ} (R : Type) [Fintype R] (D : R → RowD J₀ E₀ St) (hL : 0 < L) (C : R → Law (J₀ → Fin H)) (Y : Law (SV qs L → Fin H))
    (cls : R → Fin n) (W : Fin n → Fin 4 × Fin H → Prop) (hR : (Fintype.card R : ℝ) ≤ r*b) (hX : (X₀.card : ℝ) ≤ r*b)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV qs L) + (Fintype.card (SL qs L) + 1))) ≤ r)
    (p0 : ∀ z ∈ X₀, p₀ ≤ px z) (p1 : ∀ z ∈ X₀, px z ≤ 1) (dep : ∀ z ∈ X₀, Depends (tx z) fun ω => ch (av z ω)) (mn : ∀ z ∈ X₀, mean (product P) (fun ω => ch (av z ω)) = px z) (txc : ∀ z ∈ X₀, (tx z).card ≤ r) (few : ∀ t, (X₀.filter fun z => t ∈ tx z).card ≤ r)
    (hne : ∀ ρ e i j σ τ, (D ρ).ed e = some ((i, σ), (j, τ)) → i ≠ j)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (D ρ).ed e = some ((i, σ), (j, τ)) → (D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (spr : ∀ ρ, Spread c (c/b) (rowL (St := St) (C ρ) Y)) (sup : ∀ ρ s, pr (rowL (C ρ) Y) (fun ω => ∃ x ∉ X₀, ((D ρ).f hL s).slot ω = some x) ≤ c/b)
    (cap : ∀ z ∈ X₀, ∑ ρ, ∑ s, pr (rowL (C ρ) Y) (fun ω => ((D ρ).f hL s).slot ω = some z) ≤ px z) : Fam P H n r c p₀ b where
  R := R
  J := J₀ ⊕ (St × SV qs L)
  Req := RowQ E₀ J₀ St qs L
  fR := inferInstance
  fJ := inferInstance
  dJ := inferInstance
  fQ := inferInstance
  f ρ := (D ρ).f hL
  p ρ := rowL (C ρ) Y
  cls := cls
  W := W
  X₀ := X₀
  av := av
  tx := tx
  px := px
  cR := hR
  cX := hX
  cQ := by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] using hQ
  p0 := p0
  p1 := p1
  dep := dep
  mn := mn
  txc := txc
  few := few
  ind ρ := (D ρ).indep hL (hne ρ) (hinj ρ)
  spr := spr
  sup := sup
  cap := cap
end

/-- Hub labels, ties and coins for the collision count. The number of ties per site is free here; see `LinkLab`. -/
structure HGeo {H Kh : ℕ} (M T : ℕ) (eHub : Fin Kh → ℤ) (g cz : Fin H → Option (Fin H)) (Nc : ℕ) (supOf : Fin H → ℤ) (θ₁ G : ℕ) : Prop where
  th : H + 4*T + 10 ≤ 2*θ₁
  c6 : 6 ≤ Nc
  cn : ∀ y b, cz y = some b → ldep H b ≤ ldep H y + Nc ∧ ldep H y ≤ ldep H b + Nc
  cT : ∀ y b, cz y = some b → T ≤ y.1 ∧ y.1 < T + M
  gt : θ₁ + G + T < H
  g1 : G ≤ θ₁
  tie : ∀ d d' y, g d = some y → g d' = some y → d = d'
  top : ∀ a, Out H T M (eHub a)
  sup : ∀ d y₀, g d = some y₀ → H ≤ y₀.1 + G ∧ θ₁ < d.1 ∧ d.1 = ((y₀.1 : ℤ) - supOf y₀).natAbs ∧ supOf y₀ < H

/-- Shape of a family with bundles. -/
structure HShp (K : ℕ) where
  R : Type
  J : Type
  Req : Type
  f : R → Req → Rq J
  S : Type
  v : S → J
  hb : R → S → Option (Fin K)

def Fam.hshp {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r K : ℕ} {c p₀ b : ℝ} (D : Fam P H n r c p₀ b) {S : Type} (v : S → D.J) (hb : D.R → S → Option (Fin K)) : HShp K := ⟨D.R, D.J, D.Req, D.f, S, v, hb⟩

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Usable bundles. -/
def bunS {H Kh : ℕ} (u b T : ℕ) (eHub : Fin Kh → ℤ) : Finset (Fin Kh × Fin H) := univ.filter fun p => okB u b T eHub p.1 p.2

theorem bunS_card {H Kh u b T : ℕ} {eHub : Fin Kh → ℤ} : (bunS (H := H) u b T eHub).card ≤ Kh*(20*(u*b)) := by
  have h1 : ((univ : Finset (Fin H)).filter fun y : Fin H => T ≤ y.1 ∧ y.1 < T + 20*(u*b)).card ≤ 20*(u*b) := by
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := Ico T (T + 20*(u*b))) fun x hx => ?_).trans (by rw [Nat.card_Ico]; omega)
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact mem_Ico.2 (mem_filter.1 hy).2
  refine (card_le_card (t := (univ : Finset (Fin Kh)) ×ˢ (univ : Finset (Fin H)).filter fun y : Fin H => T ≤ y.1 ∧ y.1 < T + 20*(u*b)) fun p hp => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1.1.1.le, (mem_filter.1 hp).2.1.1.2⟩⟩).trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ h1

section
variable {H u b T m q L Kh mJ : ℕ} {θ Bw ω₀ : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
  {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}
  {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {oN : ℕ}

omit [Fintype E₀] [Fintype R] in
/-- A bundle is seldom unusable. -/
theorem bun_sup (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω₀) (hb' : Hbs oN Z u b T H gb eHub fx) (ρ : R) (i : J₀) (a : Fin Kh) :
    pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => (a, ω (.inl i)) ∉ bunS u b T eHub) ≤ ((13 + oN : ℕ) : ℝ)/b := by
  have ht := hb'.top a
  have hub : 0 < u*b := Nat.mul_pos hu hb
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset (Fin H), Bd = (univ.filter fun x : Fin H => x.1 = T ∨ 2*x.1 = H ∨ 2*x.1 + 1 = H) ∪ ((univ.filter fun x : Fin H => (T ≤ x.1 ∧ x.1 < T + 20*(u*b)) ∧ hubDist (eHub a) x = 20*(u*b)) ∪
    univ.filter fun x : Fin H => (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ T + 20*(u*b) ≤ hubDist (eHub a) x + 4) := ⟨_, rfl⟩
  have cB : Bd.card ≤ 13 + oN := by
    rw [hBd]
    refine ((card_union_le _ _).trans (Nat.add_le_add ((card_le_card_of_injOn (t := ({T, H/2} : Finset ℕ)) (fun x => x.1) (fun x hx => mem_coe.2 ?_) fun x _ y _ e => Fin.ext e).trans card_le_two) ((card_union_le _ _).trans (Nat.add_le_add (card_le_one.2 fun x hx y hy => Fin.ext ?_)
      (card_le_card_of_injOn (t := range (oN + 5)) (fun x => T + 20*(u*b) - x.1) (fun x hx => mem_coe.2 ?_) fun x hx y hy e => Fin.ext ?_))))).trans (by rw [card_range]; omega)
    · have := (mem_filter.1 (mem_coe.1 hx)).2
      simp only [mem_insert, mem_singleton]; omega
    · have g1 := (mem_filter.1 hx).2; have g2 := (mem_filter.1 hy).2; unfold hubDist at g1 g2; omega
    · have g1 := (mem_filter.1 (mem_coe.1 hx)).2; unfold hubDist at g1; rw [mem_range]; show T + 20*(u*b) - x.1 < oN + 5; rcases ht with ht | ht <;> omega
    · have g1 := (mem_filter.1 (mem_coe.1 hx)).2; have g2 := (mem_filter.1 (mem_coe.1 hy)).2; dsimp only at e; omega
  refine (pr_mono (Q' := fun ω => (∃ x : {x // x ∈ Bd}, ω (.inl i) = x.1) ∨ ¬ (T ≤ (ω (.inl i)).1 ∧ (ω (.inl i)).1 < T + 20*(u*b))) fun ω h => ?_).trans ((pr_or _ _).trans ?_)
  · refine by_contra fun h2 => ?_
    rw [not_or, not_not] at h2
    obtain ⟨h2, h3⟩ := h2
    have h4 : ω (.inl i) ∉ Bd := fun h5 => h2 ⟨⟨_, h5⟩, rfl⟩
    rw [hBd] at h4
    have h5 : ¬ ((ω (.inl i)).1 = T ∨ 2*(ω (.inl i)).1 = H ∨ 2*(ω (.inl i)).1 + 1 = H) := fun g => h4 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, g⟩))
    push_neg at h5
    refine h (mem_filter.2 ⟨mem_univ _, ⟨⟨lt_of_le_of_ne h3.1 (Ne.symm h5.1), h3.2⟩, ?_, (ω (.inl i)).2, h5.2.1, h5.2.2⟩, fun h7 => h4 (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, h7⟩))),
      not_le.1 fun h7 => h4 (mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨lt_of_le_of_ne h3.1 (Ne.symm h5.1), h3.2⟩, h7⟩)))⟩)
    show 1 ≤ (ω (.inl i)).1
    have h8 : T ≠ (ω (.inl i)).1 := Ne.symm h5.1
    have h9 := h3.1; omega
  · rw [row_win hu hb hH hw ok h0 h1 hs ρ (.inl i), add_zero]
    refine (pr_exists _ fun (x : {x // x ∈ Bd}) (ω : J₀ ⊕ (St × SV q L) → Fin H) => ω (.inl i) = x.1).trans ((sum_le_sum fun x _ => (rowL_main _ _ fun ω => ω i = x.1).trans_le (cen_le hu hb hH hw ρ i x.1)).trans ?_)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cB) (Nat.cast_nonneg _)

omit [Fintype E₀] [Fintype R] in
/-- A link to a small hub leaves the slots `bkS` only with the length `20ub`. -/
theorem link_sup (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω₀) {c : ℝ} (ρ : R) (sp : Spread c (1/b) (Z.row hu hb hH hw L m θ Zs F ρ)) (i : J₀) {e : ℤ} (he : (T + 20*(u*b) ≤ e ∧ e + 4 ≤ H) ∨ (0 ≤ e ∧ e < T)) :
    pr (Z.row hu hb hH hw L m θ Zs F ρ) (fun ω => ∃ x ∉ bkS u b T H, (Rq.fix (.inl i) none e : Rq (J₀ ⊕ (St × SV q L))).slot ω = some x) ≤ c*(2*(1/b)) := by
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have s0 : (0:ℝ) ≤ 1/b := by positivity
  refine (pr_mono (Q' := fun ω => fxl (.inl i) none e ω = 20*(u*b) ∨ ¬ (T ≤ (ω (.inl i)).1 ∧ (ω (.inl i)).1 < T + 20*(u*b))) fun ω h => ?_).trans ((pr_or _ _).trans ((add_le_add (sp.fl_eq (.inl i) none e (20*(u*b))) (row_win hu hb hH hw ok h0 h1 hs ρ (.inl i)).le).trans (add_zero _).le))
  by_contra h3
  rw [not_or, not_not] at h3
  obtain ⟨h3, h4⟩ := h3
  obtain ⟨x, hx, h5⟩ := h
  unfold Rq.slot at h5; dsimp only at h5
  split_ifs at h5 with h6
  have e2 := Option.some.inj h5
  subst e2
  refine hx (mem_filter.2 ⟨mem_univ _, ?_⟩)
  rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
  dsimp only
  unfold fxl vl at h3 ⊢; dsimp only at h3 ⊢; omega

/-- Slots of the main rows that are not lengths lie in the window. -/
theorem bkS_win (hub : 0 < u*b) {k : Fin 4} {x : Fin H} (h : (k, x) ∈ bkS u b T H) (hk : k ≠ 3) : T ≤ x.1 ∧ x.1 < T + 20*(u*b) := by
  have h2 := (mem_filter.1 h).2
  fin_cases k
  · exact h2
  · have h3 : (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ Val H x := h2
    omega
  · have h3 : T + 9*(u*b) ≤ x.1 ∧ x.1 ≤ T + 11*(u*b) := h2
    omega
  · exact absurd rfl hk

/-- **Collisions of a label and its distance to a small hub.** -/
theorem link_col {tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)} {g cz : Fin H → Option (Fin H)} {Nc : ℕ} (hub : 0 < u*b) (hH' : 20*(u*b) + 2*T = H)
    (col : ∀ (c : Fin 4) (x d : Fin H), c ≠ 3 → ¬ Disjoint (tx0 (c, x)) (tx0 (3, d)) → (c = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨ ∃ w₁ w₂, Tch eHub (okB u b T eHub) g (ZnG g) cz (c, x) w₁ ∧ Tch eHub (okB u b T eHub) g (ZnG g) cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂))
    {supOf : Fin H → ℤ} {Bs θ₁ G : ℕ} (geo : HGeo (20*(u*b)) T eHub g cz Nc supOf θ₁ G) {e : ℤ} (he : (T + 20*(u*b) ≤ e ∧ e < H) ∨ (0 ≤ e ∧ e < T)) (good : LinkLab H eHub g supOf (2*Nc+6) Bs e) :
    2*(univ.filter fun x : Fin H => ∃ k d, k ≠ 3 ∧ ((x.1:ℤ) - e).natAbs = d.1 ∧ ¬ Disjoint (if (k, x) ∈ bkS u b T H then tx0 (k, x) else ∅) (if (3, d) ∈ bkS u b T H then tx0 (3, d) else ∅)).card ≤ 10000*((Kh+1)^4*(2*Nc+7))*(Bs+1) := by
  have cnt (k : Fin 4) (hk : k ≠ 3) := tch_col (B_site := Bs) (bigOK := okB u b T eHub) (g := g) (Zn := ZnG g) (cz := cz) (supOf := supOf) hH' geo.th geo.gt geo.g1 geo.c6 rfl geo.tie (fun a => geo.top a) (fun a y h => ⟨h.1.1.1.le, h.1.1.2⟩) geo.cn geo.sup good.2.1 hk he good.1 good.2.2
  refine le_trans (Nat.mul_le_mul_left 2 ((card_le_card (t := ((univ.filter fun k : Fin 4 => k ≠ 3).biUnion fun k => univ.filter fun x : Fin H => (T ≤ x.1 ∧ x.1 < T + 20*(u*b)) ∧ ∃ d : Fin H, ((x.1 : ℤ) - e).natAbs = d.1 ∧
    ((k = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨ ∃ w₁ w₂, Tch eHub (okB u b T eHub) g (ZnG g) cz (k, x) w₁ ∧ Tch eHub (okB u b T eHub) g (ZnG g) cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂)))) fun x hx => ?_).trans (card_biUnion_le_card_mul _ _ _ fun k hk => cnt k (mem_filter.1 hk).2))) ?_
  · obtain ⟨-, k, d, h3, h4, h5⟩ := mem_filter.1 hx
    have h6 : (k, x) ∈ bkS u b T H := by
      by_contra h; rw [if_neg h] at h5; exact h5 (disjoint_empty_left _)
    have h7 : (3, d) ∈ bkS u b T H := by
      by_contra h; rw [if_neg h] at h5; exact h5 (disjoint_empty_right _)
    rw [if_pos h6, if_pos h7] at h5
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, h3⟩, mem_filter.2 ⟨mem_univ _, bkS_win hub h6 h3, d, h4, col k x d h3 h5⟩⟩
  · have h3 : (univ.filter fun k : Fin 4 => k ≠ 3).card = 3 := by decide
    rw [h3]
    calc _ = 9600*(((Kh+1)^4*(2*Nc+7))*(Bs+1)) := by ring
      _ ≤ 10000*(((Kh+1)^4*(2*Nc+7))*(Bs+1)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring

omit [Fintype J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype R] in
/-- Children of big hubs have no label request. -/
theorem no_lab (hL : 0 < L) {ρ : R} {s : J₀} {a : Fin Kh} (h : gb ρ s = some a) (r : RowQ E₀ J₀ St q L ⊕ J₀) (k : Fin 3) :
    (Sum.elim (((Z.strip gb).D ρ).f hL) (conR fx (St × SV q L) ρ) r : Rq (J₀ ⊕ (St × SV q L))) ≠ .lab k (.inl s) := by
  rcases r with (i | e | ⟨s', r'⟩) | i
  · show labQ (if (gb ρ i).isSome then none else (Z.D ρ).cla i) (J := J₀ ⊕ (St × SV q L)) (Sum.inl i) ≠ Rq.lab k (Sum.inl s)
    intro h2
    by_cases h3 : i = s
    · subst h3; rw [h] at h2; cases h2
    · split_ifs at h2
      · cases h2
      · rcases h5 : (Z.D ρ).cla i with _ | c'
        · rw [h5] at h2; cases h2
        · rw [h5] at h2; injection h2 with _ h4; exact h3 (Sum.inl.inj h4)
  · show lenQ ((Z.D ρ).ed e) ≠ _
    intro h2; rcases h5 : (Z.D ρ).ed e with _ | p <;> rw [h5] at h2 <;> cases h2
  · show strQ hL ((Z.D ρ).an s') s' r' ≠ _
    intro h2
    rcases h5 : (Z.D ρ).an s' with _ | v'
    · rw [h5] at h2; cases h2
    · rw [h5] at h2
      rcases r' with w' | w' | w'
      · injection h2 with _ h4; cases h4
      · cases h2
      · cases h2
  · show conR fx (St × SV q L) ρ i ≠ _
    unfold conR; rcases fx ρ i with _ | e <;> exact fun h2 => by cases h2

omit [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype R] in
/-- Children of big hubs have no link to a small hub. -/
theorem no_fix (hL : 0 < L) (one : ∀ ρ i a, gb ρ i = some a → fx ρ i = none) {ρ : R} {s : J₀} {a : Fin Kh} (h : gb ρ s = some a) (r : RowQ E₀ J₀ St q L ⊕ J₀) (σ : Option Bool) (e : ℤ) :
    (Sum.elim (((Z.strip gb).D ρ).f hL) (conR fx (St × SV q L) ρ) r : Rq (J₀ ⊕ (St × SV q L))) ≠ .fix (.inl s) σ e := by
  rcases r with r | i
  · exact ((Z.strip gb).D ρ).f_fix hL r _ σ e
  · show conR fx (St × SV q L) ρ i ≠ _
    intro h2
    unfold conR at h2
    rcases h3 : fx ρ i with _ | e'
    · rw [h3] at h2; cases h2
    · rw [h3] at h2; injection h2 with h4
      rw [Sum.inl.inj h4, one ρ s a h] at h3; cases h3

theorem ex_side {p : Prop} {Q : p → Prop} (h : p) (h' : ∀ h, Q h) : ∃ h, Q h := ⟨h, h' h⟩

set_option maxHeartbeats 1600000 in
/-- **The main rows with hubs.** -/
theorem main_hub {q' : ℝ} {rP : Fin H → ℝ} {aPub : Fin 4 × Fin H → Fin mJ → ℝ} {C : Fin mJ → Prop} {g cz : Fin H → Option (Fin H)} {Mc Nc : ℕ} {pm pb p₂ z : ℝ} (hL : 0 < L)
    {A₀ : Type} [Fintype A₀] {Q₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Completion.Hue} {cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit} {A : Type} [Fintype A] {P : IC2 H Kh → Law A} {pj : (IC2 H Kh → A) → (Tr2 H → A₀)}
    {co : Fin 4 × Fin H → (IC2 H Kh → A) → Option (Option (Fin mJ))} {sel : Fin Kh × Fin H → (IC2 H Kh → A) → Prop} {av : Fin 4 × Fin H → (IC2 H Kh → A) → Prop} {txB : Fin Kh × Fin H → Finset (IC2 H Kh)} {tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)}
    (pal : HPal (16*(u*b)) q' rP aPub (aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm) C g cz Mc eHub (okB u b T eHub) (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) Q₀ base cr P pj co sel av txB tx0)
    (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w Bw ω₀) (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a)
    (m0 : ∀ x, P₀.mass x ≤ 1/b) (m1 : ∀ x, P₁.mass x ≤ 1/b) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    {n r : ℕ} {c : ℝ} (cls : R → Fin n) (W : Fin n → Fin 4 × Fin H → Prop) (hR : (Fintype.card R : ℝ) ≤ r*b) (hr : (160 + 20*Kh)*u ≤ r) (hc : 10*(2*2^L)^Fintype.card St ≤ c) (hc' : ((13 + oN : ℕ) : ℝ) ≤ c)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1))) + 2*Fintype.card J₀ ≤ r) (hT : T ≤ 20*(u*b)) (hK : 24000*(Kh+1)^2 + 2*Mc ≤ r)
    (hb' : Hbs oN Z u b T H gb eHub fx) {supOf : Fin H → ℤ} {Bs θ₁ G : ℕ} (geo : HGeo (20*(u*b)) T eHub g cz Nc supOf θ₁ G) (good : ∀ ρ i e, fx ρ i = some e → LinkLab H eHub g supOf (2*Nc+6) Bs e) (hr2 : 10000*((Kh+1)^4*(2*Nc+7))*(Bs+1) ≤ r^2)
    (deg : ∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fx p.1 p.2 = some e).card * (c*(2*(c/b)))) ≤ z) (p2 : 0 ≤ p₂) (pm2 : p₂ ≤ pm) (pb2 : p₂ ≤ pb) :
    ∃ (D : Fam P H n r c p₂ b) (v : J₀ → D.J) (hb₀ : D.R → J₀ → Option (Fin Kh)), D.hshp v hb₀ = ⟨R, J₀ ⊕ (St × SV q L), RowQ E₀ J₀ St q L ⊕ J₀, fun ρ => Sum.elim (((Z.strip gb).D ρ).f hL) (conR fx _ ρ), J₀, Sum.inl, gb⟩ ∧
      (∀ x y, D.av x y → av x y) ∧ (∀ x, D.load x = Z.lm hu hb hH hw hL m θ Zs F gb fx x) ∧ D.X₀ = bkS u b T H ∧ D.W = W ∧ (∀ p, ∑ ρ, ∑ s, pr (D.p ρ) (fun ω => hb₀ ρ s = some p.1 ∧ ω (v s) = p.2) = Z.bu hu hb hH hw L m θ Zs F gb p) ∧ D.Tame z ∧ HBun D v hb₀ (bunS u b T eHub) sel txB (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hub : 0 < u*b := Nat.mul_pos hu hb
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have K1 : 1 ≤ (Kh+1)^2 := Nat.one_le_pow _ _ (by omega)
  have ok' : (Z.strip gb).Ok := strip_ok ok
  have c0 : 0 ≤ c := by linarith
  have c1 : (1:ℝ) ≤ (2*2^L)^Fintype.card St := one_le_pow₀ (by have : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num); linarith)
  have mono1 {Q : (IC2 H Kh → A) → Prop} : mean (product P) (fun ω => ch (Q ω)) ≤ 1 := (mono (product P) fun _ => ch_le _).trans_eq (constant _ _)
  have lm0 (x) := lm_nn (Z := Z) (gb := gb) (fx := fx) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw hL x
  have bu0 (p) := bu_nn (Z := Z) (gb := gb) (L := L) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw p
  have lk0 (x) : 0 ≤ Z.lk hu hb hH hw L m θ Zs F fx x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _
  have aM_in {x} (hx : x ∈ bkS u b T H) : aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm x = Z.lm hu hb hH hw hL m θ Zs F gb fx x + pm := if_pos hx
  have aM1 (x) : aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm x ≤ 1 := (pal.amn x).symm.trans_le mono1
  -- trials of the slots of the main rows
  obtain ⟨tz, htz⟩ : ∃ tz : Fin 4 × Fin H → Finset (IC2 H Kh), tz = fun x => if x ∈ bkS u b T H then tx0 x else ∅ := ⟨_, rfl⟩
  have tz_in {x} (hx : x ∈ bkS u b T H) : tz x = tx0 x := by rw [htz]; exact if_pos hx
  have tz_ac (x) : (tz x).card ≤ r := by
    rw [htz]; dsimp only; split_ifs
    · exact (pal.ac x).trans (by omega)
    · simp
  have tz_af (t) : ((bkS u b T H).filter fun x => t ∈ tz x).card ≤ 23000*(Kh+1)^2 + 2*Mc := (card_le_card fun x hx => by
    obtain ⟨h2, h3⟩ := mem_filter.1 hx; rw [tz_in h2] at h3; exact mem_filter.2 ⟨mem_univ _, h3⟩).trans (pal.af t)
  have tz_dep : ∀ x ∈ bkS u b T H, Depends (tz x) fun ω => ch (av x ω) := fun x hx => by rw [tz_in hx]; exact pal.adep x
  have ne : ∀ ρ e i j σ τ, ((Z.strip gb).D ρ).ed e = some ((i, σ), (j, τ)) → i ≠ j := fun ρ e i j σ τ h => (ok'.ed ρ e i j σ τ h).1
  have sp : ∀ ρ, Spread ((2*2^L)^Fintype.card St) (1/b) ((Z.strip gb).row hu hb hH hw L m θ Zs F ρ) := row_spread (L := L) (Z := Z.strip gb) (m := m) (θ := θ) hu hb hH hw m0 m1 hZ hF
  have cb : (bkS u b T H).card + (bunS (H := H) u b T eHub).card ≤ r*b := by
    have g1 := bkS_card hub hT H; have g2 := bunS_card (H := H) (u := u) (b := b) (T := T) (eHub := eHub)
    calc _ ≤ 160*u*b + Kh*(20*(u*b)) := Nat.add_le_add g1 g2
      _ = ((160 + 20*Kh)*u)*b := by ring
      _ ≤ r*b := Nat.mul_le_mul_right _ hr
  have cb' : ((bkS u b T H).card : ℝ) + ((bunS (H := H) u b T eHub).card : ℝ) ≤ r*b := by exact_mod_cast cb
  obtain ⟨D₀, e1⟩ : ∃ D₀ : Fam P H n r c p₂ b, D₀ = rowFamX (bkS u b T H) av tz (aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm) R (Z.strip gb).D hL ((Z.strip gb).C hu hb hH hw m θ) (strL (fitT hH) Zs F) cls W hR
      (by linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ ((bunS (H := H) u b T eHub).card : ℝ))]) (by omega) (fun x hx => by rw [aM_in hx]; linarith [lm0 x]) (fun x _ => aM1 x) tz_dep (fun x _ => pal.amn x) (fun x _ => tz_ac x) (fun t => (tz_af t).trans (by omega)) ne hinj
      (fun ρ => (sp ρ).mono (by linarith) (div_le_div_of_nonneg_right (by linarith) b0.le))
      (fun ρ s => (bk_supp hu hb hH hw hL ok' h0 h1 hs hP₀ z0 ρ (sp ρ) (((Z.strip gb).D ρ).indep hL (ne ρ) (hinj ρ)) s).trans (div_le_div_of_nonneg_right hc b0.le))
      (fun x hx => by
        rw [aM_in hx]
        show (Z.strip gb).load hu hb hH hw hL m θ Zs F x ≤ _
        unfold Bulk.lm; linarith [lk0 x]) := ⟨_, rfl⟩
  -- the links to small hubs
  have key : ∀ D : Fam P H n r c p₂ b, D = D₀ → ∃ (v : J₀ → D.J) (fx' : D.R → J₀ → Option ℤ) (hb₀ : D.R → J₀ → Option (Fin Kh)) (cn : D.ConOk v fx' tz z), (D.con cn).hshp v hb₀ = ⟨R, J₀ ⊕ (St × SV q L), RowQ E₀ J₀ St q L ⊕ J₀, fun ρ => Sum.elim (((Z.strip gb).D ρ).f hL) (conR fx _ ρ), J₀, Sum.inl, gb⟩ ∧
      (∀ x y, D.av x y → av x y) ∧ (∀ x, (D.con cn).load x = Z.lm hu hb hH hw hL m θ Zs F gb fx x) ∧ D.X₀ = bkS u b T H ∧ D.W = W ∧ (∀ p, ∑ ρ, ∑ s, pr ((D.con cn).p ρ) (fun ω => hb₀ ρ s = some p.1 ∧ ω (v s) = p.2) = Z.bu hu hb hH hw L m θ Zs F gb p) ∧ HBun (D.con cn) v hb₀ (bunS u b T eHub) sel txB (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) := by
    intro D hD
    rw [e1] at hD; subst hD
    have free : ∀ ρ (s : RowQ E₀ J₀ St q L) i σ e, ((Z.strip gb).D ρ).f hL s ≠ .fix i σ e := fun ρ => ((Z.strip gb).D ρ).f_fix hL
    refine ⟨(Sum.inl : J₀ → J₀ ⊕ (St × SV q L)), fx, gb, ex_side ?_ fun cn => ?_⟩
    · -- side conditions of the links
      refine ⟨free, Sum.inl_injective, ?_, div_nonneg c0 b0.le, by linarith, fun x _ => tz_ac x, fun t => (tz_af t).trans (by omega), tz_dep, fun ρ i e he => ?_, fun ρ i e he => ?_, fun x hx => ?_, fun ρ i e he => ?_, deg⟩
      · show Fintype.card (RowQ E₀ J₀ St q L) + _ ≤ r
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] at hQ ⊢; omega
      · have := hb'.rng ρ i e he; omega
      · -- only the length `20ub` is outside
        have h2 := hb'.rng ρ i e he
        refine (link_sup hu hb hH hw ok' h0 h1 hs ρ (sp ρ) i h2).trans ?_
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) b0.le
      · show (Z.strip gb).load hu hb hH hw hL m θ Zs F x + Z.lk hu hb hH hw L m θ Zs F fx x ≤ aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm x
        rw [aM_in hx]; unfold Bulk.lm; linarith
      · -- collisions
        have he2 := hb'.rng ρ i e he
        rw [htz]; exact (link_col hub hH' pal.col geo (he2.imp_left fun h => ⟨h.1, by omega⟩) (good ρ i e he)).trans hr2
    refine ⟨rfl, fun x y h => h, fun x => con_load cn x, rfl, rfl, fun _ => rfl, ?_⟩
    refine ⟨Sum.inl_injective, cb', ?_, fun p hp => ?_, fun p _ => (pal.smn p).symm.trans_le mono1, fun p _ => pal.sdep p, fun p _ => pal.smn p, fun p _ => (pal.sc p).trans (by nlinarith), fun t => ?_, fun ρ s a h q k => ?_, fun ρ s a h q σ e => ?_, fun ρ s a _ => ?_, fun p hp => ?_⟩
    · show Fintype.card (RowQ E₀ J₀ St q L ⊕ J₀) + _ ≤ r
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] at hQ ⊢; omega
    · unfold tBn; rw [if_pos (mem_filter.1 hp).2]; linarith [bu0 p]
    · have g1 : ((bunS (H := H) u b T eHub).filter fun p => t ∈ txB p).card ≤ 700*(Kh+1)^2 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans (pal.sf t)
      have g2 := tz_af t
      show ((bkS u b T H).filter fun x => t ∈ tz x).card + _ ≤ r
      omega
    · exact no_lab hL h q k
    · exact no_fix hL hb'.one h q σ e
    · exact (bun_sup hu hb hH hw ok h0 h1 hs hb' ρ s a).trans (div_le_div_of_nonneg_right hc' b0.le)
    · unfold tBn; rw [if_pos (mem_filter.1 hp).2]
      show Z.bu hu hb hH hw L m θ Zs F gb p ≤ _
      linarith
  obtain ⟨v, fx', hb₀, cn, g1, g2, g3, g4, g5, g6, g7⟩ := key D₀ rfl
  exact ⟨D₀.con cn, v, hb₀, g1, g2, g3, g4, g5, g6, con_tame cn (by omega) b0, g7⟩
end
end LargeTrees.LongChains

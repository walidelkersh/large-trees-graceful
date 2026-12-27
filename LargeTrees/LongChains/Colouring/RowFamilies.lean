import LargeTrees.LongChains.Colouring.Palette
import LargeTrees.LongChains.Rows.MainRowWithStrings
import LargeTrees.LongChains.Rows.SpreadFamilies

/-!
# Classes 3/4: families of rows from a colouring

`Pal`: the properties of a colouring produced by `palette`. **`rowFam`**: rows given by `RowD`, any spread main laws and one string law, whose loads stay below the allotment `a z k`, form a family for `place_fams`.
`noFam`: the empty family, for scales without rows. **`place_one`**: placement for a single scale.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- Properties of a colouring of the slots with allotments `a`. -/
structure Pal {H : ℕ} (cut : ℕ) (q : ℝ) {K A : Type} [Fintype A] (P : Tr2 H → Law A) (base : (Tr2 H → A) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → A) → Option K) (a : Fin 4 × Fin H → K → ℝ) : Prop where
  law : ∀ F : (Completion.Draw H → Hue) → ℝ, mean (product P) (fun ω => F (base ω)) = mean (poolProd H q) F
  dep : ∃ tz : Fin 4 × Fin H → Finset (Tr2 H), (∀ z, (tz z).card ≤ 112) ∧ (∀ i, (univ.filter fun z => i ∈ tz z).card ≤ 112) ∧ (∀ z, z.1 ≠ 3 → tz z = tzN z) ∧ ∀ z k, Depends (tz z) fun ω => ch (col z ω = some k)
  mn : ∀ z k, mean (product P) (fun ω => ch (col z ω = some k)) = a z k
  bdep : ∀ i, Depends (univ.filter fun j : Tr2 H => tpos2 j = tpos2 (.inl (.inl i) : Tr2 H)) fun ω => ((base ω i).1 : ℝ)
  c0 : ∀ x k ω, col (0, x) ω = some k → base ω (false, x) = 2
  c1 : ∀ x k ω, col (1, x) ω = some k → Val H x ∧ ∀ y : Fin H, y.1 ∈ cell H (1, x) → base ω (false, y) = 2
  c2 : ∀ x k ω, col (2, x) ω = some k → base ω (false, x) = 0
  c3 : ∀ d k ω, col (3, d) ω = some k → d.1 ≤ cut → base ω (true, d) ≠ 1
  dis : ∀ z z' k k' ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → col z ω = some k → col z' ω = some k' → Disjoint (cell H z) (cell H z')

/-- **Trials of the slots.** `g`: labels tied to lengths; a tied length also uses the trials of its label. -/
structure Trl {H : ℕ} {K A : Type} (col : Fin 4 × Fin H → (Tr2 H → A) → Option K) (g : Fin H → Option (Fin H)) (tz : Fin 4 × Fin H → Finset (Tr2 H)) : Prop where
  card : ∀ z, (tz z).card ≤ 112
  few : ∀ i, (univ.filter fun z => i ∈ tz z).card ≤ 112
  lab : ∀ z, z.1 ≠ 3 → tz z = tzN z
  len : ∀ d i, i ∈ tz (3, d) → i ∈ tzN ((3 : Fin 4), d) ∨ ∃ y, g d = some y ∧ i ∈ tzN ((0 : Fin 4), y)
  dep : ∀ z k, Depends (tz z) fun ω => ch (col z ω = some k)

/-- Colours of slots that are not lengths. -/
theorem Pal.dep3 {H cut : ℕ} {q : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {a : Fin 4 × Fin H → K → ℝ}
    (pal : Pal cut q P base col a) {z : Fin 4 × Fin H} (hz : z.1 ≠ 3) (k : K) : Depends (tzN z) fun ω => ch (col z ω = some k) := by
  obtain ⟨tz, -, -, h1, h2⟩ := pal.dep
  exact h1 z hz ▸ h2 z k

theorem Spread.mono {J : Type} [Fintype J] [DecidableEq J] {H : ℕ} {c c' s s' : ℝ} {p : Law (J → Fin H)} (h : Spread c s p) (hc : c ≤ c') (hs : s ≤ s') : Spread c' s' p := by
  obtain ⟨c0, A, iA, w, P, h1, h2⟩ := h
  refine ⟨c0.trans hc, A, iA, w, P, fun a i x => (h1 a i x).trans hs, fun ω => (h2 ω).trans (mul_le_mul_of_nonneg_right hc ?_)⟩
  exact sum_nonneg fun a _ => mul_nonneg (w.pos a) ((RandomTree.Colour.product (P a)).pos ω)

section
variable {H cut : ℕ} {q : ℝ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {a : Fin 4 × Fin H → K → ℝ}
  {J₀ E₀ St : Type} [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] {qs L : ℕ}

theorem rowL_spread {C : Law (J₀ → Fin H)} {Y : Law (SV qs L → Fin H)} {c c' s : ℝ} (hC : Spread c s C) (hY : Spread c' s Y) : Spread (c * c'^Fintype.card St) s (rowL (St := St) C Y) :=
  hC.glue (Spread.glues (fun _ => hY) hY.1)

/-- **Rows as a family.** -/
def rowFam (pal : Pal cut q P base col a) (k : K) {n r : ℕ} {c p₀ b : ℝ} (R : Type) [Fintype R] (D : R → RowD J₀ E₀ St) (hL : 0 < L) (C : R → Law (J₀ → Fin H)) (Y : Law (SV qs L → Fin H))
    (cls : R → Fin n) (W : Fin n → Fin 4 × Fin H → Prop) (X₀ : Finset (Fin 4 × Fin H)) (hR : (Fintype.card R : ℝ) ≤ r*b) (hX : (X₀.card : ℝ) ≤ r*b)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV qs L) + (Fintype.card (SL qs L) + 1))) ≤ r) (h56 : 112 ≤ r)
    (p0 : ∀ z ∈ X₀, p₀ ≤ a z k) (p1 : ∀ z ∈ X₀, a z k ≤ 1)
    (hne : ∀ ρ e i j σ τ, (D ρ).ed e = some ((i, σ), (j, τ)) → i ≠ j)
    (hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (D ρ).ed e = some ((i, σ), (j, τ)) → (D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')))
    (spr : ∀ ρ, Spread c (c/b) (rowL (St := St) (C ρ) Y)) (sup : ∀ ρ s, pr (rowL (C ρ) Y) (fun ω => ∃ x ∉ X₀, ((D ρ).f hL s).slot ω = some x) ≤ c/b)
    (cap : ∀ z ∈ X₀, ∑ ρ, ∑ s, pr (rowL (C ρ) Y) (fun ω => ((D ρ).f hL s).slot ω = some z) ≤ a z k) : Fam P H n r c p₀ b where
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
  av z ω := col z ω = some k
  tx := pal.dep.choose
  px z := a z k
  cR := hR
  cX := hX
  cQ := by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] using hQ
  p0 := p0
  p1 := p1
  dep z _ := pal.dep.choose_spec.2.2.2 z k
  mn z _ := pal.mn z k
  txc z _ := (pal.dep.choose_spec.1 z).trans h56
  few i := (card_le_card fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.2).trans ((pal.dep.choose_spec.2.1 i).trans h56)
  ind ρ := (D ρ).indep hL (hne ρ) (hinj ρ)
  spr := spr
  sup := sup
  cap := cap
end

/-- The empty family. -/
def noFam {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (H n r : ℕ) (c p₀ : ℝ) {b : ℝ} (hb : 0 ≤ b) : Fam P H n r c p₀ b where
  R := Empty
  J := Empty
  Req := Empty
  fR := inferInstance
  fJ := inferInstance
  dJ := inferInstance
  fQ := inferInstance
  f ρ := ρ.elim
  p ρ := ρ.elim
  cls ρ := ρ.elim
  W _ _ := False
  X₀ := ∅
  av _ _ := False
  tx _ := ∅
  px _ := 0
  cR := by rw [Fintype.card_empty, Nat.cast_zero]; positivity
  cX := by rw [card_empty, Nat.cast_zero]; positivity
  cQ := by rw [Fintype.card_empty]; exact Nat.zero_le _
  p0 z h := absurd h (not_mem_empty _)
  p1 z h := absurd h (not_mem_empty _)
  dep z h := absurd h (not_mem_empty _)
  mn z h := absurd h (not_mem_empty _)
  txc z h := absurd h (not_mem_empty _)
  few t := by rw [filter_empty, card_empty]; exact Nat.zero_le _
  ind ρ := ρ.elim
  spr ρ := ρ.elim
  sup ρ := ρ.elim
  cap z h := absurd h (not_mem_empty _)

/-- **Placing one family.** -/
theorem place_one (n r : ℕ) {c p₀ ε η : ℝ} (hr : 1 ≤ r) (hc : 1 ≤ c) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hε : 0 < ε) (hη : 0 < η) : ∃ z : ℝ, 0 < z ∧ ∃ U₀ : ℕ, 1 ≤ U₀ ∧ ∀ U ≥ U₀, ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (H : ℕ) (D : Fam P H n r c p₀ U), D.Tame z → prob (product P) (fun y => ¬ D.Done y (ε*U)) ≤ η := by
  obtain ⟨z, z0, U₀, h0, h⟩ := place_fams n r hr hc hp hp1 hε hη
  refine ⟨z, z0, U₀, h0, fun U hU I A _ _ _ P H D ht => ?_⟩
  have cast : ∀ b' : ℝ, (U:ℝ) = b' → ∃ D₁ : Fam P H n r c p₀ b', D₁.Tame z ∧ ∀ y, D₁.Done y (ε*b') → D.Done y (ε*U) := fun b' e => by subst e; exact ⟨D, ht, fun _ h => h⟩
  obtain ⟨D₁, ht₁, h₁⟩ := cast ((2^0*U : ℕ) : ℝ) (by rw [pow_zero, one_mul])
  let D' : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ) := fun j => match j with
    | 0 => D₁
    | j+1 => noFam P H n r c p₀ (Nat.cast_nonneg _)
  refine le_trans (mono (product P) fun y => ?_) (h U hU 1 P H D' fun j => match j with
    | 0 => ht₁
    | j+1 => Fam.tame_of z0.le (Nat.cast_pos.2 (Nat.mul_pos (pow_pos two_pos _) (h0.trans hU))) hc fun ρ => ρ.elim)
  by_cases hd : D.Done y (ε*U)
  · rw [if_neg (not_not.2 hd)]; split_ifs; exacts [zero_le_one, le_rfl]
  · rw [if_pos hd, if_pos ⟨0, one_pos, fun h3 => hd (h₁ y h3)⟩]
end LargeTrees.LongChains

import LargeTrees.LongChains.Finish.MissingLongLengths

/-!
# Classes 3/4: the count hypothesis of `label_main`

**`cnt_of`**: deficits up to `Te` are counted with the coarse tolerances `κe, δe, ηe` of all scales, the later ones with the fine tolerances `κl, δl, ηl` of the scales `j ≥ j₁`; the scales `j < j₁` have no load above `T₀`. The deficits up to `h₀` are paid by the forced part.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {V 𝓛 Kc A : Type} [Fintype V] [Fintype A] {H n r : ℕ} {c p₀ : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc}
  {mm : ℕ} {Bf : Option (Fin mm) → ℝ} {ι : Option (Fin mm) → Kc} {D : ∀ k, Fam P H n r c p₀ (Bf k)} {pv : ∀ ρ : (k : Option (Fin mm)) × (D k).R, (D ρ.1).J → Option Bool → V}
  {y : Tr2 H → A} {e : Option (Fin mm) → ℝ} {S₀ : Finset V} {q₀ : V → ℕ}

/-- **Few missing deficits, early and late, abstract form** (`miss_abs` twice). -/
theorem cnt_abs {mm H : ℕ} {l : Option (Fin mm) → ℕ → ℝ} {Us : Option (Fin mm) → Finset ℕ} {er : Option (Fin mm) → ℝ} (l0 : ∀ k x, 0 ≤ l k x) (l1 : ∀ j x, l (some j) x ≤ 1) (r0 : ∀ k, 0 ≤ er k) {U j₁ bb sb Nb Te T₀ h₀ cut x₀ : ℕ} {C₁ : ℝ} (c1 : ∀ x < H, x ≠ x₀ → l none x ≤ 1) (c2 : l none x₀ ≤ C₁) (hC : 0 ≤ C₁) (hx₀ : Te ≤ x₀)
    {s Nw : ℕ → ℕ} {δe δl ηe ηl κe κl Ee E₀ : ℝ} (hδe : 0 ≤ δe) (hδl : 0 ≤ δl) (hηe : 0 ≤ ηe) (hηl : 0 ≤ ηl) (hκe : 0 ≤ κe) (hκl : 0 ≤ κl) (hE : 0 ≤ E₀)
    (hs : ∀ j, 0 < s j ∧ (s j : ℝ) ≤ δe*(2^j*U : ℕ)) (hsl : ∀ j, j₁ ≤ j → (s j : ℝ) ≤ δl*(2^j*U : ℕ)) (hsb : 0 < sb ∧ (sb : ℝ) ≤ δe*bb ∧ (sb : ℝ) ≤ δl*bb)
    (use : ∀ j : Fin mm, ∀ i < Nw j, ∑ x ∈ Ico (i*s j) ((i+1)*s j), l (some j) x - er (some j) ≤ ((Us (some j)).filter fun x => i*s j ≤ x ∧ x < (i+1)*s j).card)
    (useb : ∀ i < Nb, ∑ x ∈ Ico (i*sb) ((i+1)*sb), l none x - er none ≤ ((Us none).filter fun x => i*sb ≤ x ∧ x < (i+1)*sb).card)
    (sup : ∀ j : Fin mm, ∀ x, l (some j) x ≠ 0 → x < Nw j*s j ∧ 2^j.1*U ≤ x) (supb : ∀ x, l none x ≠ 0 → x < Nb*sb ∧ bb ≤ x)
    (err : ∀ j : Fin mm, Nw j * er (some j) ≤ ηe*(2^j.1*U : ℕ)) (errl : ∀ j : Fin mm, j₁ ≤ j.1 → Nw j * er (some j) ≤ ηl*(2^j.1*U : ℕ)) (errb : Nb * er none ≤ ηe*bb ∧ Nb * er none ≤ ηl*bb)
    (zero : ∀ j : Fin mm, j.1 < j₁ → ∀ x, T₀ < x → l (some j) x = 0) (hT : 3*T₀ + 6 ≤ 2*Te) (dU : ∀ k k', k ≠ k' → Disjoint (Us k) (Us k'))
    (fe : ∀ lo hi, h₀ ≤ lo → hi ≤ Te → (Ioo lo hi).card - κe*hi - Ee ≤ ∑ x ∈ Ioo lo hi, (∑ j, l (some j) x + l none x)) (fl : ∀ lo hi, T₀ ≤ lo → hi + cut ≤ H → (Ioo lo hi).card - κl*hi - E₀ ≤ ∑ x ∈ Ioo lo hi, (∑ j, l (some j) x + l none x))
    {m : ℕ} (hm : (Te + 1 : ℝ) + (κl + 3*(2*δl + ηl))*H + (E₀ + C₁) ≤ m) {X : Finset ℕ} (X0 : ∀ x ∈ X, h₀ < x ∧ x + cut < H) (dX : ∀ k, Disjoint X (Us k)) :
    X.card ≤ m ∧ ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ (if h ≤ Te then κe + 3*(2*δe + ηe) else κl + 3*(2*δl + ηl))*h + if h ≤ Te then Ee else E₀ + C₁ := by
  have late : ∀ lo hi, T₀ ≤ lo → hi + cut ≤ H → ((X.filter fun x => lo < x ∧ x < hi).card : ℝ) ≤ κl*hi + (E₀ + C₁) + 3*(2*δl + ηl)*hi := fun lo hi g1 g2 =>
    miss_abs l0 l1 r0 hδl hηl hκl (fun j => ⟨(hs _).1, hsl _ (Nat.le_add_right _ _)⟩) ⟨hsb.1, hsb.2.2⟩ use useb sup supb errl errb.2 (fun j hj x hx _ => zero j hj x (g1.trans_lt hx)) dU dX (by
      -- the length of the deficit `x₀` is the only one with a larger load
      have g3 := fl lo hi g1 g2
      have g4 : ∑ x ∈ Ioo lo hi, (∑ j, l (some j) x + l none x) ≤ ∑ x ∈ Ioo lo hi, (∑ j, l (some j) x + min (l none x) 1) + ∑ x ∈ Ioo lo hi, if x = x₀ then C₁ else 0 := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun x hx => ?_
        have g5 := mem_Ioo.1 hx
        by_cases g6 : x = x₀
        · rw [if_pos g6]
          have g7 : 0 ≤ min (l none x) 1 := le_min (l0 _ _) zero_le_one
          have g8 : l none x ≤ C₁ := g6 ▸ c2
          linarith
        · rw [if_neg g6, min_eq_left (c1 x (by omega) g6), add_zero]
      have g5 : ∑ x ∈ Ioo lo hi, (if x = x₀ then C₁ else 0) ≤ C₁ := by
        rw [sum_ite_eq']; split_ifs; exacts [le_rfl, hC]
      linarith)
  constructor
  · have g1 : X ⊆ range (Te+1) ∪ X.filter fun x => Te < x ∧ x < H - cut := fun x hx => by
      by_cases h : x ≤ Te
      · exact mem_union_left _ (mem_range.2 (by omega))
      · exact mem_union_right _ (mem_filter.2 ⟨hx, by omega, by have := (X0 x hx).2; omega⟩)
    have g2 := (card_le_card g1).trans (card_union_le _ _)
    rw [card_range] at g2
    have g2' : (X.card : ℝ) ≤ (Te + 1) + (X.filter fun x => Te < x ∧ x < H - cut).card := by exact_mod_cast g2
    by_cases hc : cut ≤ H
    · have g3 := late Te (H - cut) (by omega) (by omega)
      have g4 : ((H - cut : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
      have g5 := mul_le_mul_of_nonneg_left g4 (by positivity : 0 ≤ κl + 3*(2*δl + ηl))
      have : (X.card : ℝ) ≤ m := by linarith
      exact_mod_cast this
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => by omega)] at g2'
      have : (X.card : ℝ) ≤ m := by
        have : 0 ≤ (κl + 3*(2*δl + ηl))*H := by positivity
        push_cast at g2'; linarith
      exact_mod_cast this
  · intro h hh
    split_ifs with g
    · -- early
      have g0 := (X0 h hh).2
      have g1 := miss_abs (j₁ := 0) (lo := max h₀ (2*h/3 - 1)) (hi := h) (E₀ := Ee) l0 l1 r0 hδe hηe hκe (fun j => hs _) ⟨hsb.1, hsb.2.1⟩ use useb sup supb (fun j _ => err j) errb.1 (fun j hj => absurd hj (Nat.not_lt_zero _)) dU dX (by
        rw [sum_congr rfl fun x hx => by rw [min_eq_left (c1 x (by have := mem_Ioo.1 hx; omega) (by have := mem_Ioo.1 hx; omega))]]
        exact fe _ _ (le_max_left _ _) g)
      have g2 : (X.filter fun k => 2*h/3 - 1 < k ∧ k < h) = X.filter fun x => max h₀ (2*h/3 - 1) < x ∧ x < h := filter_congr fun x hx => by have := X0 x hx; omega
      rw [g2]; linarith
    · have g1 := late (2*h/3 - 1) h (by omega) (by have := (X0 h hh).2; omega)
      linarith

/-- **Few missing deficits, early and late.** -/
theorem cnt_of (hι : Function.Injective ι) (h0 : ∀ k z, 0 ≤ (D k).load z) (h1 : ∀ j z, (D (some j)).load z ≤ 1) (e0 : ∀ k, 0 ≤ e k) {U j₁ bb sb Nb Te T₀ h₀ cut x₀ : ℕ} {C₁ : ℝ} (c1 : ∀ x < H, x ≠ x₀ → dld (D none) x ≤ 1) (c2 : dld (D none) x₀ ≤ C₁) (hC : 0 ≤ C₁) (hx₀ : Te ≤ x₀) {s Nw : ℕ → ℕ} {δe δl ηe ηl κe κl Ee E₀ : ℝ} (hδe : 0 ≤ δe) (hδl : 0 ≤ δl) (hηe : 0 ≤ ηe) (hηl : 0 ≤ ηl) (hκe : 0 ≤ κe) (hκl : 0 ≤ κl) (hE : 0 ≤ E₀)
    (hNw : ∀ j : Fin mm, Nw j ≤ n) (hNb : Nb ≤ n) (hs : ∀ j, 0 < s j ∧ (s j : ℝ) ≤ δe*(2^j*U : ℕ)) (hsl : ∀ j, j₁ ≤ j → (s j : ℝ) ≤ δl*(2^j*U : ℕ)) (hsb : 0 < sb ∧ (sb : ℝ) ≤ δe*bb ∧ (sb : ℝ) ≤ δl*bb)
    (win : ∀ j : Fin mm, ∀ i, i.1 < Nw j → ∀ z, (D (some j)).W i z ↔ z.1 = 3 ∧ i.1*s j ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s j) (winb : ∀ i, i.1 < Nb → ∀ z, (D none).W i z ↔ z.1 = 3 ∧ i.1*sb ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*sb)
    (sup : ∀ j : Fin mm, ∀ x, dld (D (some j)) x ≠ 0 → x < Nw j*s j ∧ 2^j.1*U ≤ x) (supb : ∀ x, dld (D none) x ≠ 0 → x < Nb*sb ∧ bb ≤ x)
    (err : ∀ j : Fin mm, Nw j * (e (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ηe*(2^j.1*U : ℕ)) (errl : ∀ j : Fin mm, j₁ ≤ j.1 → Nw j * (e (some j) + (Fintype.card (D (some j)).Req)*(hitF (D (some j)) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ηl*(2^j.1*U : ℕ))
    (errb : Nb * (e none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ηe*bb ∧ Nb * (e none + (Fintype.card (D none).Req)*(hitF (D none) (S₀.image q₀) (lenS H a b S₀ q₀)).card) ≤ ηl*bb)
    (zero : ∀ j : Fin mm, j.1 < j₁ → ∀ x, T₀ < x → dld (D (some j)) x = 0) (hT : 3*T₀ + 6 ≤ 2*Te)
    (low : ∀ h, 0 < h → h ≤ h₀ → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H)
    (fe : ∀ lo hi, h₀ ≤ lo → hi ≤ Te → (1-κe)*(Ioo lo hi).card - Ee ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x)) (fl : ∀ lo hi, T₀ ≤ lo → hi + cut ≤ H → (1-κl)*(Ioo lo hi).card - E₀ ≤ ∑ x ∈ Ioo lo hi, (∑ j, dld (D (some j)) x + dld (D none) x))
    {m : ℕ} (hm : (Te + 1 : ℝ) + (κl + 3*(2*δl + ηl))*H + (E₀ + C₁) ≤ m) (M g q) (st : RowsUp a b base col ι D pv y e S₀ q₀ M g q) (X : Finset ℕ) (hX : ∀ x ∈ X, 0 < x ∧ x + cut < H ∧ ∀ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l → llen a b q l + x ≠ H) :
    X.card ≤ m ∧ ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ (if h ≤ Te then κe + 3*(2*δe + ηe) else κl + 3*(2*δl + ηl))*h + if h ≤ Te then Ee else E₀ + C₁ := by
  obtain ⟨Us, u1, u2, u3, u4⟩ := rows_used st hι h0 e0 hNw hNb win winb
  refine cnt_abs (l := fun k x => dld (D k) x) (Us := Us) (er := fun k => e k + (Fintype.card (D k).Req)*(hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) (fun k x => by show 0 ≤ dld (D k) x; unfold dld; split_ifs; exacts [h0 k _, le_rfl]) (fun j x => by show dld (D (some j)) x ≤ 1; unfold dld; split_ifs; exacts [h1 j _, zero_le_one])
    (fun k => add_nonneg (e0 k) (by positivity)) c1 c2 hC hx₀ hδe hδl hηe hηl hκe hκl hE hs hsl hsb u3 u4 sup supb err errl errb zero hT u1 (fun lo hi g1 g2 => (full_of hκe lo hi).trans (fe lo hi g1 g2)) (fun lo hi g1 g2 => (full_of hκl lo hi).trans (fl lo hi g1 g2)) hm (fun x hx => ?_) fun k => disjoint_left.2 fun x hx hx' => ?_
  · obtain ⟨g1, g2, g3⟩ := hX x hx
    refine ⟨not_le.1 fun g4 => ?_, g2⟩
    obtain ⟨l, g5, g6⟩ := low x g1 g4
    exact g3 l (g5.mono subset_union_left) (by rw [llen_congr st.old g5]; exact g6)
  · obtain ⟨-, l, h2, h3⟩ := u2 k x hx'
    exact (hX x hx).2.2 l h2 h3

end LargeTrees.LongChains

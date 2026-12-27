import LargeTrees.LongChains.Hubs.MainRowLoads

/-!
# Class 4: the stage with hubs

**`stage_hub`**: balance and colouring of the main rows with links to big and small hubs and of the boundary loads `ls`. The balance is the one of `Z.ph` with the nodes `Z.ndH`: every hub link counts as one more main edge, with its own tilt.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place LargeTrees.Completion
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L g Nc mJ Kh : ℕ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD pm pb : ℝ} {Z : Bulk R J₀ E₀ St} {P₀ P₁ : Law (Fin (20*(u*b)))} {ls : ℕ → Fin 4 × Fin H → ℝ} {ff : ℕ → ℝ}
  {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ} {i₀ i₁ : J₀} {e₀ : E₀}

/-- Laws of the strings and the balance of the long lengths for the bulk `Z'` with the nodes `nd`. -/
structure StrLaw (hu : 0 < u) (hb : 0 < b) (Z' : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) (m q L : ℕ) (θ X₀ X₁ ε ζD : ℝ) (P₀ P₁ : Law (Fin (20*(u*b)))) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) : Prop where
  ms : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω
  mf : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω
  s0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a
  s1 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a
  f0 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a
  f1 : ∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a
  lng : ∀ d < 20*(u*b), 16*(u*b) < d → itp b nd d + itp b (Z'.anod m θ (baseW (20*u) X₀ X₁) u b) d +
    Fintype.card Z'.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζD) d

/-- Bias of the coin at the label `c`: room for the boundary loads. -/
def piC {H : ℕ} (N : ℕ) (X₀ X₁ : ℝ) (b T : ℕ) (ζL la ρ₀ : ℝ) (c : Fin H) : ℝ := ζL * ulE N X₀ X₁ b T c + ζL*la + 3*ρ₀

theorem ulE_mem (N : ℕ) (b T x : ℕ) : 0 ≤ ulE N X₀ X₁ b T x ∧ ulE N X₀ X₁ b T x ≤ 1 := by unfold ulE; split_ifs; exacts [ul_mem _ _, ⟨zero_le_one, le_rfl⟩]

/-- The main rows and the bundles fit into the capacity. -/
theorem cap_one {F₁ : Fin 4 × Fin H → ℝ} (H20 : 20 ≤ H) (q0 : 0 < q') (q1 : q' < 1/10000) (p0 : 0 ≤ p₀) (hr0 : 0 ≤ r₀) (hr1 : 0 ≤ r₁) (f0 : ∀ z, 0 ≤ F₁ z) (a0 : ∀ j z, 0 ≤ alG ls ff j z)
    (c0 : ∀ x : Fin H, Lw mJ (bkS u b T H) F₁ (alG ls ff) (0, x) + (Lc mJ (bkS u b T H) F₁ (alG ls ff) x + Lc mJ (bkS u b T H) F₁ (alG ls ff) (H-x) + Lc mJ (bkS u b T H) F₁ (alG ls ff) (H-1-x)) + 4*p₀ + rsv T (20*(u*b)) r₀ r₁ x + (uProb q' x + pProb q' x) ≤ 1)
    (c1 : ∀ x : Fin H, Lw mJ (bkS u b T H) F₁ (alG ls ff) (1, x) + p₀ ≤ 0.001) (c2 : ∀ x : Fin H, (2, x) ∈ bkS u b T H → F₁ (2, x) + p₀ ≤ uProb q' x)
    (c3 : ∀ d : Fin H, Lw mJ (bkS u b T H) F₁ (alG ls ff) (3, d) + p₀/2 + (if d.1 ≤ 16*(u*b) then dProb q' d else 0) ≤ 1) : ∀ z ∈ bkS u b T H, F₁ z ≤ 1 := by
  intro z hz
  have w1 : F₁ z ≤ Lw mJ (bkS u b T H) F₁ (alG ls ff) z := by unfold Lw; rw [if_pos hz]; exact le_add_of_nonneg_right (sum_nonneg fun j _ => a0 j z)
  have w0 : ∀ z, 0 ≤ Lw mJ (bkS u b T H) F₁ (alG ls ff) z := fun z => by unfold Lw; exact add_nonneg (by split_ifs; exacts [f0 z, le_rfl]) (sum_nonneg fun j _ => a0 j z)
  have v0 : ∀ x, 0 ≤ Lc mJ (bkS u b T H) F₁ (alG ls ff) x := fun x => by unfold Lc; split_ifs; exacts [w0 _, le_rfl]
  obtain ⟨c, x⟩ := z
  have g1 := uProb_bounds H20 q0 x; have g2 := pProb_bounds H20 q0 x; have g3 := dProb_le H20 q0 x
  have g4 : 0 ≤ q'/20^5 := by positivity
  have g5 : 0 ≤ rsv T (20*(u*b)) r₀ r₁ x := by unfold rsv; split_ifs; exacts [hr0, hr1]
  rcases (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c with rfl | rfl | rfl | rfl
  · linarith [c0 x, v0 x, v0 (H-x), v0 (H-1-x)]
  · linarith [c1 x]
  · linarith [c2 x hz, g1.2]
  · have h2 := c3 x
    have h3 : 0 ≤ if x.1 ≤ 16*(u*b) then dProb q' x else 0 := by split_ifs; exacts [g3.1, le_rfl]
    linarith

set_option maxHeartbeats 1000000 in
/-- **Balance and colouring with hubs.** -/
theorem stage_hub (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (fit : (Z.ph (HLk gb fx) i₀ i₁ e₀).Fit (Z.ndH u b T m θ X₀ X₁ gb eHub fx) u b m T H θ X₀ X₁ Ae Ce τ e₃ κ e) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L) (h01 : i₀ ≠ i₁)
    (nu : GenNum (Z.ph (HLk gb fx) i₀ i₁ e₀) u b T H m q L g Nc θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD) (bd : Bnd u b T H mJ Nc X₀ X₁ ls ff ζL ζD la lo p₀ pe)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T + 9*(u*b) ≤ x.1 → x.1 ≤ T + 11*(u*b) → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x)
    -- the hubs
    (x0 : 12 ≤ X₀) (hW : 0 < tw (20*u) X₀ X₁) {oN : ℕ} (hT : T + oN ≤ 3*b) (hb' : Hbs oN Z u b T H gb eHub fx) (few : Fintype.card (HLk gb fx) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) ≤ 1/100)
    (err : Fintype.card (HLk gb fx) * plE (20*u) m X₀ X₁ Bw ω / b ≤ p₀/2) (q2 : q' ≤ 1/10^6) (r2 : r₀ ≤ 1/50) (r3 : r₁ ≤ 1/50) (p2 : p₀ ≤ 1/1000) (pb0 : 0 ≤ pb) (pm0 : 0 ≤ pm) (hpm : pm + Kh*pb ≤ p₀/2)
    (Cj : ℕ → Prop) (g' : Fin H → Option (Fin H)) (hg : ∀ d d' y, g' d = some y → g' d' = some y → d = d') (hc : ∀ d y, g' d = some y → 16*(u*b) < d.1) (hC : ∀ d y, g' d = some y → ∀ j, Cj j → ls j (3, d) = ls j (0, y))
    -- the coin
    (N4 : 3 ≤ Nc) (ct1 : ζL + ζL*la + 3*ρ₀ ≤ 1) (cz : Fin H → Option (Fin H)) {Mc : ℕ} (hMc : ∀ b, (univ.filter fun y : Fin H => cz y = some b).card ≤ Mc) (hZg : ∀ x, ZnG g' x → ¬ HasG g' x)
    (czl : ∀ x : Fin H, ZnG g' x → (0, x) ∈ bkS u b T H → ∃ c, cz x = some c ∧ ulE (20*u) X₀ X₁ b T c ≤ ulE (20*u) X₀ X₁ b T x)
    (cT : ∀ d y, g' d = some y → ∑ k ∈ univ.filter (fun j : Fin mJ => Cj j), alG ls ff k (0, y) ≤ (cz y).elim 1 (piC (20*u) X₀ X₁ b T ζL la ρ₀) * (9/10)) :
    ∃ (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))), StrLaw hu hb (Z.ph (HLk gb fx) i₀ i₁ e₀) (Z.ndH u b T m θ X₀ X₁ gb eHub fx) m q L θ X₀ X₁ ε ζD P₀ P₁ Zs F ∧
      (∀ z ∈ bkS u b T H, Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ 1) ∧
      ∃ (A₀ : Type) (_ : Fintype A₀) (Q₀ : Tr2 H → Law A₀) (base : (Tr2 H → A₀) → Completion.Draw H → Completion.Hue) (cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit) (A : Type) (_ : Fintype A) (P : IC2 H Kh → Law A) (pj : (IC2 H Kh → A) → (Tr2 H → A₀))
        (co : Fin 4 × Fin H → (IC2 H Kh → A) → Option (Option (Fin mJ))) (sel : Fin Kh × Fin H → (IC2 H Kh → A) → Prop) (av : Fin 4 × Fin H → (IC2 H Kh → A) → Prop) (txB : Fin Kh × Fin H → Finset (IC2 H Kh)) (tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)),
        HPal (16*(u*b)) q' (rsv T (20*(u*b)) r₀ r₁) (fun z (j : Fin mJ) => alG ls ff j z) (aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm) (fun j => Cj j) g' cz Mc eHub (okB u b T eHub) (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) Q₀ base cr P pj co sel av txB tx0 := by
  have hub : 0 < u*b := Nat.mul_pos hu hb
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  obtain ⟨Zs, F, z1, z2, z3, z4, z5, z6, z7, cap⟩ := stage_caps hu hb hH hw (ph_ok ok h01) fit h0 h1 hs hL nu bd hP₀ hP₁ hp (fun x g1 g2 => by rw [ph_An]; exact hE x g1 g2)
  obtain ⟨b1, b2, b3, b4⟩ := hub_load (Zs := Zs) (F := F) hu hb hH hw ok h0 h1 hs hL x0 nu.X2 hW hT hb' i₀ i₁ e₀ z4 z5 z6 few err
  have lm0 (z) := lm_nn (Z := Z) (gb := gb) (fx := fx) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw hL z
  have bu0 (p) := bu_nn (Z := Z) (gb := gb) (L := L) (m := m) (θ := θ) (Zs := Zs) (F := F) hu hb hH hw p
  obtain ⟨c0, c1, c2, c3, cl⟩ := cap (fun z => Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z) (fun z => add_nonneg (lm0 z) (blS_nn bu0 z)) b1 b2 b3
  have a0 : ∀ j z, 0 ≤ alG ls ff j z := fun j z => by unfold alG; split_ifs; exacts [add_nonneg (bd.nn j z) (bd.f0 j), le_rfl]
  refine ⟨Zs, F, ⟨z1, z2, z3, z4, z5, z6, z7⟩, cap_one nu.H20 nu.q0 nu.q1 nu.p0 nu.r0 nu.r1 (fun z => add_nonneg (lm0 z) (blS_nn bu0 z)) a0 c0 c1 c2 c3, ?_⟩
  have ρ4 : 4*p₀ ≤ ρ₀ := by
    rw [nu.ρe]; have : (3:ℝ) ≤ Nc := by exact_mod_cast N4
    nlinarith [nu.p0]
  have ρ0 : 0 ≤ ρ₀ := by linarith [nu.p0]
  have bS0 (x : Fin H) : blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) (0, x) = 0 := by unfold blS; rw [if_neg (show ¬ (0 : Fin 4) = 1 by decide), if_neg (show ¬ (0 : Fin 4) = 3 by decide)]
  refine pal_hub hub hH' (feasible nu.H20 nu.q0 nu.q1) (fun x => ⟨(uProb_bounds nu.H20 nu.q0 x).1, le_trans (by have := nu.q0; positivity) (pProb_bounds nu.H20 nu.q0 x).1, (dProb_le nu.H20 nu.q0 x).1⟩)
    (fun x => by have g1 := (uProb_bounds nu.H20 nu.q0 x).2; have g2 := (pProb_bounds nu.H20 nu.q0 x).2; linarith) (fun x => by have g1 := (dProb_le nu.H20 nu.q0 x).2; linarith)
    (fun a => by have := hb'.top a; omega) nu.p0 p2 pb0 pm0 hpm (fun x => by unfold rsv; split_ifs; exacts [nu.r0, nu.r1]) (fun x => by unfold rsv; split_ifs; exacts [r2, r3])
    lm0 bu0 a0 (fun x j => by unfold alG; rw [bd.c1, if_neg (lt_irrefl _)]) (fun x j => by unfold alG; rw [bd.c2, if_neg (lt_irrefl _)]) b4 c0 c1 c2 c3 (fun j => Cj j) g' hg hc
    (fun d y h k hk => by unfold alG; rw [hC d y h k hk]) cz (piC (20*u) X₀ X₁ b T ζL la ρ₀) (fun c => ?_) (fun c => ?_) hMc hZg cT fun x hx hS => ?_
  · exact add_nonneg (add_nonneg (mul_nonneg nu.L0 (ulE_mem _ _ _ _).1) (mul_nonneg nu.L0 nu.la0)) (mul_nonneg (by norm_num) ρ0)
  · have := mul_le_mul_of_nonneg_left (ulE_mem (X₀ := X₀) (X₁ := X₁) (20*u) b T c).2 nu.L0
    unfold piC; linarith
  · obtain ⟨c, h1, h2⟩ := czl x hx hS
    have hw : T ≤ x.1 ∧ x.1 < T + 20*(u*b) := by have := (mem_filter.1 hS).2; rwa [if_pos rfl] at this
    refine ⟨c, h1, ?_⟩
    have h3 := cl x hS
    rw [bS0 x, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 nu.L0
    unfold piC; rw [show rsv T (20*(u*b)) r₀ r₁ x = r₀ from if_pos hw]
    linarith only [h3, h4, ρ4]
end LargeTrees.LongChains

import LargeTrees.LongChains.Constants.FamilyAllotments
import LargeTrees.LongChains.Hubs.Palette
import LargeTrees.LongChains.Rows.MainFamily

/-!
# Class 4: the colouring for given loads with hubs

`HPal`: result of `exists_tied4` as a structure. `okB`: bundles that may be used, `tBn`: their allotments; a bundle takes the three labels of a gadget (`tBn_cov`). **`pal_hub`**: the capacities of `stage_caps` for the total loads `lm` (main rows) and `bl` (bundles) are enough for the colouring.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Colouring with ties and bundles. `cr`: reserve, `co`: reserve and public colours, `av`: slots of the main colour, `sel`: bundles. -/
structure HPal {H K_hub : ℕ} (cut : ℕ) (q : ℝ) {K : Type} (rsvP : Fin H → ℝ) (aPub : Fin 4 × Fin H → K → ℝ) (aMain : Fin 4 × Fin H → ℝ) (C : K → Prop) (g : Fin H → Option (Fin H)) (cz : Fin H → Option (Fin H)) (Mc : ℕ)
    (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop) (tBig : Fin K_hub × Fin H → ℝ) {A₀ A : Type} [Fintype A₀] [Fintype A] (P₀ : Tr2 H → Law A₀) (base : (Tr2 H → A₀) → Completion.Draw H → Hue)
    (cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit) (P : IC2 H K_hub → Law A) (pj : (IC2 H K_hub → A) → (Tr2 H → A₀)) (co : Fin 4 × Fin H → (IC2 H K_hub → A) → Option (Option K))
    (sel : Fin K_hub × Fin H → (IC2 H K_hub → A) → Prop) (av : Fin 4 × Fin H → (IC2 H K_hub → A) → Prop) (txB : Fin K_hub × Fin H → Finset (IC2 H K_hub)) (tx0 : Fin 4 × Fin H → Finset (IC2 H K_hub)) : Prop where
  pal : Pal cut q P₀ base cr (fun z _ => if z.1 = 0 then rsvP z.2 else 0)
  prj : ∀ F : (Tr2 H → A₀) → ℝ, mean (product P) (fun ω => F (pj ω)) = mean (product P₀) F
  palX : PalX cut (q := q) P (fun ω => base (pj ω)) co (fun z ok => match ok with | none => if z.1 = 0 then rsvP z.2 else 0 | some k => aPub z k) tx0
  res : ∀ z ω, co z ω = some none ↔ z.1 = 0 ∧ cr z (pj ω) = some ()
  tie : ∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) ↔ co (3, d) ω = some (some k)
  seo : ∀ p ω, sel p ω → bigOK p.1 p.2 ∧ (∀ x ∈ cl3 p.2, co (0, x) ω = none ∧ ¬ av (0, x) ω ∧ base (pj ω) (false, x) = 2) ∧ co (3, hubD eHub p) ω = none ∧ ((hubD eHub p).1 ≤ cut → base (pj ω) (true, hubD eHub p) ≠ 1) ∧ co (1, p.2) ω = none ∧ ¬ av (1, p.2) ω
  sdis : ∀ p p' ω, p ≠ p' → sel p ω → sel p' ω → Disjoint (cl3 p.2) (cl3 p'.2) ∧ hubDist (eHub p.1) p.2 ≠ hubDist (eHub p'.1) p'.2
  sdep : ∀ p, Depends (txB p) fun ω => ch (sel p ω)
  smn : ∀ p, mean (product P) (fun ω => ch (sel p ω)) = tBig p
  sc : ∀ p, (txB p).card ≤ 226 + 7 * K_hub
  sf : ∀ i, (univ.filter fun p : Fin K_hub × Fin H => i ∈ txB p).card ≤ 700 * (K_hub + 1)^2
  avs : ∀ z ω, av z ω → co z ω = none ∧ (z.1 = 0 → base (pj ω) (false, z.2) = 2 ∧ ∀ p, z.2 ∈ cl3 p.2 → ¬ sel p ω) ∧
    (z.1 = 1 → Val H z.2 ∧ ∀ y : Fin H, y.1 ∈ cell H (1, z.2) → base (pj ω) (false, y) = 2) ∧ (z.1 = 2 → base (pj ω) (false, z.2) = 0) ∧
    (z.1 = 3 → (z.2.1 ≤ cut → base (pj ω) (true, z.2) ≠ 1) ∧ ∀ p, hubDist (eHub p.1) p.2 = z.2.1 → ¬ sel p ω)
  adep : ∀ z, Depends (tx0 z) fun ω => ch (av z ω)
  amn : ∀ z, mean (product P) (fun ω => ch (av z ω)) = aMain z
  ac : ∀ z, (tx0 z).card ≤ 7000 * (K_hub + 1)^2
  af : ∀ i, (univ.filter fun z : Fin 4 × Fin H => i ∈ tx0 z).card ≤ 23000 * (K_hub + 1)^2 + 2 * Mc
  fac : ∀ z, FarS eHub bigOK g (ZnG g) cz z → (tx0 z).card ≤ 600
  faf : ∀ i, (univ.filter fun z : Fin 4 × Fin H => FarS eHub bigOK g (ZnG g) cz z ∧ i ∈ tx0 z).card ≤ 600
  col : ∀ (c : Fin 4) (x d : Fin H), c ≠ 3 → ¬ Disjoint (tx0 (c, x)) (tx0 (3, d)) → (c = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨
    ∃ w₁ w₂, Tch eHub bigOK g (ZnG g) cz (c, x) w₁ ∧ Tch eHub bigOK g (ZnG g) cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂)
  dis : ∀ (z z' : Fin 4 × Fin H) ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → ((∃ o, co z ω = some o) ∨ av z ω ∨ ∃ p, z = (1, p.2) ∧ sel p ω) → ((∃ o, co z' ω = some o) ∨ av z' ω ∨ ∃ p, z' = (1, p.2) ∧ sel p ω) → Disjoint (cell H z) (cell H z')
  rcv : ∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) → ∀ x ∈ cl3 y, base (pj ω) (false, x) = 2 ∧ co (0, x) ω ≠ some none ∧ (cz x = cz y → ¬ av (0, x) ω) ∧ (∀ p, x ∈ cl3 p.2 → ¬ sel p ω) ∧
    ∀ x' : Fin H, x ∈ cl3 x' → co (1, x') ω = none ∧ ¬ av (1, x') ω
  pos : ∀ x, ¬ HasG g x → ∀ ω k, co (0, x) ω = some (some k) → aPub (0, x) k ≠ 0

section
variable {H K_hub : ℕ} (u b T : ℕ) (eHub : Fin K_hub → ℤ)

/-- Bundles that may be used: centre in the window, length not `20ub` and below `T+20ub-4`; the last condition matters only for a hub with a negative label. -/
def okB (a : Fin K_hub) (y : Fin H) : Prop := ((T < y.1 ∧ y.1 < T + 20*(u*b)) ∧ Val H y) ∧ hubDist (eHub a) y ≠ 20*(u*b) ∧ hubDist (eHub a) y + 4 < T + 20*(u*b)

/-- Allotment of a bundle: its load and `pb`. -/
def tBn (bl : Fin K_hub × Fin H → ℝ) (pb : ℝ) (p : Fin K_hub × Fin H) : ℝ := if okB u b T eHub p.1 p.2 then bl p + pb else 0

/-- Load of a slot by the bundles (centre and length). -/
def blS (bl : Fin K_hub × Fin H → ℝ) (z : Fin 4 × Fin H) : ℝ := if z.1 = 1 then ∑ a, bl (a, z.2) else if z.1 = 3 then ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = z.2.1 then bl p else 0 else 0

/-- Allotment of the main colour. -/
def aM (lm : Fin 4 × Fin H → ℝ) (pm : ℝ) (z : Fin 4 × Fin H) : ℝ := if z ∈ bkS u b T H then lm z + pm else 0
end

section
variable {H K_hub u b T : ℕ} {eHub : Fin K_hub → ℤ} {bl : Fin K_hub × Fin H → ℝ} {pb : ℝ}

theorem tBn_nn (b0 : ∀ p, 0 ≤ bl p) (p0 : 0 ≤ pb) (p) : 0 ≤ tBn u b T eHub bl pb p := by unfold tBn; split_ifs; exacts [add_nonneg (b0 _) p0, le_rfl]
theorem tBn_le (b0 : ∀ p, 0 ≤ bl p) (p0 : 0 ≤ pb) (p) : tBn u b T eHub bl pb p ≤ bl p + pb := by unfold tBn; split_ifs; exacts [le_rfl, add_nonneg (b0 _) p0]

theorem blS_nn (b0 : ∀ p, 0 ≤ bl p) (z : Fin 4 × Fin H) : 0 ≤ blS eHub bl z := by
  unfold blS; split_ifs
  · exact sum_nonneg fun a _ => b0 _
  · exact sum_nonneg fun p _ => by split_ifs; exacts [b0 _, le_rfl]
  · exact le_rfl

/-- Bundles at a centre. -/
theorem tBn_lab (b0 : ∀ p, 0 ≤ bl p) (p0 : 0 ≤ pb) (x : Fin H) : ∑ a, tBn u b T eHub bl pb (a, x) ≤ if (1, x) ∈ bkS u b T H then blS eHub bl (1, x) + K_hub*pb else 0 := by
  split_ifs with h
  · refine (sum_le_sum fun a _ => tBn_le b0 p0 (a, x)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold blS; rw [if_pos rfl]
  · refine sum_nonpos fun a _ => ?_
    unfold tBn; rw [if_neg]
    exact fun h' => h (mem_filter.2 ⟨mem_univ _, by rw [if_neg (show ¬ (1 : Fin 4) = 0 by decide), if_pos rfl]; exact h'.1⟩)

/-- Load of the centre with the number `n`. -/
def cB (f : Fin K_hub × Fin H → ℝ) (n : ℕ) : ℝ := if h : n < H then ∑ a, f (a, ⟨n, h⟩) else 0

/-- Bundles at a label: it belongs to the gadgets with three centres. -/
theorem tBn_cov {f : Fin K_hub × Fin H → ℝ} (f0 : ∀ p, 0 ≤ f p) (x : Fin H) : (∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then f p else 0) ≤ cB f x + cB f (H-x) + cB f (H-1-x) := by
  have one (n : ℕ) : (∑ p : Fin K_hub × Fin H, if p.2.1 = n then f p else 0) = cB f n := by
    rw [Fintype.sum_prod_type]; unfold cB
    split_ifs with h
    · refine sum_congr rfl fun a _ => (sum_congr rfl fun y _ => ?_).trans ((sum_ite_eq' univ (⟨n, h⟩ : Fin H) fun y => f (a, y)).trans (if_pos (mem_univ _)))
      by_cases h1 : y.1 = n
      · rw [if_pos h1, if_pos (Fin.ext h1)]
      · rw [if_neg h1, if_neg fun h2 => h1 (congrArg Fin.val h2)]
    · exact sum_eq_zero fun a _ => sum_eq_zero fun y _ => if_neg fun h1 : y.1 = n => h (h1 ▸ y.2)
  rw [← one, ← one, ← one, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h0 := f0 p; have hp := p.2.2; have hx := x.2
  by_cases h : x ∈ cl3 p.2
  · rw [if_pos h]
    rcases mem_cl3.1 h with h | h | h
    · rw [if_pos h.symm]; split_ifs <;> linarith
    · rw [if_pos (show p.2.1 = H - x by omega)]; split_ifs <;> linarith
    · rw [if_pos (show p.2.1 = H - 1 - x by omega)]; split_ifs <;> linarith
  · rw [if_neg h]; split_ifs <;> linarith

/-- Bundles at a length. -/
theorem tBn_len (hub : 0 < u*b) (hHub : ∀ a, T + 20*(u*b) ≤ eHub a ∨ eHub a < T) (b0 : ∀ p, 0 ≤ bl p) (p0 : 0 ≤ pb) (d : Fin H) :
    (∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBn u b T eHub bl pb p else 0) ≤ if (3, d) ∈ bkS u b T H then blS eHub bl (3, d) + K_hub*pb else 0 := by
  split_ifs with h
  · have h1 : (∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBn u b T eHub bl pb p else 0) ≤
        ∑ p : Fin K_hub × Fin H, ((if hubDist (eHub p.1) p.2 = d.1 then bl p else 0) + if hubDist (eHub p.1) p.2 = d.1 ∧ okB u b T eHub p.1 p.2 then pb else 0) := sum_le_sum fun p _ => by
      by_cases h2 : hubDist (eHub p.1) p.2 = d.1
      · rw [if_pos h2, if_pos h2]; unfold tBn
        by_cases h3 : okB u b T eHub p.1 p.2
        · rw [if_pos h3, if_pos ⟨h2, h3⟩]
        · rw [if_neg h3, if_neg fun h4 => h3 h4.2, add_zero]; exact b0 _
      · rw [if_neg h2, if_neg h2, if_neg fun h4 => h2 h4.1, add_zero]
    refine h1.trans ?_
    rw [sum_add_distrib, ← sum_filter (fun p : Fin K_hub × Fin H => hubDist (eHub p.1) p.2 = d.1 ∧ okB u b T eHub p.1 p.2), sum_const, nsmul_eq_mul]
    have h2 : (univ.filter fun p : Fin K_hub × Fin H => hubDist (eHub p.1) p.2 = d.1 ∧ okB u b T eHub p.1 p.2).card ≤ K_hub := by
      refine (card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp p' hp' he => ?_).trans (by rw [card_univ, Fintype.card_fin])
      obtain ⟨g1, g2⟩ := (mem_filter.1 (mem_coe.1 hp)).2; obtain ⟨g3, g4⟩ := (mem_filter.1 (mem_coe.1 hp')).2
      have g5 := g2.1.1; have g6 := g4.1.1; have g7 := hHub p.1
      refine Prod.ext he (Fin.ext ?_)
      rw [← he] at g3; unfold hubDist at g1 g3; omega
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) p0)
    unfold blS; rw [if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_pos rfl]
  · refine sum_nonpos fun p _ => ?_
    split_ifs with h1
    swap
    · exact le_rfl
    unfold tBn; rw [if_neg]
    intro h2
    have g1 := h2.1.1; have g2 := h2.2; have g3 := hHub p.1
    refine h (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
    dsimp only; rw [h1] at g2; unfold hubDist at h1; omega

variable {q : ℝ} {mJ : ℕ} {lm : Fin 4 × Fin H → ℝ} {ba : ℕ → Fin 4 × Fin H → ℝ} {p₀ pm : ℝ} {r₀ : Fin H → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The colouring for given loads.** -/
theorem pal_hub (hub : 0 < u*b) (hH : 20*(u*b) + 2*T = H) (hF : Feasible H q) (q0 : ∀ x : Fin H, 0 ≤ uProb q x ∧ 0 ≤ pProb q x ∧ 0 ≤ dProb q x) (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 1/1000) (smalld : ∀ x : Fin H, dProb q x ≤ 1/2)
    (hHub : ∀ a, T + 20*(u*b) ≤ eHub a ∨ eHub a < T) (p0 : 0 ≤ p₀) (p1 : p₀ ≤ 1/1000) (pb0 : 0 ≤ pb) (pm0 : 0 ≤ pm) (hp : pm + K_hub*pb ≤ p₀/2) (r0 : ∀ x, 0 ≤ r₀ x) (r1 : ∀ x, r₀ x ≤ 1/50)
    (lm0 : ∀ z, 0 ≤ lm z) (bl0 : ∀ p, 0 ≤ bl p) (ba0 : ∀ j z, 0 ≤ ba j z) (b1 : ∀ (x : Fin H) j, ba j (1, x) = 0) (b2 : ∀ (x : Fin H) j, ba j (2, x) = 0) (hbl : ∀ z, blS eHub bl z ≤ 1/100)
    (c0 : ∀ x : Fin H, Lw mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (0, x) + (Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba x + Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (H-x) + Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (H-1-x)) + 4*p₀ + r₀ x + (uProb q x + pProb q x) ≤ 1)
    (c1 : ∀ x : Fin H, Lw mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (1, x) + p₀ ≤ 0.001) (c2 : ∀ x : Fin H, (2, x) ∈ bkS u b T H → lm (2, x) + blS eHub bl (2, x) + p₀ ≤ uProb q x)
    (c3 : ∀ d : Fin H, Lw mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (3, d) + p₀/2 + (if d.1 ≤ 16*(u*b) then dProb q d else 0) ≤ 1)
    (C : Fin mJ → Prop) (g : Fin H → Option (Fin H)) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hc : ∀ d y, g d = some y → 16*(u*b) < d.1) (hC : ∀ d y, g d = some y → ∀ k : Fin mJ, C k → ba k (3, d) = ba k (0, y))
    (cz : Fin H → Option (Fin H)) (π : Fin H → ℝ) (π0 : ∀ b, 0 ≤ π b) (π1 : ∀ b, π b ≤ 1) {Mc : ℕ} (hMc : ∀ b, (univ.filter fun y : Fin H => cz y = some b).card ≤ Mc) (hZg : ∀ x, ZnG g x → ¬ HasG g x)
    (cT : ∀ d y, g d = some y → ∑ k ∈ univ.filter C, ba k (0, y) ≤ (cz y).elim 1 π * (9/10))
    (cL : ∀ x : Fin H, ZnG g x → (0, x) ∈ bkS u b T H → ∃ b', cz x = some b' ∧ lm (0, x) + (Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba x + Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (H-x) + Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (H-1-x)) + 4*p₀ + r₀ x + (uProb q x + pProb q x) + π b' ≤ 1) :
    ∃ (A₀ : Type) (_ : Fintype A₀) (P₀ : Tr2 H → Law A₀) (base : (Tr2 H → A₀) → Completion.Draw H → Hue) (cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit) (A : Type) (_ : Fintype A) (P : IC2 H K_hub → Law A) (pj : (IC2 H K_hub → A) → (Tr2 H → A₀))
      (co : Fin 4 × Fin H → (IC2 H K_hub → A) → Option (Option (Fin mJ))) (sel : Fin K_hub × Fin H → (IC2 H K_hub → A) → Prop) (av : Fin 4 × Fin H → (IC2 H K_hub → A) → Prop) (txB : Fin K_hub × Fin H → Finset (IC2 H K_hub)) (tx0 : Fin 4 × Fin H → Finset (IC2 H K_hub)),
      HPal (16*(u*b)) q r₀ (fun z (j : Fin mJ) => ba j z) (aM u b T lm pm) C g cz Mc eHub (okB u b T eHub) (tBn u b T eHub bl pb) P₀ base cr P pj co sel av txB tx0 := by
  have aM0 (z) : 0 ≤ aM u b T lm pm z := by unfold aM; split_ifs; exacts [add_nonneg (lm0 z) pm0, le_rfl]
  have sF (z) : ∑ j : Fin mJ, ba j z = ∑ j ∈ range mJ, ba j z := Fin.sum_univ_eq_sum_range (fun j => ba j z) mJ
  have K0 : 0 ≤ (K_hub:ℝ)*pb := by positivity
  have bS0 (x : Fin H) : blS eHub bl (0, x) = 0 := by unfold blS; rw [if_neg (show ¬ (0 : Fin 4) = 1 by decide), if_neg (show ¬ (0 : Fin 4) = 3 by decide)]
  have bS2 (x : Fin H) : blS eHub bl (2, x) = 0 := by unfold blS; rw [if_neg (show ¬ (2 : Fin 4) = 1 by decide), if_neg (show ¬ (2 : Fin 4) = 3 by decide)]
  -- probabilities of the centres
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun x => if h : x < H then (if Val H x then aM u b T lm pm (1, ⟨x, h⟩) else 0) else 0 := ⟨_, rfl⟩
  have Lw0 (z) : 0 ≤ Lw mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba z := by
    unfold Lw; exact add_nonneg (by split_ifs; exacts [add_nonneg (lm0 _) (blS_nn bl0 _), le_rfl]) (sum_nonneg fun j _ => ba0 j z)
  have B0 (p) := tBn_nn (u := u) (b := b) (T := T) (eHub := eHub) bl0 pb0 p
  -- a centre carries main rows and bundles
  have a1 (x : Fin H) : aM u b T lm pm (1, x) + ∑ a, tBn u b T eHub bl pb (a, x) ≤ Lw mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba (1, x) + p₀ := by
    have h := tBn_lab (u := u) (b := b) (T := T) (eHub := eHub) bl0 pb0 x
    unfold aM Lw; dsimp only; rw [sum_eq_zero fun j _ => b1 x j]; split_ifs at h ⊢ <;> linarith
  have t0 (x) : 0 ≤ t x := by rw [ht]; dsimp only; split_ifs; exacts [aM0 _, le_rfl, le_rfl]
  have A0 (x) : 0 ≤ cB (tBn u b T eHub bl pb) x := by unfold cB; split_ifs; exacts [sum_nonneg fun a _ => B0 _, le_rfl]
  have tL (x) : t x + cB (tBn u b T eHub bl pb) x ≤ Lc mJ (bkS u b T H) (fun z => lm z + blS eHub bl z) ba x + p₀ := by
    rw [ht]; unfold Lc cB; dsimp only
    split_ifs with h1 h2
    · exact a1 _
    · exact (add_le_add_right (aM0 (1, ⟨x, h1⟩)) _).trans (a1 _)
    · linarith
  have tA (x) : t x + cB (tBn u b T eHub bl pb) x ≤ 0.001 := by
    refine (tL x).trans ?_
    unfold Lc; split_ifs
    · exact c1 _
    · rw [zero_add]; norm_num; linarith
  have t1 (x) : t x ≤ 0.001 := by linarith [tA x, A0 x]
  have tv (x : ℕ) (hx : ¬ Val H x) : t x = 0 := by rw [ht]; dsimp only; split_ifs <;> rfl
  have fr0 (x : Fin H) : freeP (16*(u*b)) q t (0, x) = 1 - (uProb q x + pProb q x) - (t x + t (H - x) + t (H - 1 - x)) := if_pos rfl
  have fr3 (d : Fin H) : freeP (16*(u*b)) q t (3, d) = if d.1 ≤ 16*(u*b) then 1 - dProb q d else 1 := by
    unfold freeP; rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide)]
  -- bundles
  have S0 (x : Fin H) := tBn_cov (f := tBn u b T eHub bl pb) B0 x
  have S3 (d : Fin H) := tBn_len hub hHub bl0 pb0 d
  have S0' (x : Fin H) : (∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0) ≤ 3/1000 := by
    have h1 := tA x; have h2 := tA (H-x); have h3 := tA (H-1-x); norm_num at h1 h2 h3
    linarith [S0 x, t0 x, t0 (H-x), t0 (H-1-x)]
  have S3' (D : ℕ) : (∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = D then tBn u b T eHub bl pb p else 0) ≤ 1/90 := by
    by_cases hD : D < H
    · exact (S3 ⟨D, hD⟩).trans (by split_ifs; exacts [by linarith [hbl (3, ⟨D, hD⟩)], by norm_num])
    · refine (sum_nonpos fun p _ => ?_).trans (by norm_num)
      split_ifs with h1
      swap
      · exact le_rfl
      unfold tBn; rw [if_neg]
      intro h2; have g1 := h2.2.2; omega
  have okH {a : Fin K_hub} {y : Fin H} (h : okB u b T eHub a y) : hubDist (eHub a) y < H := by have g1 := h.2.2; omega
  have lo0 (x : Fin H) : 976/1000 ≤ freeP (16*(u*b)) q t (0, x) - r₀ x := by
    have h1 := t1 x; have h2 := t1 (H-x); have h3 := t1 (H-1-x); norm_num at h1 h2 h3
    rw [fr0]; linarith [small x, r1 x]
  have lo3 (d : Fin H) : 1/2 ≤ freeP (16*(u*b)) q t (3, d) := by rw [fr3]; split_ifs; exacts [by linarith [smalld d], by norm_num]
  have hi0 (x : Fin H) : freeP (16*(u*b)) q t (0, x) - r₀ x ≤ 1 := by rw [fr0]; linarith [q0 x, t0 x, t0 (H-x), t0 (H-1-x), r0 x]
  have S0n (x : Fin H) : 0 ≤ ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0 := sum_nonneg fun p _ => by split_ifs; exacts [B0 p, le_rfl]
  have s3 {f : Fin H → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ x, f x ≤ c) (y : Fin H) : ∑ x ∈ cl3 y, f x ≤ 3*c := by
    refine (sum_le_card_nsmul _ _ _ fun x _ => hf x).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cl3_card y) c0
  have hcap3 (d : Fin H) : ∑ j ∈ range mJ, ba j (3, d) + (∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBn u b T eHub bl pb p else 0) + aM u b T lm pm (3, d) ≤ freeP (16*(u*b)) q t (3, d) := by
    have h1 := c3 d; have h2 := S3 d
    unfold Lw at h1; rw [fr3]; unfold aM
    split_ifs at h1 h2 ⊢ <;> linarith
  have key :=
    exists_tied4 (16*(u*b)) hF (fun x => (small x).trans (by norm_num)) t t0 t1 tv r₀ r0 (fun z (j : Fin mJ) => ba j z) (fun z j => ba0 j z) (aM u b T lm pm) aM0 C g hg hc hC eHub (okB u b T eHub) (fun a y h => okH h) (fun a y h => h.1.2)
      (tBn u b T eHub bl pb) B0 (fun p h => if_neg h) (fun x => ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0) (fun d => ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBn u b T eHub bl pb p else 0) (fun _ => rfl) (fun _ => rfl)
      (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun d _ => by rw [sF]; exact hcap3 d) (fun d y hd => ?_) cz π π0 π1 hMc hZg (fun d y hd => ?_) (fun x hx => ?_) (fun p _ => ?_) (fun p => ?_) (fun p => ?_)
  · obtain ⟨A₀, i0, P₀, base, cr, A, iA, P, pj, co, sel, av, txB, tx0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := key
    exact ⟨A₀, i0, P₀, base, cr, A, iA, P, pj, co, sel, av, txB, tx0, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩⟩
  · -- labels
    have g1 := c0 x; have g2 := S0 x
    rw [sF, fr0]; unfold Lw at g1; unfold aM; beta_reduce at g1 ⊢
    rw [bS0] at g1
    have g3 := tL x; have g4 := tL (H-x); have g5 := tL (H-1-x)
    split_ifs at g1 ⊢ <;> linarith only [g1, g2, g3, g4, g5, hp, p0, pm0, K0, pb0]
  · -- centres
    rw [sF, sum_eq_zero fun j _ => b1 x j, zero_add]
    show _ ≤ t x
    rw [ht]; dsimp only; rw [dif_pos x.2]
    split_ifs with hv
    · exact le_rfl
    · unfold aM; rw [if_neg]
      intro h'; have := (mem_filter.1 h').2
      rw [if_neg (show ¬ (1 : Fin 4) = 0 by decide), if_pos rfl] at this; exact hv this.2
  · -- reserve of the holes
    rw [sF, sum_eq_zero fun j _ => b2 x j, zero_add]
    show _ ≤ uProb q x
    unfold aM; split_ifs with h
    · have := c2 x h; rw [bS2] at this; linarith
    · exact (q0 x).1
  · -- tied lengths
    have g1 := hcap3 d
    rw [← sF, ← sum_filter_add_sum_filter_not univ C] at g1
    rwa [sum_congr rfl fun k hk => (hC d y hd k (mem_filter.1 hk).2).symm]
  · -- tied labels
    refine (cT d y hd).trans (mul_le_mul_of_nonneg_left ?_ (by cases cz y; exacts [zero_le_one, π0 _]))
    have g1 := s3 (f := fun x => 1 - (freeP (16*(u*b)) q t (0, x) - r₀ x - ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0)) (c := 27/1000) (by norm_num) (fun x => by linarith [lo0 x, S0' x]) y
    linarith [S3' d]
  · -- labels next to tied labels
    have e0 : 0 ≤ freeP (16*(u*b)) q t (0, x) - r₀ x - ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0 := by linarith [lo0 x, S0' x]
    by_cases hS : (0, x) ∈ bkS u b T H
    · obtain ⟨b', h1, h2⟩ := cL x hx hS
      rw [h1]; show aM u b T lm pm (0, x) ≤ (1 - π b') * _
      have g2 := S0 x; have g3 := tL x; have g4 := tL (H-x); have g5 := tL (H-1-x)
      have g6 := mul_le_mul_of_nonneg_left (show freeP (16*(u*b)) q t (0, x) - r₀ x - (∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0) ≤ 1 by linarith [hi0 x, S0n x]) (π0 b')
      rw [sub_mul, one_mul]
      refine le_trans ?_ (sub_le_sub_left g6 _)
      unfold aM; rw [if_pos hS, fr0]; linarith only [h2, g2, g3, g4, g5, hp, p0, pm0, K0, pb0]
    · unfold aM; rw [if_neg hS]
      exact mul_nonneg (by cases cz x; exacts [le_rfl, sub_nonneg.2 (π1 _)]) e0
  · have g1 := s3 (f := fun x => 1 - (freeP (16*(u*b)) q t (0, x) - r₀ x)) (c := 24/1000) (by norm_num) (fun x => by linarith [lo0 x]) p.2
    linarith [lo3 (hubD eHub p)]
  · have g1 : tBn u b T eHub bl pb p ≤ ∑ a, tBn u b T eHub bl pb (a, p.2) := single_le_sum (f := fun a => tBn u b T eHub bl pb (a, p.2)) (fun a _ => B0 _) (mem_univ p.1)
    have g2 := tA p.2.1; unfold cB at g2; rw [dif_pos p.2.2] at g2; norm_num at g2
    linarith [t0 p.2.1]
  · -- rivals
    have g1 : ∀ q' ∈ hubRiv eHub p, 8 * tBn u b T eHub bl pb q' ≤ 8 * ((∑ x ∈ cl3 p.2, if x ∈ cl3 q'.2 then tBn u b T eHub bl pb q' else 0) + if hubDist (eHub q'.1) q'.2 = hubDist (eHub p.1) p.2 then tBn u b T eHub bl pb q' else 0) := fun q' hq' => by
      have b' := B0 q'
      have b2 : ∀ x ∈ cl3 p.2, 0 ≤ if x ∈ cl3 q'.2 then tBn u b T eHub bl pb q' else 0 := fun x _ => by split_ifs; exacts [b', le_rfl]
      have b3 := sum_nonneg b2
      rcases (mem_filter.1 hq').2.2 with h | h
      · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 h
        have := single_le_sum b2 h2
        rw [if_pos h1] at this; split_ifs <;> linarith
      · rw [if_pos h]; linarith
    refine (sum_le_sum g1).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q' _ _ => ?_).trans ?_)
    · have b' := B0 q'
      refine mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun x _ => ?_) ?_) <;> split_ifs <;> first | exact b' | exact le_rfl
    · rw [← mul_sum, sum_add_distrib, sum_comm]
      linarith [s3 (f := fun x => ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBn u b T eHub bl pb p else 0) (by norm_num) S0' p.2, S3' (hubDist (eHub p.1) p.2)]
end
end LargeTrees.LongChains

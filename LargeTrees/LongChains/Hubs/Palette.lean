import LargeTrees.LongChains.Hubs.FarTrials
import LargeTrees.LongChains.Hubs.Stage
import LargeTrees.LongChains.Ties.CombinedColouring

/-!
# Class 4: colouring with bundled heavy-hub slots

**`exists_tied4`**: reserved slots `rsv`, heavy hub pairs `selBig` (a gadget centre with its two other labels, and the length), public colours `co` (shared by tied pairs on `C`) and free slots `av0` of the main colour, with exact means.
Next to a tied label with a colour of `C` the labels are free, and not for the main colour if they have the same coin; `cz`: label carrying the coin of a block, `π`: its bias.
Assembled from `HubStage.hub_stage`, `LongChains/Ties/AfterHubStage` and `TiedComb.tied_comb`; trials are indexed by `IC2 H K_hub`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Labels next to a tied label. -/
def ZnG {H : ℕ} (g : Fin H → Option (Fin H)) (x : Fin H) : Prop := ∃ d y, g d = some y ∧ x ∈ cl3 y ∧ x ≠ y

theorem exists_tied4 {H K_hub : ℕ} (cut : ℕ) {q : ℝ} (hF : Feasible H q)
    (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1)
    {K : Type} [Fintype K]
    (t : ℕ → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, t x ≤ 0.001) (tv : ∀ x, ¬ Val H x → t x = 0)
    (rsvP : Fin H → ℝ) (hrsv0 : ∀ x, 0 ≤ rsvP x)
    (aPub : Fin 4 × Fin H → K → ℝ) (aPub0 : ∀ z k, 0 ≤ aPub z k)
    (aMain : Fin 4 × Fin H → ℝ) (aMain0 : ∀ z, 0 ≤ aMain z)
    (C : K → Prop) (g : Fin H → Option (Fin H))
    (hg : ∀ d d' y, g d = some y → g d' = some y → d = d')
    (hc : ∀ d y, g d = some y → cut < d.1)
    (hC : ∀ d y, g d = some y → ∀ k, C k → aPub (3, d) k = aPub (0, y) k)
    (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop)
    (hOK_d : ∀ a y, bigOK a y → hubDist (eHub a) y < H) (hOK_v : ∀ a y, bigOK a y → Val H y)
    (tBig : Fin K_hub × Fin H → ℝ) (tBig0 : ∀ p, 0 ≤ tBig p) (tBig_ok : ∀ p, ¬ bigOK p.1 p.2 → tBig p = 0)
    (sBig0 sBig3 : Fin H → ℝ) (hsBig0 : ∀ x, sBig0 x = ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBig p else 0)
    (hsBig3 : ∀ d, sBig3 d = ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBig p else 0)
    (hcap0 : ∀ x : Fin H, rsvP x + ∑ k, aPub (0, x) k + sBig0 x + aMain (0, x) ≤ freeP cut q t (0, x))
    (hcap1 : ∀ x : Fin H, ∑ k, aPub (1, x) k + aMain (1, x) ≤ freeP cut q t (1, x))
    (hcap2 : ∀ x : Fin H, ∑ k, aPub (2, x) k + aMain (2, x) ≤ freeP cut q t (2, x))
    (hcap3 : ∀ d : Fin H, g d = none → ∑ k, aPub (3, d) k + sBig3 d + aMain (3, d) ≤ freeP cut q t (3, d))
    (hcap3' : ∀ d y : Fin H, g d = some y → ∑ k ∈ univ.filter C, aPub (0, y) k + ∑ k ∈ univ.filter (fun k => ¬ C k), aPub (3, d) k + sBig3 d + aMain (3, d) ≤ freeP cut q t (3, d))
    (cz : Fin H → Option (Fin H)) (π : Fin H → ℝ) (π0 : ∀ b, 0 ≤ π b) (π1 : ∀ b, π b ≤ 1) {Mc : ℕ} (hMc : ∀ b, (univ.filter fun y : Fin H => cz y = some b).card ≤ Mc)
    (hZg : ∀ x, ZnG g x → ¬ HasG g x)
    (hcap_ct : ∀ d y : Fin H, g d = some y → ∑ k ∈ univ.filter C, aPub (0, y) k ≤ (cz y).elim 1 π * (1 - ∑ x ∈ cl3 y, (1 - (freeP cut q t (0, x) - rsvP x - sBig0 x)) - sBig3 d))
    (hcap_low : ∀ x : Fin H, ZnG g x → aMain (0, x) ≤ (cz x).elim 0 (fun b => 1 - π b) * (freeP cut q t (0, x) - rsvP x - sBig0 x))
    (hθ : ∀ p : Fin K_hub × Fin H, bigOK p.1 p.2 → 1/4 ≤ 1 - ∑ x ∈ cl3 p.2, (1 - (freeP cut q t (0, x) - rsvP x)) - (1 - freeP cut q t (3, hubD eHub p)))
    (hfitBig : ∀ p : Fin K_hub × Fin H, 8 * tBig p ≤ 1)
    (hconfBig : ∀ p : Fin K_hub × Fin H, ∑ q' ∈ hubRiv eHub p, 8 * tBig q' ≤ 1/2) :
    ∃ (A_rsv : Type) (_ : Fintype A_rsv) (P_rsv : Tr2 H → Law A_rsv) (base_rsv : (Tr2 H → A_rsv) → Completion.Draw H → Hue)
      (col_rsv : Fin 4 × Fin H → (Tr2 H → A_rsv) → Option Unit)
      (A_all : Type) (_ : Fintype A_all) (P_all : IC2 H K_hub → Law A_all) (proj : (IC2 H K_hub → A_all) → (Tr2 H → A_rsv))
      (co : Fin 4 × Fin H → (IC2 H K_hub → A_all) → Option (Option K)) (selBig : Fin K_hub × Fin H → (IC2 H K_hub → A_all) → Prop)
      (av0 : Fin 4 × Fin H → (IC2 H K_hub → A_all) → Prop) (txBig : Fin K_hub × Fin H → Finset (IC2 H K_hub)) (tx0 : Fin 4 × Fin H → Finset (IC2 H K_hub)),
      Pal cut q P_rsv base_rsv col_rsv (fun z _ => if z.1 = 0 then rsvP z.2 else 0) ∧
      (∀ F : (Tr2 H → A_rsv) → ℝ, mean (product P_all) (fun ω => F (proj ω)) = mean (product P_rsv) F) ∧
      PalX cut (q := q) P_all (fun ω => base_rsv (proj ω)) co (fun z ok => match ok with | none => if z.1 = 0 then rsvP z.2 else 0 | some k => aPub z k) tx0 ∧
      (∀ z ω, co z ω = some none ↔ z.1 = 0 ∧ col_rsv z (proj ω) = some ()) ∧
      (∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) ↔ co (3, d) ω = some (some k)) ∧
      (∀ p ω, selBig p ω → bigOK p.1 p.2 ∧ (∀ x ∈ cl3 p.2, co (0, x) ω = none ∧ ¬ av0 (0, x) ω ∧ base_rsv (proj ω) (false, x) = 2) ∧ co (3, hubD eHub p) ω = none ∧
        ((hubD eHub p).1 ≤ cut → base_rsv (proj ω) (true, hubD eHub p) ≠ 1) ∧ co (1, p.2) ω = none ∧ ¬ av0 (1, p.2) ω) ∧
      (∀ p p' ω, p ≠ p' → selBig p ω → selBig p' ω → Disjoint (cl3 p.2) (cl3 p'.2) ∧ hubDist (eHub p.1) p.2 ≠ hubDist (eHub p'.1) p'.2) ∧
      (∀ p, Depends (txBig p) fun ω => ch (selBig p ω)) ∧
      (∀ p, mean (product P_all) (fun ω => ch (selBig p ω)) = tBig p) ∧
      (∀ p, (txBig p).card ≤ 226 + 7 * K_hub) ∧
      (∀ i, (univ.filter fun p : Fin K_hub × Fin H => i ∈ txBig p).card ≤ 700 * (K_hub + 1)^2) ∧
      (∀ z ω, av0 z ω → co z ω = none ∧
        (z.1 = 0 → base_rsv (proj ω) (false, z.2) = 2 ∧ ∀ p, z.2 ∈ cl3 p.2 → ¬ selBig p ω) ∧
        (z.1 = 1 → Val H z.2 ∧ ∀ y : Fin H, y.1 ∈ cell H (1, z.2) → base_rsv (proj ω) (false, y) = 2) ∧
        (z.1 = 2 → base_rsv (proj ω) (false, z.2) = 0) ∧
        (z.1 = 3 → (z.2.1 ≤ cut → base_rsv (proj ω) (true, z.2) ≠ 1) ∧ ∀ p, hubDist (eHub p.1) p.2 = z.2.1 → ¬ selBig p ω)) ∧
      (∀ z, Depends (tx0 z) fun ω => ch (av0 z ω)) ∧
      (∀ z, mean (product P_all) (fun ω => ch (av0 z ω)) = aMain z) ∧
      (∀ z, (tx0 z).card ≤ 7000 * (K_hub + 1)^2) ∧
      (∀ i, (univ.filter fun z : Fin 4 × Fin H => i ∈ tx0 z).card ≤ 23000 * (K_hub + 1)^2 + 2 * Mc) ∧
      (∀ z, FarS eHub bigOK g (ZnG g) cz z → (tx0 z).card ≤ 600) ∧ (∀ i, (univ.filter fun z : Fin 4 × Fin H => FarS eHub bigOK g (ZnG g) cz z ∧ i ∈ tx0 z).card ≤ 600) ∧
      (∀ (c : Fin 4) (x d : Fin H), c ≠ 3 → ¬ Disjoint (tx0 (c, x)) (tx0 (3, d)) → (c = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨
        ∃ w₁ w₂, Tch eHub bigOK g (ZnG g) cz (c, x) w₁ ∧ Tch eHub bigOK g (ZnG g) cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂)) ∧
      (∀ (z z' : Fin 4 × Fin H) ω, z.1 ≠ 3 → z'.1 ≠ 3 → z ≠ z' → ((∃ o, co z ω = some o) ∨ av0 z ω ∨ ∃ p, z = (1, p.2) ∧ selBig p ω) → ((∃ o, co z' ω = some o) ∨ av0 z' ω ∨ ∃ p, z' = (1, p.2) ∧ selBig p ω) → Disjoint (cell H z) (cell H z')) ∧
      (∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) → ∀ x ∈ cl3 y, base_rsv (proj ω) (false, x) = 2 ∧ co (0, x) ω ≠ some none ∧ (cz x = cz y → ¬ av0 (0, x) ω) ∧ (∀ p, x ∈ cl3 p.2 → ¬ selBig p ω) ∧
        ∀ x' : Fin H, x ∈ cl3 x' → co (1, x') ω = none ∧ ¬ av0 (1, x') ω) ∧
      (∀ x, ¬ HasG g x → ∀ ω k, co (0, x) ω = some (some k) → aPub (0, x) k ≠ 0) := by
  have hs0_nn (x) : 0 ≤ sBig0 x := by rw [hsBig0 x]; exact sum_nonneg fun p _ => by split_ifs; exacts [tBig0 p, le_rfl]
  have hs3_nn (d) : 0 ≤ sBig3 d := by rw [hsBig3 d]; exact sum_nonneg fun p _ => by split_ifs; exacts [tBig0 p, le_rfl]
  have sP (z) (s : Finset K) : 0 ≤ ∑ k ∈ s, aPub z k := sum_nonneg fun k _ => aPub0 _ _
  have hfr3 (d : Fin H) : 0 ≤ freeP cut q t (3, d) := by
    cases hd : g d with
    | none => linarith [hcap3 d hd, sP (3, d) univ, hs3_nn d, aMain0 (3, d)]
    | some y => linarith [hcap3' d y hd, sP (0, y) (univ.filter C), sP (3, d) (univ.filter fun k => ¬ C k), hs3_nn d, aMain0 (3, d)]
  obtain ⟨A0, _, A, _, _, P0, base, rsv, P, f, sel, txB, Fr, Ev, S⟩ := hub_stage cut hF small t t0 t1 tv rsvP hrsv0
    (fun x => by linarith [hcap0 x, sP (0, x) univ, hs0_nn x, aMain0 (0, x)]) eHub bigOK hOK_d tBig tBig0 tBig_ok sBig0 sBig3 hsBig0 hsBig3 hθ hfitBig hconfBig
  have m0 (x) := S.emn (0, x)
  have m1 (x) := S.emn (1, x)
  have m2 (x) := S.emn (2, x)
  have m3 (x) := S.emn (3, x)
  simp only [if_true, Fin.isValue, one_ne_zero, if_false, sub_zero, show ¬ (2 : Fin 4) = 0 by decide, show ¬ (3 : Fin 4) = 0 by decide, show ¬ (1 : Fin 4) = 3 by decide, show ¬ (2 : Fin 4) = 3 by decide] at m0 m1 m2 m3
  obtain ⟨P1, ct, T⟩ := ct_stage (C := C) (g := g) (aPub := aPub) (aMain := aMain) (Zn := ZnG g) (cz := cz) S hc aPub0 aMain0 hZg π0 π1
    (fun d y hd => (hcap_ct d y hd).trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right (sub_le_sub_left (sum_le_sum fun x _ => sub_le_sub_left (by linarith [m0 x]) 1) 1) _).trans (evT_fit S hg hc hsBig3 hd))
      (by cases cz y; exacts [zero_le_one, π0 _])))
    (fun y hy => (hcap_low y hy).trans (mul_le_mul_of_nonneg_left (by linarith [m0 y]) (by cases cz y; exacts [le_rfl, sub_nonneg.2 (π1 _)])))
  obtain ⟨P2, c1, U⟩ := c1_stage (aMain := aMain) S T aPub0 aMain0 fun z hz => by
    obtain ⟨c, x⟩ := z
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc' with rfl | rfl | rfl | rfl
    · linarith [m0 x, hcap0 x]
    · linarith [m1 x, hcap1 x]
    · linarith [m2 x, hcap2 x]
    · have hn : g x = none := Option.not_isSome_iff_eq_none.1 fun h => hz ⟨rfl, h⟩
      linarith [m3 x, hcap3 x hn]
  obtain ⟨P3, c2, V⟩ := c2_stage S T U.mn hc aPub0 aMain0 fun d y hd => by linarith [m3 d, hcap3' d y hd]
  obtain ⟨co, W⟩ := tied_comb S T U V hC fun d y hd x hx e => ⟨d, y, hd, hx, e⟩
  obtain ⟨fb, hfb⟩ : ∃ fb : (((A × Bool) × Option (K ⊕ Unit)) × Option (K ⊕ Unit)) × Option (K ⊕ Unit) → A, fb = fun a => a.1.1.1.1 := ⟨_, rfl⟩
  obtain ⟨av, hav⟩ : ∃ av, av = AvM ct c1 c2 Prod.fst (Prod.fst : (((A × Bool) × Option (K ⊕ Unit)) × Option (K ⊕ Unit)) × Option (K ⊕ Unit) → ((A × Bool) × Option (K ⊕ Unit)) × Option (K ⊕ Unit)) := ⟨_, rfl⟩
  rw [← hav] at W; change TiedSt cut eHub txB rsv f Ev P C g (ZnG g) cz aPub aMain P3 (fun a => a.1.1.1.1) co av at W; rw [← hfb] at W
  clear T U V hav hfb
  have cfr {z ω o} (h : co z ω = some o) : Fr z fun i => f (fb (ω (.inl (.inl (.inl (.inl i)))))) := by
    cases o with
    | none => exact S.rfr _ _ ((W.rs _ _).1 h).2
    | some k => exact S.efr _ _ (W.ev _ _ _ h)
  have fre {z ω} (h : (∃ o, co z ω = some o) ∨ av z ω) : Fr z fun i => f (fb (ω (.inl (.inl (.inl (.inl i)))))) := h.elim (fun ⟨_, h⟩ => cfr h) fun h => S.efr _ _ (W.av_ev z ω h).2
  have hD {p : Fin K_hub × Fin H} (h : bigOK p.1 p.2) : p ∈ hubLoc eHub (3, hubD eHub p) := by
    unfold hubLoc; rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_pos rfl]
    exact mem_filter.2 ⟨mem_univ _, (Nat.mod_eq_of_lt (hOK_d _ _ h)).symm⟩
  have h0 {p : Fin K_hub × Fin H} {x : Fin H} (h : x ∈ cl3 p.2) : p ∈ hubLoc eHub (0, x) := by unfold hubLoc; rw [if_pos rfl]; exact mem_filter.2 ⟨mem_univ _, h⟩
  -- labels of a bundle
  have bl {p : Fin K_hub × Fin H} {ω : IC2 H K_hub → _} (h : sel p fun i => fb (ω (.inl (.inl (.inl i))))) {x : Fin H} (hx : x ∈ cl3 p.2) : co (0, x) ω = none ∧ ¬ av (0, x) ω := by
    refine ⟨?_, fun h' => S.esel _ _ (W.av_ev _ _ h').2 p (h0 hx) h⟩
    cases hz : co (0, x) ω with
    | none => rfl
    | some o => cases o with
      | none => have := ((W.rs _ _).1 hz).2; rw [((S.sok p _ h).2.1 x hx).2] at this; cases this
      | some k => exact absurd h (S.esel _ _ (W.ev _ _ _ hz) p (h0 hx))
  have bd {p : Fin K_hub × Fin H} {ω : IC2 H K_hub → _} (h : sel p fun i => fb (ω (.inl (.inl (.inl i))))) {z : Fin 4 × Fin H} (hz : z.1 ≠ 3) (hu : (∃ o, co z ω = some o) ∨ av z ω) : Disjoint (cell H (1, p.2)) (cell H z) := by
    refine Set.disjoint_left.2 fun a ha ha' => ?_
    have hH : a < H := by
      have e1 := p.2.2; have e2 := z.2.2
      simp only [cell, Set.mem_setOf_eq] at ha ha'
      by_contra hc; push_neg at hc
      have : a = H := by omega
      have := (hOK_v _ _ (S.sok p _ h).1).1; omega
    have hx : (⟨a, hH⟩ : Fin H) ∈ cl3 p.2 := mem_filter.2 ⟨mem_univ _, ha⟩
    have n : ((0 : Fin 4), (⟨a, hH⟩ : Fin H)) ≠ z := fun e => by
      subst e; obtain ⟨h1, h2⟩ := bl h hx
      rcases hu with ⟨o, h3⟩ | h3
      · rw [h1] at h3; cases h3
      · exact h2 h3
    exact Set.disjoint_left.1 (S.fdis _ _ _ (show ¬ (0 : Fin 4) = 3 by decide) hz n ((S.sok p _ h).2.1 _ hx).1 (fre hu)) (show a ∈ cell H (0, ⟨a, hH⟩) from .inl rfl) ha'
  refine ⟨A0, inferInstance, P0, base, rsv, _, inferInstance, P3, fun ω i => f (fb (ω (.inl (.inl (.inl (.inl i)))))), co, fun p ω => sel p fun i => fb (ω (.inl (.inl (.inl i)))), av,
    fun p => (txB p).image (Sum.inl ∘ Sum.inl ∘ Sum.inl), txR cut eHub txB g (ZnG g) cz, S.pal, fun F => (W.mn fun ω => F fun i => f (ω (.inl i))).trans (S.bmn F),
    ⟨fun F => ((W.mn fun ω => F (base fun i => f (ω (.inl i)))).trans (S.bmn fun ω => F (base ω))).trans (S.pal.law F), fun z o => ?_, W.dep, fun x o ω h => S.f0 _ _ (cfr h), fun x o ω h => S.f1 _ _ (cfr h), fun x o ω h => S.f2 _ _ (cfr h),
      fun d o ω h => S.f3 _ _ (cfr h), fun z z' o o' ω n n' hne h h' => S.fdis _ _ _ n n' hne (cfr h) (cfr h')⟩,
    W.rs, W.tie, fun p ω h => ?_, fun p p' ω => S.sdis p p' _, fun p ω ω' h => S.sdep p _ _ fun i hi => congrArg fb (h _ (mem_image_of_mem _ hi)), fun p => (W.mn fun ω => ch (sel p ω)).trans (S.smn p),
    fun p => card_image_le.trans (S.tx.card p), fun i => ?_, fun z ω h => ?_, W.av_dep, W.av_mn, txR_card S.tx hg, txR_few S.tx hg hOK_d hMc, fun _ => txR_far_card S.tx, txR_far_few S.tx hg, fun c x d => txR_dis S.tx, fun z z' ω n n' hne h h' => ?_,
    fun d y hd k hk ω h x hx => ?_, W.pos⟩
  · cases o with
    | some k => exact W.cmn z k
    | none =>
      rw [show (fun ω => ch (co z ω = some none)) = _ from funext fun ω => congrArg ch (propext (W.rs z ω))]
      by_cases hz : z.1 = 0
      · refine Eq.trans ?_ (((W.mn fun ω => ch (rsv z (fun i => f (ω (.inl i))) = some ())).trans (S.bmn fun ω => ch (rsv z ω = some ()))).trans (S.pal.mn z ()))
        exact congrArg _ (funext fun ω => congrArg ch (propext (and_iff_right hz)))
      · rw [show (fun ω : IC2 H K_hub → _ => ch (z.1 = 0 ∧ rsv z (fun i => f (fb (ω (.inl (.inl (.inl (.inl i))))))) = some ())) = fun _ => 0 from funext fun ω => ch_not fun h => hz h.1]
        exact (constant _ _).trans (if_neg hz).symm
  · obtain ⟨h1, h2, h3⟩ := S.sok p _ h
    have n1 : ¬ ((∃ o, co (1, p.2) ω = some o) ∨ av (1, p.2) ω) := fun hu => Set.disjoint_left.1 (bd h (show ¬ (1 : Fin 4) = 3 by decide) hu) (show p.2.1 ∈ cell H (1, p.2) from .inl rfl) (.inl rfl)
    refine ⟨h1, fun x hx => ⟨(bl h hx).1, (bl h hx).2, S.f0 _ _ (h2 x hx).1⟩, ?_, S.f3 _ _ h3, Option.eq_none_iff_forall_not_mem.2 fun o h' => n1 (.inl ⟨o, h'⟩), fun h' => n1 (.inr h')⟩
    cases hz : co (3, hubD eHub p) ω with
    | none => rfl
    | some o => cases o with
      | none => exact absurd ((W.rs _ _).1 hz).1 (show ¬ (3 : Fin 4) = 0 by decide)
      | some k => exact absurd h (S.esel _ _ (W.ev _ _ _ hz) p (hD h1))
  · by_cases hi : ∃ j, i = .inl (.inl (.inl j))
    · obtain ⟨j, rfl⟩ := hi
      refine (card_le_card fun p hp => ?_).trans (S.tx.few j)
      obtain ⟨j', hj, e⟩ := mem_image.1 (mem_filter.1 hp).2
      obtain rfl : j' = j := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e)); exact mem_filter.2 ⟨mem_univ _, hj⟩
    · rw [filter_eq_empty_iff.2 fun p _ h => hi (by obtain ⟨j, -, e⟩ := mem_image.1 h; exact ⟨j, e.symm⟩)]; simp
  · obtain ⟨h1, h2⟩ := W.av_ev z ω h
    have h3 := S.efr _ _ h2
    obtain ⟨c, x⟩ := z
    refine ⟨h1, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · obtain rfl : c = 0 := a; exact ⟨S.f0 _ _ h3, fun p hp => S.esel _ _ h2 p (h0 hp)⟩
    · obtain rfl : c = 1 := a; exact S.f1 _ _ h3
    · obtain rfl : c = 2 := a; exact S.f2 _ _ h3
    · obtain rfl : c = 3 := a
      refine ⟨S.f3 _ _ h3, fun p hp => S.esel _ _ h2 p ?_⟩
      unfold hubLoc; rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_pos rfl]; exact mem_filter.2 ⟨mem_univ _, hp⟩
  · have u (z) (h : (∃ o, co z ω = some o) ∨ av z ω ∨ ∃ p, z = (1, p.2) ∧ sel p fun i => fb (ω (.inl (.inl (.inl i))))) : ((∃ o, co z ω = some o) ∨ av z ω) ∨ ∃ p, z = (1, p.2) ∧ sel p fun i => fb (ω (.inl (.inl (.inl i)))) :=
      h.elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inl (.inr h)) .inr
    have a1 := u z h; have a2 := u z' h'; clear h h'
    rcases a1 with h | ⟨p, rfl, h⟩ <;> rcases a2 with h' | ⟨p', rfl, h'⟩
    · exact S.fdis _ _ _ n n' hne (fre h) (fre h')
    · exact (bd h' n h).symm
    · exact bd h n' h'
    · have d := (S.sdis p p' _ (fun e => hne (by rw [e])) h h').1
      have v := hOK_v _ _ (S.sok p _ h).1; have lt := p.2.2
      refine Set.disjoint_left.2 fun a ha ha' => ?_
      have hH : a < H := by simp only [cell, Set.mem_setOf_eq] at ha; have := v.1; omega
      exact disjoint_left.1 d (mem_filter.2 ⟨mem_univ _, ha⟩ : (⟨a, hH⟩ : Fin H) ∈ cl3 p.2) (mem_filter.2 ⟨mem_univ _, ha'⟩)
  · obtain ⟨h1, h2⟩ := W.rcv d y hd k hk ω h x hx
    have h3 := S.efr _ _ h1
    have c1 {x' : Fin H} (hx' : x ∈ cl3 x') (h' : (∃ o, co (1, x') ω = some o) ∨ av (1, x') ω) : False :=
      Set.disjoint_left.1 (S.fdis _ _ _ (show ¬ (0 : Fin 4) = 3 by decide) (show ¬ (1 : Fin 4) = 3 by decide) (fun e => absurd (congrArg Prod.fst e) (show ¬ (0 : Fin 4) = 1 by decide)) h3 (fre h')) (show x.1 ∈ cell H (0, x) from .inl rfl) (mem_filter.1 hx').2
    refine ⟨S.f0 _ _ h3, fun h' => ?_, h2, fun p hp => S.esel _ _ h1 p (h0 hp), fun x' hx' => ⟨?_, fun h' => c1 hx' (.inr h')⟩⟩
    · have := ((W.rs _ _).1 h').2; rw [S.ersv _ _ h1] at this; cases this
    · cases hz : co (1, x') ω with
      | none => rfl
      | some o => exact (c1 hx' (.inl ⟨o, hz⟩)).elim

end LargeTrees.LongChains

import LargeTrees.LongChains.Boundary.NextToHubs
import LargeTrees.LongChains.Class4.AllFamilies
import LargeTrees.LongChains.Class4.GoodOutcome
import LargeTrees.LongChains.Colouring.AllFamilies
import LargeTrees.LongChains.Contacts.PathLoads
import LargeTrees.LongChains.Contacts.Placement
import LargeTrees.LongChains.Hubs.ColouringAtOutcome

/-!
# Class 4: all families with hubs at one good outcome

`shpH`: shapes of the main rows (with links and bundles) and of the paths. **`fams_out4h`**: after `stage_hub` there is one outcome `y` that is good for all families. The families are seen at this outcome (trials `pinP`, outcome `pin0`) with the colouring `colH`,
so `LongChains/Class4/RowsWithContacts` and `LongChains/Class4/LabelRest` apply.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

/-- Requests of the combined family from its shape. -/
def HShp.toShp {K : ℕ} (e : Fin K → ℤ) (h : HShp K) : Shp := ⟨h.R, h.J, h.Req ⊕ (h.S ⊕ h.S), fun ρ => Sum.elim (h.f ρ) (Sum.elim (fun s => (h.hb ρ s).elim .no fun _ => .lab 1 (h.v s)) fun s => (h.hb ρ s).elim .no fun a => .fix (h.v s) none (e a))⟩

theorem blS_loc {H Kh : ℕ} {eHub : Fin Kh → ℤ} {bl : Fin Kh × Fin H → ℝ} {z : Fin 4 × Fin H} : blS eHub bl z = ∑ p ∈ bunLoc eHub z, bl p := by
  unfold blS bunLoc
  split_ifs with h1 h2
  · rw [sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by rw [sum_ite_eq' univ z.2 fun y => bl (a, y), if_pos (mem_univ _)]
  · rw [sum_filter]
  · rw [sum_empty]

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {ne re n r N mJ j₀ s₁ Nb Rk U₀ T₁ : ℕ} {Nw : ℕ → ℕ} {sw : ℕ → ℕ} {sb : ℕ} {ce εe c₁ ρ c εD εq : ℝ}
  {H I σ u b T m q L U : ℕ} {Qf : ℕ → ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ζL : ℝ} {Z : Bulk R J₀ E₀ St} {P₀ P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))} {Kh : ℕ} {gb : R → J₀ → Option (Fin Kh)} {eHub : Fin Kh → ℤ} {fx : R → J₀ → Option ℤ}

/-- Shapes of main rows with hubs and of paths. -/
def shpH (Z : Bulk R J₀ E₀ St) {L : ℕ} (hL : 0 < L) {Kh : ℕ} (gb : R → J₀ → Option (Fin Kh)) (eHub : Fin Kh → ℤ) (fx : R → J₀ → Option ℤ) (q : ℕ) (n : ℕ → ℕ) (mJ : ℕ) : Option (Fin mJ) → Shp
  | none => HShp.toShp eHub ⟨R, J₀ ⊕ (St × SV q L), RowQ E₀ J₀ St q L ⊕ J₀, fun ρ => Sum.elim (((Z.strip gb).D ρ).f hL) (conR fx _ ρ), J₀, Sum.inl, gb⟩
  | some j => ⟨Fin (n j), Option Bool ⊕ (Empty × SV 0 1), RowQ Bool (Option Bool) Empty 0 1, fun _ => pathB.toRow.f one_pos⟩

set_option maxHeartbeats 3200000 in
/-- **All families with hubs and one good outcome.** -/
theorem fams_out4h {lo ζD' : ℝ} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hI : I + 2*σ = H) {Ic σc oN : ℕ} (hIc : Ic + 2*σc = H) (hσc : σ ≤ σc) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    {p₂ pm pb : ℝ} (p20 : 0 ≤ p₂) (hp1 : p₂ ≤ 1) (ppm : p₂ ≤ pm) (ppb : p₂ ≤ pb)
    (nu : S4Num u b T I σc U Qf kf ff X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD' p₀ pe) (fn : FamNum Z pathB.bun ne re n r u b I σ q L U 2 mJ j₀ s₁ Nb Nw Qf (fun j => 2*kf j) ff ce pe c p₂ P₀ P₁) (tg cz : Fin H → Option (Fin H)) {Mc Nc : ℕ}
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω)
    {zt : ℝ} (go : Outc4 ne re n r Rk U₀ T₁ ce pe εe r₁ q' ρ c₁ c p₂ εD r₀ εq zt) (hr : r₀ ≤ r₁) (hεe : 0 ≤ εe) (g1 : U₀ ≤ U) (g2 : T₁ ≤ H) (g3 : T₁ ≤ b) (g4 : T₁ ≤ 2^j₀*U) (g5 : 3*H ≤ 4*(16*(u*b))) (g6 : 20*N ≤ H)
    -- the hubs
    (hre200 : 600 ≤ re) (hrK : (160 + 20*Kh)*u ≤ r) (hc13 : ((13 + oN : ℕ) : ℝ) ≤ c) (hK : 24000*(Kh+1)^2 + 2*Mc ≤ r) {Bs θ₁ G : ℕ} (hr2 : 10000*((Kh+1)^4*(2*Nc+7))*(Bs+1) ≤ r^2)
    (hQ : Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1))) + 3*Fintype.card J₀ ≤ r)
    (hb' : Hbs oN Z u b T H gb eHub fx) {supOf : Fin H → ℤ} (geo : HGeo (20*(u*b)) T eHub tg cz Nc supOf θ₁ G) (good : ∀ ρ i e, fx ρ i = some e → LinkLab H eHub tg supOf (2*Nc+6) Bs e)
    (deg : ∀ e : ℤ, 2*((univ.filter fun p : R × J₀ => fx p.1 p.2 = some e).card * (c*(2*(c/b)))) ≤ zt)
    (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) (tgc : ∀ d z, tg d = some z → 16*(u*b) < d.1) (hT16 : T ≤ 16*(u*b)) (hfar : ∀ j < j₀, 2*σc + 2*(6*(2*(2^j*U))) ≤ T)
    -- the colouring
    {al : Fin 4 × Fin H → Fin (mJ+mJ) → ℝ} (hal : al = fun z (j : Fin (mJ+mJ)) => alG (ls4 U Qf (eta U (bn kf X₀ X₁ U b)) (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) I σ Ic σc tg mJ) (ff4 ff mJ) j z) {Cj : Fin (mJ+mJ) → Prop}
    {A₀ : Type} [Fintype A₀] {Q₀ : Tr2 H → Law A₀} {base : (Tr2 H → A₀) → Completion.Draw H → Completion.Hue} {cr : Fin 4 × Fin H → (Tr2 H → A₀) → Option Unit} {A : Type} [Fintype A] {P : IC2 H Kh → Law A} {pj : (IC2 H Kh → A) → (Tr2 H → A₀)}
    {co : Fin 4 × Fin H → (IC2 H Kh → A) → Option (Option (Fin (mJ+mJ)))} {sel : Fin Kh × Fin H → (IC2 H Kh → A) → Prop} {av : Fin 4 × Fin H → (IC2 H Kh → A) → Prop} {txB : Fin Kh × Fin H → Finset (IC2 H Kh)} {tx0 : Fin 4 × Fin H → Finset (IC2 H Kh)}
    (pal : HPal (16*(u*b)) q' (rsv T (20*(u*b)) r₀ r₁) al (aM u b T (Z.lm hu hb hH hw hL m θ Zs F gb fx) pm) Cj tg cz Mc eHub (okB u b T eHub) (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) Q₀ base cr P pj co sel av txB tx0)
    (cap1 : ∀ z ∈ bkS u b T H, Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z ≤ 1) :
    ∃ (y : IC2 H Kh → A) (D : ∀ k : Option (Fin mJ), Fam (pinP H) H n r c p₂ (szS b U mJ k)) (C : ∀ j : Fin mJ, Fam (pinP H) H n r c p₂ ((2^j.1*U : ℕ) : ℝ)), ((∀ k, (D k).shp = shpH Z hL gb eHub fx q (bn kf X₀ X₁ U b) mJ k) ∧ (∀ k x, (D k).av x (pin0 H) → colH eHub co sel av y x = some (keyP mJ k)) ∧
      (∀ z, (D none).load z = Z.lm hu hb hH hw hL m θ Zs F gb fx z + blS eHub (Z.bu hu hb hH hw L m θ Zs F gb) z) ∧ (∀ j z, (D (some j)).load z = pathB.load U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) ∧
      (D none).X₀ = bkS u b T H ∧ (∀ j, (D (some j)).X₀ = univ.filter fun z => 0 < pathB.load U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) ∧
      (D none).W = winS H Nb sb ∧ (∀ j : Fin mJ, (D (some j)).W = winS H (Nw j) (sw j)) ∧
      (D none).Done (pin0 H) (εD*b) ∧ ∀ j : Fin mJ, (D (some j)).Done (pin0 H) ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ))) ∧
      ((∀ j x, (C j).av x (pin0 H) → colH eHub co sel av y x = some (keyC mJ j)) ∧ (∀ j ρ s, (C j).f ρ s = .no ∨ ∃ i, (C j).f ρ s = .lab 0 i) ∧ (∀ j, Fintype.card (C j).Req = 1) ∧
      (∀ j z, (C j).load z = ctB.load U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc j z) ∧ (∀ j, (C j).X₀ = univ.filter fun z => 0 < ctB.load U Qf (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc j z) ∧
      (∀ j : Fin mJ, (C j).W = winT tg (Nw j) (sw j)) ∧ ∀ j : Fin mJ, (C j).Done (pin0 H) ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ))) ∧
      (∀ h, U₀ ≤ h → 2*h ≤ H → 3*h < 5*T → r₁^2/60*h ≤ ((RS h).filter fun x => RepOk (fun z (_ : Fin 4 × Fin H → Bool) => colH eHub co sel av y z) (some none) h x (pin0 H)).card) ∧
      (∀ h, T₁ ≤ h → 2*h ≤ H → r₀^2/60*h ≤ ((RS h).filter fun x => RepOk (fun z (_ : Fin 4 × Fin H → Bool) => colH eHub co sel av y z) (some none) h x (pin0 H)).card) ∧
      PoolGood (16*(u*b)) Rk N ρ c₁ q' εq (base (pj y)) := by
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = bn kf X₀ X₁ U b := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = bn (fun j => 2*kf j) X₀ X₁ U b := ⟨_, rfl⟩
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have hU := nu.U1
  have hI0c : 0 < Ic := by have := nu.bT; omega
  have hI0 : 0 < I := by omega
  have x6' : 6*(2:ℕ)*X₁*b + 1 ≤ (Ic : ℝ) := by have h := nu.X6; rwa [show 20*u*b + 2*(T-σc) = Ic by have := nu.bT; omega] at h
  have x6 : 6*(2:ℕ)*X₁*b + 1 ≤ (I : ℝ) := x6'.trans (Nat.cast_le.2 (by omega))
  have h00 : 0 < H := by omega
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have k0' : ∀ j, 0 ≤ 2*kf j := fun j => mul_nonneg zero_le_two (k0 j)
  have Q0 : ∀ j, 0 < Qf j := fun j => (nu.all j).2.1.1
  have QU : ∀ j, Qf j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  have far : ∀ j, 0 < n0 j → 6*(2*(2^j*U)) + 1 < I := fun j h => not_le.1 fun h2 => by rw [hn0, bn_far X00 nu.X2 hb one_le_two x6 h2] at h; exact lt_irrefl _ h
  have far' : ∀ j, 0 < n2 j → 6*(2*(2^j*U)) + 1 < Ic := fun j h => not_le.1 fun h2 => by rw [hn2, bn_far X00 nu.X2 hb one_le_two x6' h2] at h; exact lt_irrefl _ h
  have szn : ∀ j : ℕ, (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  have n1 : 1 ≤ n := fn.ne1.trans fn.nn
  have cJ : Fintype.card Unit + Fintype.card Empty ≤ re := by rw [Fintype.card_unit, Fintype.card_empty]; have := fn.re1; omega
  rw [← hn0, ← hn2] at hal
  have hub : 0 < u*b := Nat.mul_pos hu hb
  have hH' : 20*(u*b) + 2*T = H := by rw [← mul_assoc]; exact hH
  have hr1 : 1 ≤ r := by have := fn.re1; have := fn.rr; omega
  have ce0 : 1 ≤ c := fn.ce1.trans fn.cc
  have s0 : 0 ≤ c/b := div_nonneg (zero_le_one.trans ce0) b0.le
  have mnP : ∀ z k, mean (product P) (fun ω => ch (co z ω = some (some k))) = al z k := fun z k => pal.palX.mn z (some k)
  have le1 : ∀ z k, al z k ≤ 1 := fun z k => (mnP z k).symm.trans_le ((mono (product P) fun _ => ch_le _).trans_eq (constant _ _))
  have K1 : 1 ≤ (Kh+1)^2 := Nat.one_le_pow _ _ (by omega)
  rw [← hn0, ← hn2]
  -- allotments of the scales
  have capP : ∀ (p : ℝ) (j : Fin mJ), p ≤ ff j → ∀ z, 0 < pathB.load U Qf (eta U n0) I σ j z → pathB.load U Qf (eta U n0) I σ j z ≤ al z (Fin.castAdd mJ j) ∧ p ≤ al z (Fin.castAdd mJ j) ∧ al z (Fin.castAdd mJ j) ≤ 1 := fun p j hp z hz => by
    have h2 : al z (Fin.castAdd mJ j) = pathB.load U Qf (eta U n0) I σ j z + ff j := by
      rw [hal]
      show alG _ _ (j.1) z = _
      have e1 : ls4 U Qf (eta U n0) (eta U n2) I σ Ic σc tg mJ j.1 z = pathB.load U Qf (eta U n0) I σ j z := if_pos j.2
      have e2 : ff4 ff mJ j.1 = ff j := congrArg ff (if_pos j.2)
      unfold alG; rw [e1, e2, if_pos hz]
    exact ⟨by rw [h2]; linarith [(nu.all j).2.2.2.1], by rw [h2]; linarith, le1 _ _⟩
  have capC : ∀ (p : ℝ) (j : Fin mJ), p ≤ ff j → ∀ z, 0 < ctB.load U Qf (eta U n2) Ic σc j z → ctB.load U Qf (eta U n2) Ic σc j z ≤ al z (Fin.natAdd mJ j) ∧ p ≤ al z (Fin.natAdd mJ j) ∧ al z (Fin.natAdd mJ j) ≤ 1 := fun p j hp z hz => by
    have h2 : al z (Fin.natAdd mJ j) = ctB.load U Qf (eta U n2) Ic σc j z + ff j := by
      rw [hal]
      show alG _ _ (mJ + j.1) z = _
      have h3 : ¬ z.1 = 3 := fun h3 => by
        obtain ⟨c, x⟩ := z
        dsimp only at h3; subst h3
        rw [SBun.load_len, univ_eq_empty, sum_empty, ite_self] at hz; exact lt_irrefl _ hz
      have e1 : ls4 U Qf (eta U n0) (eta U n2) I σ Ic σc tg mJ (mJ + j.1) z = ctB.load U Qf (eta U n2) Ic σc j z := by
        unfold ls4 ctL; rw [if_neg (by omega), if_neg h3, Nat.add_sub_cancel_left]
      have e2 : ff4 ff mJ (mJ + j.1) = ff j := by unfold ff4; rw [if_neg (by omega), Nat.add_sub_cancel_left]
      unfold alG; rw [e1, e2, if_pos hz]
    exact ⟨by rw [h2]; linarith [(nu.all j).2.2.2.1], by rw [h2]; linarith, le1 _ _⟩
  have kP1 : ∀ j < j₀, 2*kf j ≤ re := fun j hj => by have h : 2*(2*kf j) ≤ re := fn.k1 j hj; linarith [k0 j]
  have kP2 : ∀ j, 2*kf j ≤ r := fun j => by have h : 2*(2*kf j) ≤ r := fn.k2 j; linarith [k0 j]
  -- the families
  have hOK : ∀ (a : Fin Kh) (y : Fin H), okB u b T eHub a y → hubDist (eHub a) y < H := fun a y h => by
    have g2 := h.2.2; omega
  obtain ⟨Dz, v, hb₀, dz1, dz2, dz3, dz5, dz6, dz8, dz7, dzB⟩ := main_hub (p₂ := p₂) (r := r) (c := c) (z := zt) hu hb hH hw hL pal ok h0 h1 hs hP₀ z0 fn.m0 fn.m1 hZ hF fn.hinj (fun _ => (⟨0, n1⟩ : Fin n)) (winS H Nb sb) fn.cR hrK fn.cS hc13 (by omega) (by omega) (by omega) hb' geo good hr2 deg p20 ppm ppb
  have cRq : Fintype.card Dz.Req = Fintype.card (RowQ E₀ J₀ St q L ⊕ J₀) := Fintype.card_congr (Equiv.cast (congrArg HShp.Req dz1))
  have PB : PBun Dz v hb₀ (bunS u b T eHub) sel txB (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) eHub := by
    have okp {p : Fin Kh × Fin H} (hp : p ∈ bunS u b T eHub) : okB u b T eHub p.1 p.2 := (mem_filter.1 hp).2
    refine ⟨dzB, fun p hp => ⟨?_, hOK _ _ (okp hp)⟩, fun p hp z hz => ?_, fun z ω p hp hz hs' => ?_, fun z ω p p' hp hp' h1' h2' => ?_, ?_, fun z hz => ?_⟩
    · have g1 := hb'.top p.1; have g2 := (okp hp).1.1; unfold hubDist; omega
    · rw [dz5]
      obtain ⟨g1, g2⟩ := okp hp
      have g3 := hb'.top p.1; have g6 := g1.1
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_loc.1 hz with ⟨g4, g5⟩ | ⟨g4, g5⟩
      · rw [g4, if_neg (show ¬ (1 : Fin 4) = 0 by decide), if_pos rfl, ← g5]; exact g1
      · rw [g4, if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_neg (show ¬ (3 : Fin 4) = 1 by decide), if_neg (show ¬ (3 : Fin 4) = 2 by decide), ← g5]
        unfold hubDist at g2 ⊢; omega
    · rcases mem_loc.1 hp with ⟨g4, g5⟩ | ⟨g4, g5⟩
      · obtain rfl : z = (1, p.2) := Prod.ext g4 g5.symm
        exact (pal.seo p ω hs').2.2.2.2.2 (dz2 _ ω hz)
      · exact ((pal.avs z ω (dz2 z ω hz)).2.2.2.2 g4).2 p g5 hs'
    · by_contra hne
      have g1 := pal.sdis p p' ω hne h1' h2'
      rcases mem_loc.1 hp with ⟨g4, g5⟩ | ⟨g4, g5⟩ <;> rcases mem_loc.1 hp' with ⟨g4', g5'⟩ | ⟨g4', g5'⟩
      · exact disjoint_left.1 g1.1 (cl3_self _) (by rw [g5, ← g5']; exact cl3_self _)
      · exact absurd (g4.symm.trans g4') (by decide)
      · exact absurd (g4.symm.trans g4') (by decide)
      · exact g1.2 (g5.trans g5'.symm)
    · rw [cRq]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] at hQ ⊢; omega
    · rw [dz3]; simp only [dz8]
      rw [← blS_loc]; exact cap1 z (by rw [← dz5]; exact hz)
  obtain ⟨Dm, hDm⟩ : ∃ Dm : (IC2 H Kh → A) → Fam (pinP H) H n r c p₂ b, Dm = fun y => Dz.plus v hb₀ (bunS u b T eHub) sel txB (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) eHub PB hr1 hp1 y s0 := ⟨_, rfl⟩
  -- trials of the boundary families
  have dpP : ∀ (k : Fin (mJ+mJ)) z, Depends (tx0 z) fun ω => ch (co z ω = some (some k)) := fun k z => pal.palX.dep z (some k)
  have ac' : ∀ z, (tx0 z).card ≤ r := fun z => (pal.ac z).trans (by omega)
  have af' : ∀ (X : Finset (Fin 4 × Fin H)) t, (X.filter fun z => t ∈ tx0 z).card ≤ r := fun X t => ((card_le_card (filter_subset_filter _ (subset_univ X))).trans (pal.af t)).trans (by omega)
  have farP : ∀ (j : ℕ), j < j₀ → ∀ z, 0 < pathB.load U Qf (eta U n0) I σ j z → FarS eHub (okB u b T eHub) tg (ZnG tg) cz z := fun j hj z hz => by
    refine far_sup hI hIc hσc hH' htg tgc geo.cT hT16 (by have := Nat.mul_pos (Nat.two_pow_pos j) hU; omega) (hfar j hj) ?_
    have h3 := SBun.load_near pathB_ok QU hz.ne'
    split_ifs at h3 ⊢ with h4
    · exact h3
    · obtain ⟨h5, h6, i, h7⟩ := h3
      refine ⟨h5, ?_⟩
      split_ifs at h7 <;> omega
  have farC : ∀ (j : ℕ), j < j₀ → ∀ z, 0 < ctB.load U Qf (eta U n2) Ic σc j z → FarS eHub (okB u b T eHub) tg (ZnG tg) cz z := fun j hj z hz => by
    refine far_sup hI hIc hσc hH' htg tgc geo.cT hT16 (by have := Nat.mul_pos (Nat.two_pow_pos j) hU; omega) (hfar j hj) ?_
    have h3 := SBun.load_near ctB_ok QU hz.ne'
    split_ifs at h3 ⊢ with h4
    · obtain ⟨k, x⟩ := z
      dsimp only at h4; subst h4
      rw [SBun.load_len, univ_eq_empty, sum_empty, ite_self] at hz; exact absurd hz (lt_irrefl _)
    · obtain ⟨h5, h6, i, h7⟩ := h3
      refine ⟨h5, ?_⟩
      split_ifs at h7 <;> omega
  have fewF : ∀ {Q : Fin 4 × Fin H → Prop}, (∀ z, Q z → FarS eHub (okB u b T eHub) tg (ZnG tg) cz z) → ∀ t, ((univ.filter Q).filter fun z => t ∈ tx0 z).card ≤ re := fun hQ' t =>
    ((card_le_card fun z hz => by
      obtain ⟨g1, g2⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨mem_univ _, hQ' z (mem_filter.1 g1).2, g2⟩).trans (pal.faf t)).trans hre200
  obtain ⟨Ds, hDs⟩ : ∃ Ds : ∀ j : Fin mJ, Fam P H n r c p₂ ((2^j.1*U : ℕ) : ℝ), ∀ j, Ds j = sbFamX pathB_ok hI0 hI h00 hU Q0 QU n0 j (far j) (fun z ω => co z ω = some (some (Fin.castAdd mJ j))) tx0 (fun z => al z (Fin.castAdd mJ j)) (fun z _ => dpP _ z) (fun z => mnP z _) (fun z _ => ac' z) (af' _) (⟨0, n1⟩ : Fin n) (winS H (Nw j) (sw j)) one_le_two
      (by rw [hn0]; exact bn_le hU k0 kP2 j) ((le_trans (Nat.le_add_right _ _) fn.rA).trans fn.rr) (fn.rJ.trans fn.rr) (fn.ce1.trans fn.cc) (fn.Q2 j) (capP p₂ j (fn.f2 j)) := ⟨_, fun j => rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ∀ j : Fin mJ, Fam P H n r c p₂ ((2^j.1*U : ℕ) : ℝ), ∀ j, Cs j = sbFamX ctB_ok hI0c hIc h00 hU Q0 QU n2 j (far' j) (fun z ω => co z ω = some (some (Fin.natAdd mJ j))) tx0 (fun z => al z (Fin.natAdd mJ j)) (fun z _ => dpP _ z) (fun z => mnP z _) (fun z _ => ac' z) (af' _) (⟨0, n1⟩ : Fin n) (winT tg (Nw j) (sw j)) one_le_two
      (by rw [hn2]; exact bn_le hU k0' fn.k2 j) ((le_trans (Nat.le_add_right _ _) fn.rA).trans fn.rr) (cJ.trans fn.rr) (fn.ce1.trans fn.cc) (fn.Q2 j) (capC p₂ j (fn.f2 j)) := ⟨_, fun j => rfl⟩
  obtain ⟨De, hDe, hDe'⟩ : ∃ De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ ∧ j < j₀), De j = sbFamX pathB_ok hI0 hI h00 hU Q0 QU n0 j (far j) (fun z ω => co z ω = some (some (Fin.castAdd mJ ⟨j, h.1⟩))) tx0 (fun z => al z (Fin.castAdd mJ ⟨j, h.1⟩)) (fun z _ => dpP _ z) (fun z => mnP z _) (fun z hz => (pal.fac z (farP j h.2 z hz)).trans hre200) (fewF (farP j h.2)) (⟨0, fn.ne1⟩ : Fin ne) (winS H (Nw j) (sw j)) one_le_two
      (by rw [hn0]; exact bn_le1 hU k0 (kP1 j h.2)) (le_trans (Nat.le_add_right _ _) fn.rA) fn.rJ fn.ce1 (fn.Q1 j h.2) (capP pe ⟨j, h.1⟩ (fn.f1 j h.2))) ∧ ∀ (j : ℕ) (_ : ¬ (j < mJ ∧ j < j₀)), De j = Fam.nil P H ne re ce pe (szn j) := ⟨fun j => if h : j < mJ ∧ j < j₀ then _ else Fam.nil P H ne re ce pe (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  obtain ⟨Ce, hCe, hCe'⟩ : ∃ Ce : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ ∧ j < j₀), Ce j = sbFamX ctB_ok hI0c hIc h00 hU Q0 QU n2 j (far' j) (fun z ω => co z ω = some (some (Fin.natAdd mJ ⟨j, h.1⟩))) tx0 (fun z => al z (Fin.natAdd mJ ⟨j, h.1⟩)) (fun z _ => dpP _ z) (fun z => mnP z _) (fun z hz => (pal.fac z (farC j h.2 z hz)).trans hre200) (fewF (farC j h.2)) (⟨0, fn.ne1⟩ : Fin ne) (winT tg (Nw j) (sw j)) one_le_two
      (by rw [hn2]; exact bn_le1 hU k0' (fn.k1 j h.2)) (le_trans (Nat.le_add_right _ _) fn.rA) cJ fn.ce1 (fn.Q1 j h.2) (capC pe ⟨j, h.1⟩ (fn.f1 j h.2))) ∧ ∀ (j : ℕ) (_ : ¬ (j < mJ ∧ j < j₀)), Ce j = Fam.nil P H ne re ce pe (szn j) := ⟨fun j => if h : j < mJ ∧ j < j₀ then _ else Fam.nil P H ne re ce pe (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  obtain ⟨Dl, hDl, hDl'⟩ : ∃ Dl : ∀ j : ℕ, Fam P H n r c p₂ ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ), Dl j = Ds ⟨j, h⟩) ∧ ∀ (j : ℕ) (_ : ¬ j < mJ), Dl j = Fam.nil P H n r c p₂ (szn j) := ⟨fun j => if h : j < mJ then Ds ⟨j, h⟩ else Fam.nil P H n r c p₂ (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  obtain ⟨Cl, hCl, hCl'⟩ : ∃ Cl : ∀ j : ℕ, Fam P H n r c p₂ ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ), Cl j = Cs ⟨j, h⟩) ∧ ∀ (j : ℕ) (_ : ¬ j < mJ), Cl j = Fam.nil P H n r c p₂ (szn j) := ⟨fun j => if h : j < mJ then Cs ⟨j, h⟩ else Fam.nil P H n r c p₂ (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  have rs : ∀ (z : Fin H) , r₀ ≤ (if ((0 : Fin 4), z).1 = 0 then rsv T (20*(u*b)) r₀ r₁ z else 0) ∧ (z.1 < T ∨ T + 20*(u*b) ≤ z.1 → r₁ ≤ (if ((0 : Fin 4), z).1 = 0 then rsv T (20*(u*b)) r₀ r₁ z else 0)) := fun z => by
    rw [if_pos rfl]; unfold rsv
    split_ifs with h3
    · exact ⟨le_rfl, fun h4 => by omega⟩
    · exact ⟨hr, fun _ => le_rfl⟩
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  obtain ⟨y, y1, y2, y2', y3, y3', y4, y5, y6⟩ := go.2 hr1 hp1 (m := mJ) g1 g2 g3 g4 g5 g6 pal.pal pal.prj Dz De Ce Dl Cl () ((range H).filter fun h => U₀ ≤ h ∧ 2*h ≤ H ∧ 3*h < 5*T) ((range H).filter fun h => T₁ ≤ h ∧ 2*h ≤ H)
    v hb₀ (bunS u b T eHub) sel txB (tBn u b T eHub (Z.bu hu hb hH hw L m θ Zs F gb) pb) eHub PB s0 dz7 (fun j => ⟨by
      by_cases h : j < mJ ∧ j < j₀
      · rw [hDe j h]; exact fun _ => pathB.toRow.f_fix one_pos
      · rw [hDe' j h]; exact fun ρ => ρ.elim, by
      by_cases h : j < mJ ∧ j < j₀
      · rw [hCe j h]; exact fun _ => ctB.toRow.f_fix one_pos
      · rw [hCe' j h]; exact fun ρ => ρ.elim, by
      by_cases h : j < mJ
      · rw [hDl j h, hDs]; exact fun _ => pathB.toRow.f_fix one_pos
      · rw [hDl' j h]; exact fun ρ => ρ.elim, by
      by_cases h : j < mJ
      · rw [hCl j h, hCs]; exact fun _ => ctB.toRow.f_fix one_pos
      · rw [hCl' j h]; exact fun ρ => ρ.elim⟩)
    (fun h hh => by obtain ⟨_, h2, h3, h4⟩ := mem_filter.1 hh; exact ⟨⟨h2, h3⟩, fun z hz => (rs z).2 (by have := z.2; omega)⟩) (fun h hh => by obtain ⟨_, h2, h3⟩ := mem_filter.1 hh; exact ⟨⟨h2, h3⟩, fun z hz => (rs z).1⟩)
  have cl {z o} (h : co z y = some o) := colH_pub pal hOK h
  refine ⟨y, fun k => match k with | none => Dm y | some j => (Ds j).pin hr1 hp1 y, fun j => (Cs j).pin hr1 hp1 y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, y6⟩
  · rintro (_ | j)
    · show (Dm y).shp = _; rw [hDm]
      exact congrArg (HShp.toShp eHub) dz1
    · show ((Ds j).pin hr1 hp1 y).shp = _; rw [hDs]; rfl
  · rintro (_ | j) x h
    · have h : (Dm y).av x (pin0 H) := h
      rw [hDm] at h
      refine colH_main ((pin_av.1 h).imp_left fun h => dz2 x y h)
    · have h : ((Ds j).pin hr1 hp1 y).av x (pin0 H) := h
      rw [hDs] at h
      exact cl (pin_av.1 h)
  · intro z; show (Dm y).load z = _; rw [hDm]
    refine (plus_load PB hr1 hp1 y s0 z).trans ?_
    rw [dz3]; simp only [dz8]; rw [← blS_loc]
  · intro j z; show (Ds j).load z = _; rw [hDs]; exact sbFamX_load pathB_ok hI0 hI h00 hU Q0 QU n0 j (far j) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z
  · show (Dm y).X₀ = _; rw [hDm]; exact dz5
  · intro j; show (Ds j).X₀ = _; rw [hDs]; rfl
  · show (Dm y).W = _; rw [hDm]; exact dz6
  · intro j; show (Ds j).W = _; rw [hDs]; rfl
  · show (Dm y).Done (pin0 H) _; rw [hDm]; exact y1
  · intro j
    refine Fam.pin_done ?_
    by_cases hj : j.1 < j₀
    · rw [if_pos hj]
      have h2 := (y2 j hj).weak (n' := n) (r' := r) (c' := c) (p₀' := p₂) (by positivity) (szn j) fn.nn fn.rr fn.cc fn.pp
      have h3 : (De j).weak (szn j) fn.nn fn.rr fn.cc fn.pp = Ds j := by
        rw [hDe j ⟨j.2, hj⟩, hDs]
        have hW : (fun (i : Fin n) z => ∃ h : i.1 < ne, winS H (Nw j) (sw j) (⟨i.1, h⟩ : Fin ne) z) = winS H (Nw j) (sw j) := by
          funext i z; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1.trans_le (fn.n1 j hj), h⟩⟩
        unfold Fam.weak sbFamX rowFamX
        congr 1
      rw [h3] at h2; exact h2
    · rw [if_neg hj]
      have h2 := y3 j j.2 (not_lt.1 hj)
      rw [hDl j j.2] at h2; exact h2
  · intro j x h
    have h : ((Cs j).pin hr1 hp1 y).av x (pin0 H) := h
    rw [hCs] at h
    exact cl (pin_av.1 h)
  · intro j; show ∀ ρ s, (Cs j).f ρ s = .no ∨ ∃ i, (Cs j).f ρ s = .lab 0 i; rw [hCs]
    intro ρ s
    rcases s with i | e | ⟨s, _⟩
    · exact .inr ⟨.inl i, rfl⟩
    · exact e.elim
    · exact s.elim
  · intro j; show Fintype.card (Cs j).Req = 1; rw [hCs]
    refine Fintype.card_eq_one_iff.2 ⟨.inl (), ?_⟩
    rintro (i | e | ⟨s, _⟩)
    · rfl
    · exact e.elim
    · exact s.elim
  · intro j z; show (Cs j).load z = _; rw [hCs]; exact sbFamX_load ctB_ok hI0c hIc h00 hU Q0 QU n2 j (far' j) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z
  · intro j; show (Cs j).X₀ = _; rw [hCs]; rfl
  · intro j; show (Cs j).W = _; rw [hCs]; rfl
  · intro j
    refine Fam.pin_done ?_
    by_cases hj : j.1 < j₀
    · rw [if_pos hj]
      have h2 := (y2' j hj).weak (n' := n) (r' := r) (c' := c) (p₀' := p₂) (by positivity) (szn j) fn.nn fn.rr fn.cc fn.pp
      have h3 : (Ce j).weak (szn j) fn.nn fn.rr fn.cc fn.pp = Cs j := by
        rw [hCe j ⟨j.2, hj⟩, hCs]
        have hW : (fun (i : Fin n) z => ∃ h : i.1 < ne, winT tg (Nw j) (sw j) (⟨i.1, h⟩ : Fin ne) z) = winT tg (Nw j) (sw j) := by
          funext i z; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1.trans_le (fn.n1 j hj), h⟩⟩
        unfold Fam.weak sbFamX rowFamX
        congr 1
      rw [h3] at h2; exact h2
    · rw [if_neg hj]
      have h2 := y3' j j.2 (not_lt.1 hj)
      rw [hCl j j.2] at h2; exact h2
  · intro h h2 h3 h4; exact (y4 h (mem_filter.2 ⟨mem_range.2 (by omega), h2, h3, h4⟩)).trans (Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, rep_colH pal hOK (mem_filter.1 hx).2 _⟩))
  · intro h h2 h3; exact (y5 h (mem_filter.2 ⟨mem_range.2 (by omega), h2, h3⟩)).trans (Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, rep_colH pal hOK (mem_filter.1 hx).2 _⟩))
end LargeTrees.LongChains

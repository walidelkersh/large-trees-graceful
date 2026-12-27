import LargeTrees.LongChains.Boundary.LongLengths
import LargeTrees.LongChains.Colouring.GoodOutcome
import LargeTrees.LongChains.Rows.FixedLinks
import LargeTrees.LongChains.Rows.WeakerFamilies
import LargeTrees.LongChains.Stage.Stage

/-!
# Classes 3/4: all families at once

`Outc`: conclusion of `good_outcome` for fixed constants. `Shp`: shape of a family (rows, unknowns, requests) without its law. `Fam.nil`: empty family.
**`fams_out`**: after `stage` there are families of the main rows and of the bundles on all scales, with the given shapes and loads, and one outcome that is good for all of them.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour Completion
open scoped Classical

/-- **Good outcomes exist** for these constants. -/
def Outc (ne re n r R U₀ T₁ : ℕ) (ce pe εe r₁ q ρ c₁ c p₀ ε r₀ εq zt : ℝ) : Prop := 0 < zt ∧
    ∀ {U H cut N b j₀ m : ℕ}, U₀ ≤ U → T₁ ≤ H → T₁ ≤ b → T₁ ≤ 2^j₀*U → 3*H ≤ 4*cut → 20*N ≤ H → ∀ {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
      {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Pal cut q P base col al →
      ∀ (Dz : Fam P H n r c p₀ b) (De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ)) (Dl : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ)) (k : K) (X₁ X₀ : Finset ℕ),
      Dz.Tame zt → (∀ j, (De j).Free ∧ (Dl j).Free) →
      (∀ h ∈ X₁, (U₀ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₁ ≤ al (0, z) k) →
      (∀ h ∈ X₀, (T₁ ≤ h ∧ 2*h ≤ H) ∧ ∀ z : Fin H, (2*h ≤ 5*z.1 ∧ 5*z.1 ≤ 3*h) ∨ (2*h ≤ 5*(H - z) ∧ 5*(H - z) ≤ 3*h) → r₀ ≤ al (0, z) k) →
      ∃ y : Tr2 H → A, Dz.Done y (ε*b) ∧ (∀ j < j₀, (De j).Done y (εe*(2^j*U : ℕ))) ∧ (∀ j < m, j₀ ≤ j → (Dl j).Done y (ε*(2^j*U : ℕ))) ∧
        (∀ h ∈ X₁, r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ (∀ h ∈ X₀, r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col k h x y).card) ∧ PoolGood cut R N ρ c₁ q εq (base y)

theorem outc_exists (ne re : ℕ) {ce pe εe r₁ : ℝ} (hre : 1 ≤ re) (hce : 1 ≤ ce) (hpe : 0 < pe) (hpe1 : pe ≤ 1) (hεe : 0 < εe) (hr₁ : 0 < r₁) : ∃ U₀ : ℕ, 1 ≤ U₀ ∧
    ∀ {q : ℝ}, 0 < q → q < 1/10000 → ∀ R, 1 ≤ R → ∃ ρ c₁ : ℝ, 0 < ρ ∧ 0 < c₁ ∧
    ∀ (n r : ℕ) {c p₀ ε r₀ εq : ℝ}, 1 ≤ r → 1 ≤ c → 0 < p₀ → p₀ ≤ 1 → 0 < ε → 0 < r₀ → 0 < εq → ∃ zt : ℝ, 0 < zt ∧ ∃ T₁ : ℕ, 1 ≤ T₁ ∧ Outc ne re n r R U₀ T₁ ce pe εe r₁ q ρ c₁ c p₀ ε r₀ εq zt := by
  obtain ⟨U₀, u0, h⟩ := good_outcome ne re hre hce hpe hpe1 hεe hr₁
  refine ⟨U₀, u0, fun hq hq' R hR => ?_⟩
  obtain ⟨ρ, c₁, h1, h2, h3⟩ := h hq hq' R hR
  refine ⟨ρ, c₁, h1, h2, fun n r c p₀ ε r₀ εq a1 a2 a3 a4 a5 a6 a7 => ?_⟩
  obtain ⟨zt, z0, T₁, t1, h4⟩ := h3 n r a1 a2 a3 a4 a5 a6 a7
  exact ⟨zt, z0, T₁, t1, z0, h4⟩

section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {H n r : ℕ} {c p₀ b : ℝ}

/-- **Empty family.** -/
def Fam.nil (P : I → Law A) (H n r : ℕ) (c p₀ : ℝ) {b : ℝ} (hb : 0 ≤ b) : Fam P H n r c p₀ b where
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
  cR := by simp only [Fintype.card_empty, Nat.cast_zero]; positivity
  cX := by simp only [card_empty, Nat.cast_zero]; positivity
  cQ := by simp
  p0 _ h := absurd h (not_mem_empty _)
  p1 _ h := absurd h (not_mem_empty _)
  dep _ h := absurd h (not_mem_empty _)
  mn _ h := absurd h (not_mem_empty _)
  txc _ h := absurd h (not_mem_empty _)
  few _ := by simp
  ind ρ := ρ.elim
  spr ρ := ρ.elim
  sup ρ := ρ.elim
  cap _ h := absurd h (not_mem_empty _)
end

variable {R J₀ E₀ St J E : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E]

/-- **Shapes of the families**: main rows `Z` with links `fx` to fixed labels, `n j` bundles `B` on the scale `j`. -/
def shpS (Z : Bulk R J₀ E₀ St) {L : ℕ} (hL : 0 < L) (fx : R → J₀ → Option ℤ) (q : ℕ) (B : Bun J E) (n : ℕ → ℕ) (mJ : ℕ) : Option (Fin mJ) → Shp
  | none => ⟨R, J₀ ⊕ (St × SV q L), RowQ E₀ J₀ St q L ⊕ J₀, fun ρ => Sum.elim ((Z.D ρ).f hL) (conR fx _ ρ)⟩
  | some j => ⟨Fin (n j), J ⊕ (Empty × SV 0 1), RowQ E J Empty 0 1, fun _ => B.toRow.f one_pos⟩

/-- Sizes of the families. -/
def szS (b U mJ : ℕ) : Option (Fin mJ) → ℝ
  | none => b
  | some j => ((2^j.1*U : ℕ) : ℝ)

/-- Palette keys. -/
def keyS (mJ : ℕ) : Option (Fin mJ) → Option (Option (Fin mJ))
  | none => none
  | some j => some (some j)

theorem keyS_inj (mJ : ℕ) : Function.Injective (keyS mJ) := fun k k' h => by
  cases k <;> cases k' <;> simp_all [keyS]

/-- `bn_le` for one scale. -/
theorem bn_le1 {κ : ℕ → ℝ} {X₀ X₁ : ℝ} {U b : ℕ} (hU : 0 < U) (k0 : ∀ j, 0 ≤ κ j) {r j : ℕ} (hr : 2*κ j ≤ r) : bn κ X₀ X₁ U b j ≤ r*(2^j*U) := by
  have h1 : (bn κ X₀ X₁ U b j : ℝ) ≤ κ j * tot U j := (div_le_iff₀ (tot_pos hU j)).1 (bn_eta1 hU k0 j)
  have h2 := mul_le_mul_of_nonneg_left (tot_le hU j) (k0 j)
  have h3 : κ j * (2*((2^j*U : ℕ) : ℝ)) ≤ r * ((2^j*U : ℕ) : ℝ) := by rw [← mul_assoc, mul_comm (κ j) 2]; exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
  exact_mod_cast (h1.trans h2).trans h3

/-- Windows of long lengths of the width `s`. -/
def winS (H N s : ℕ) {n : ℕ} (i : Fin n) (z : Fin 4 × Fin H) : Prop := i.1 < N ∧ z.1 = 3 ∧ i.1*s ≤ H - z.2.1 ∧ H - z.2.1 < (i.1+1)*s

/-- **Constants of the families.** `ne, re, ce, pe` for the scales `j < j₀`, `n, r, c, p₀` for all. -/
structure FamNum (Z : Bulk R J₀ E₀ St) (B : Bun J E) (ne re n r u b I σ q L U A mJ j₀ s₁ Nb : ℕ) (Nw Qf : ℕ → ℕ) (kf ff : ℕ → ℝ) (ce pe c p₀ : ℝ) (P₀ P₁ : Law (Fin (20*(u*b)))) : Prop where
  ne1 : 1 ≤ ne
  nn : ne ≤ n
  rr : re ≤ r
  cc : ce ≤ c
  pp : p₀ ≤ pe
  re1 : 112 ≤ re
  ce1 : 1 ≤ ce
  m0 : ∀ x, P₀.mass x ≤ 1/b
  m1 : ∀ x, P₁.mass x ≤ 1/b
  hinj : ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → (Z.D ρ).ed e = some ((i, σ), (j, τ)) → (Z.D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))
  cR : (Fintype.card R : ℝ) ≤ r*b
  cu : 160*u ≤ r
  cS : 10*(2*2^L)^Fintype.card St ≤ c
  cQ : Fintype.card J₀ + (Fintype.card J₀ + (Fintype.card E₀ + Fintype.card St * (Fintype.card (SV q L) + (Fintype.card (SL q L) + 1)))) ≤ r
  k1 : ∀ j < j₀, 2*kf j ≤ re
  k2 : ∀ j, 2*kf j ≤ r
  σU : σ ≤ s₁*U
  rA : 64*A + 16*s₁ ≤ re
  rJ : Fintype.card J + Fintype.card E ≤ re
  Q1 : ∀ j < j₀, ((2^j*U : ℕ) : ℝ) ≤ ce*Qf j
  Q2 : ∀ j, ((2^j*U : ℕ) : ℝ) ≤ c*Qf j
  f1 : ∀ j < j₀, pe ≤ ff j
  f2 : ∀ j, p₀ ≤ ff j
  n1 : ∀ j < j₀, Nw j ≤ ne
  n2 : ∀ j, Nw j ≤ n
  n3 : Nb ≤ n

variable {ne re n r N mJ j₀ s₁ Nb Rk U₀ T₁ : ℕ} {Nw : ℕ → ℕ} {sw : ℕ → ℕ} {sb : ℕ} {ce εe c₁ ρ c εD εq : ℝ}
  {H I σ u b T m q L g U A : ℕ} {Qf : ℕ → ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {Z : Bulk R J₀ E₀ St} {B : Bun J E} {P₀ P₁ : Law (Fin (20*(u*b)))}
  {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

set_option maxHeartbeats 1600000 in
/-- **All families and one good outcome.** -/
theorem fams_out (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hI : I + 2*σ = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (okB : B.Ok A) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (nu : StageNum Z B u b T H I σ m q L g U A Qf kf ff θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD) (fn : FamNum Z B ne re n r u b I σ q L U A mJ j₀ s₁ Nb Nw Qf kf ff ce pe c p₀ P₀ P₁)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) (hZ : ∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) (hF : ∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω)
    {zt : ℝ} (go : Outc ne re n r Rk U₀ T₁ ce pe εe r₁ q' ρ c₁ c p₀ εD r₀ εq zt) (hr : r₀ ≤ r₁) (hεe : 0 ≤ εe) (g1 : U₀ ≤ U) (g2 : T₁ ≤ H) (g3 : T₁ ≤ b) (g4 : T₁ ≤ 2^j₀*U) (g5 : 3*H ≤ 4*(16*(u*b))) (g6 : 20*N ≤ H)
    (le1 : ∀ z k, alo mJ (bkS u b T H) (Z.load hu hb hH hw hL m θ Zs F) (B.al U Qf (eta U (bn kf X₀ X₁ U b)) I σ ff) p₀ (rsv T (20*(u*b)) r₀ r₁) z k ≤ 1)
    {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω} {base : (Tr2 H → Ω) → Completion.Draw H → Hue} {col : Fin 4 × Fin H → (Tr2 H → Ω) → Option (Option (Option (Fin mJ)))}
    (pal : Pal (16*(u*b)) q' P base col (alo mJ (bkS u b T H) (Z.load hu hb hH hw hL m θ Zs F) (B.al U Qf (eta U (bn kf X₀ X₁ U b)) I σ ff) p₀ (rsv T (20*(u*b)) r₀ r₁)))
    (tr : ∃ tz, Trl col (fun _ => none) tz) {fx : R → J₀ → Option ℤ} (ct : Cts u b T H fx (fun _ => none) p₀ c zt) :
    ∃ (D : ∀ k : Option (Fin mJ), Fam P H n r c p₀ (szS b U mJ k)) (y : Tr2 H → Ω), (∀ k, (D k).shp = shpS Z hL fx q B (bn kf X₀ X₁ U b) mJ k) ∧ (∀ k x y, (D k).av x y → col x y = some (keyS mJ k)) ∧
      ((∀ z, Z.load hu hb hH hw hL m θ Zs F z ≤ (D none).load z) ∧ ∀ d : Fin H, T + 20*(u*b) ≤ d.1 → (D none).load (3, d) = 0) ∧ (∀ j z, (D (some j)).load z = B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) ∧
      (D none).X₀ = bkS u b T H ∧ (∀ j, (D (some j)).X₀ = univ.filter fun z => 0 < B.loadS U Qf (eta U (bn kf X₀ X₁ U b)) I σ j z) ∧
      (D none).W = winS H Nb sb ∧ (∀ j : Fin mJ, (D (some j)).W = winS H (Nw j) (sw j)) ∧
      (D none).Done y (εD*b) ∧ (∀ j : Fin mJ, (D (some j)).Done y ((if j.1 < j₀ then εe else εD)*(2^j.1*U : ℕ))) ∧
      (∀ h, U₀ ≤ h → 2*h ≤ H → 3*h < 5*T → r₁^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card) ∧ (∀ h, T₁ ≤ h → 2*h ≤ H → r₀^2/60*h ≤ ((RS h).filter fun x => RepOk col (some none) h x y).card) ∧
      PoolGood (16*(u*b)) Rk N ρ c₁ q' εq (base y) := by
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = bn kf X₀ X₁ U b := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al, al = alo mJ (bkS u b T H) (Z.load hu hb hH hw hL m θ Zs F) (B.al U Qf (eta U (bn kf X₀ X₁ U b)) I σ ff) p₀ (rsv T (20*(u*b)) r₀ r₁) := ⟨_, rfl⟩
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have hU := nu.U1
  have hI0 : 0 < I := by have := nu.bT; omega
  have h00 : 0 < H := by omega
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have Q0 : ∀ j, 0 < Qf j := fun j => (nu.all j).2.1.1
  have QU : ∀ j, Qf j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  have far : ∀ j, 0 < n0 j → 6*(A*(2^j*U)) + 1 < I := fun j h => not_le.1 fun h2 => by rw [hn0, bn_far X00 nu.X2 hb nu.A1 nu.X6 h2] at h; exact lt_irrefl _ h
  have szn : ∀ j : ℕ, (0:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  have n1 : 1 ≤ n := fn.ne1.trans fn.nn
  rw [← hal] at pal le1
  rw [← hn0]
  -- allotments of the scales
  have capB : ∀ (p : ℝ) (j : Fin mJ), p ≤ ff j → ∀ z, 0 < B.loadS U Qf (eta U n0) I σ j z → B.loadS U Qf (eta U n0) I σ j z ≤ al z (some (some j)) ∧ p ≤ al z (some (some j)) ∧ al z (some (some j)) ≤ 1 := fun p j hp z hz => by
    have h2 : al z (some (some j)) = B.loadS U Qf (eta U n0) I σ j z + ff j := by rw [hal, hn0]; rw [hn0] at hz; exact if_pos hz
    exact ⟨by rw [h2]; linarith [(nu.all j).2.2.2.1], by rw [h2]; linarith, le1 _ _⟩
  -- the families
  obtain ⟨tz, tr⟩ := tr
  obtain ⟨Dz, dz1, dz2, dz3, dz4, dz5, dz6, dz7⟩ := bulk_con hu hb hH hw pal none tr ct hL ok h0 h1 hs hP₀ z0 fn.m0 fn.m1 hZ hF fn.hinj (fun _ => (⟨0, n1⟩ : Fin n)) (winS H Nb sb) fn.cR fn.cu fn.cS fn.cQ (fn.re1.trans fn.rr) (by have := mul_assoc 20 u b; omega)
      (fun z _ => le1 _ _) (fun z hz => by rw [hal]; show _ ≤ if z ∈ bkS u b T H then _ else _; rw [if_pos hz]) nu.p0
  obtain ⟨Ds, hDs⟩ : ∃ Ds : ∀ j : Fin mJ, Fam P H n r c p₀ ((2^j.1*U : ℕ) : ℝ), ∀ j, Ds j = bdFam okB hI0 hI h00 hU Q0 QU n0 j (far j) pal (some (some j)) (⟨0, n1⟩ : Fin n) (winS H (Nw j) (sw j)) nu.A1
      (by rw [hn0]; exact bn_le hU k0 fn.k2 j) fn.σU (fn.rA.trans fn.rr) (fn.rJ.trans fn.rr) (fn.re1.trans fn.rr) (fn.ce1.trans fn.cc) (fn.Q2 j) (capB p₀ j (fn.f2 j)) := ⟨_, fun j => rfl⟩
  obtain ⟨De, hDe, hDe'⟩ : ∃ De : ∀ j : ℕ, Fam P H ne re ce pe ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ ∧ j < j₀), De j = bdFam okB hI0 hI h00 hU Q0 QU n0 j (far j) pal (some (some ⟨j, h.1⟩)) (⟨0, fn.ne1⟩ : Fin ne) (winS H (Nw j) (sw j)) nu.A1
      (by rw [hn0]; exact bn_le1 hU k0 (fn.k1 j h.2)) fn.σU fn.rA fn.rJ fn.re1 fn.ce1 (fn.Q1 j h.2) (capB pe ⟨j, h.1⟩ (fn.f1 j h.2))) ∧ ∀ (j : ℕ) (_ : ¬ (j < mJ ∧ j < j₀)), De j = Fam.nil P H ne re ce pe (szn j) := ⟨fun j => if h : j < mJ ∧ j < j₀ then _ else Fam.nil P H ne re ce pe (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  obtain ⟨Dl, hDl, hDl'⟩ : ∃ Dl : ∀ j : ℕ, Fam P H n r c p₀ ((2^j*U : ℕ) : ℝ), (∀ (j : ℕ) (h : j < mJ), Dl j = Ds ⟨j, h⟩) ∧ ∀ (j : ℕ) (_ : ¬ j < mJ), Dl j = Fam.nil P H n r c p₀ (szn j) := ⟨fun j => if h : j < mJ then Ds ⟨j, h⟩ else Fam.nil P H n r c p₀ (szn j), fun j h => dif_pos h, fun j h => dif_neg h⟩
  have rs : ∀ (z : Fin H) , r₀ ≤ al (0, z) (some none) ∧ (z.1 < T ∨ T + 20*(u*b) ≤ z.1 → r₁ ≤ al (0, z) (some none)) := fun z => by
    have h2 : al (0, z) (some none) = rsv T (20*(u*b)) r₀ r₁ z := by
      rw [hal]; show (if ((0 : Fin 4), z).1 = 0 then rsv T (20*(u*b)) r₀ r₁ z else 0) = _; exact if_pos rfl
    rw [h2]; unfold rsv
    split_ifs with h3
    · exact ⟨le_rfl, fun h4 => by omega⟩
    · exact ⟨hr, fun _ => le_rfl⟩
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := go.2 (m := mJ) g1 g2 g3 g4 g5 g6 pal Dz De Dl (some none) ((range H).filter fun h => U₀ ≤ h ∧ 2*h ≤ H ∧ 3*h < 5*T) ((range H).filter fun h => T₁ ≤ h ∧ 2*h ≤ H)
    dz7 (fun j => ⟨by
      by_cases h : j < mJ ∧ j < j₀
      · rw [hDe j h]; exact fun _ => B.toRow.f_fix one_pos
      · rw [hDe' j h]; exact fun ρ => ρ.elim, by
      by_cases h : j < mJ
      · rw [hDl j h, hDs]; exact fun _ => B.toRow.f_fix one_pos
      · rw [hDl' j h]; exact fun ρ => ρ.elim⟩)
    (fun h hh => by obtain ⟨_, h2, h3, h4⟩ := mem_filter.1 hh; exact ⟨⟨h2, h3⟩, fun z hz => (rs z).2 (by have := z.2; omega)⟩) (fun h hh => by obtain ⟨_, h2, h3⟩ := mem_filter.1 hh; exact ⟨⟨h2, h3⟩, fun z hz => (rs z).1⟩)
  refine ⟨fun k => match k with | none => Dz | some j => Ds j, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, y1, ?_, ?_, ?_, y6⟩
  · rintro (_ | j)
    · exact dz1
    · show (Ds j).shp = _; rw [hDs]; rfl
  · rintro (_ | j) x y'
    · exact dz2 x y'
    · show (Ds j).av x y' → _; rw [hDs]; exact id
  · exact ⟨dz3, dz4⟩
  · intro j z; show (Ds j).load z = _; rw [hDs]; exact bdFam_load okB hI0 hI h00 hU Q0 QU n0 j (far j) pal _ _ _ _ _ _ _ _ _ _ _ _ z
  · exact dz5
  · intro j; show (Ds j).X₀ = _; rw [hDs]; rfl
  · exact dz6
  · intro j; show (Ds j).W = _; rw [hDs]; rfl
  · intro j
    show (Ds j).Done y _
    by_cases hj : j.1 < j₀
    · rw [if_pos hj]
      have h2 := (y2 j hj).weak (n' := n) (r' := r) (c' := c) (p₀' := p₀) (by positivity) (szn j) fn.nn fn.rr fn.cc fn.pp
      have h3 : (De j).weak (szn j) fn.nn fn.rr fn.cc fn.pp = Ds j := by
        rw [hDe j ⟨j.2, hj⟩, hDs]
        have hW : (fun (i : Fin n) z => ∃ h : i.1 < ne, winS H (Nw j) (sw j) (⟨i.1, h⟩ : Fin ne) z) = winS H (Nw j) (sw j) := by
          funext i z; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1.trans_le (fn.n1 j hj), h⟩⟩
        unfold Fam.weak bdFam rowFam
        congr 1
      rw [h3] at h2; exact h2
    · rw [if_neg hj]
      have h2 := y3 j j.2 (not_lt.1 hj)
      rw [hDl j j.2] at h2; exact h2
  · intro h h2 h3 h4; exact y4 h (mem_filter.2 ⟨mem_range.2 (by omega), h2, h3, h4⟩)
  · intro h h2 h3; exact y5 h (mem_filter.2 ⟨mem_range.2 (by omega), h2, h3⟩)

end LargeTrees.LongChains

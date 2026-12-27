import LargeTrees.LongChains.Stage.GeneralBoundary
import LargeTrees.LongChains.Stage.Stage

/-!
# Class 4: capacities for the balance with hub links

**`stage_caps`**: main rows, strings, pools, reserve and the boundary families fit together, for any loads `lb` of the main rows that stay below those of the bulk `Z`; the lengths may exceed the bound of `bk_len` by `p₀/2`. With `Z.ph` for `Z` this gives room for the hub links.
Last part: at a label the main rows also leave room for the whole bound `ζL * ulE + ζL * la` of the boundary loads, also where these are smaller (coin of the contacts).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Place LargeTrees.Completion
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Bound of `bk_len` for the length `d`. -/
def lenU (Z : Bulk R J₀ E₀ St) (nd : ℕ → ℝ) (u b q L m : ℕ) (θ : ℝ) (w : ℕ → ℝ) (P₁ : Law (Fin (20*(u*b)))) (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))) (d : ℕ) : ℝ :=
  itp b nd d + 2*Fintype.card Z.Ed/b^2 + itp b (Z.anod m θ w u b) d +
    Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2)))

variable {H u b T m q L g Nc mJ : ℕ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {Z : Bulk R J₀ E₀ St} {P₀ P₁ : Law (Fin (20*(u*b)))} {ls : ℕ → Fin 4 × Fin H → ℝ} {ff : ℕ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Capacities for general loads.** -/
theorem stage_caps (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) {nd : ℕ → ℝ} (fit : Z.Fit nd u b m T H θ X₀ X₁ Ae Ce τ e₃ κ e) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (nu : GenNum Z u b T H m q L g Nc θ Bw ω X₀ X₁ Ae Ce τ e₃ Θ Ξ α G κ e p₁ K C₀ q' p₀ pe r₀ r₁ la lo ρ₀ ζL ζD v₀ v₁ ε sL sD) (bd : Bnd u b T H mJ Nc X₀ X₁ ls ff ζL ζD la lo p₀ pe)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T + 9*(u*b) ≤ x.1 → x.1 ≤ T + 11*(u*b) → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x) :
    ∃ (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))),
      (∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) ∧ (∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) ∧
      (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) ∧ (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) ∧
      (∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) ∧ (∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) ∧
      (∀ d < 20*(u*b), 16*(u*b) < d → itp b nd d + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζD) d) ∧
      ∀ lb : Fin 4 × Fin H → ℝ, (∀ z, 0 ≤ lb z) → (∀ z, z.1 ≠ 3 → lb z ≤ Z.load hu hb hH hw hL m θ Zs F z) → (∀ d : Fin H, 1 ≤ d.1 → d.1 < 20*(u*b) → lb (3, d) ≤ lenU Z nd u b q L m θ (baseW (20*u) X₀ X₁) P₁ Zs F d + p₀/2) →
        (∀ d : Fin H, 20*(u*b) < d.1 → lb (3, d) ≤ p₀/2) →
        (∀ x : Fin H, Lw mJ (bkS u b T H) lb (alG ls ff) (0, x) + (Lc mJ (bkS u b T H) lb (alG ls ff) x + Lc mJ (bkS u b T H) lb (alG ls ff) (H-x) + Lc mJ (bkS u b T H) lb (alG ls ff) (H-1-x)) + 4*p₀ + rsv T (20*(u*b)) r₀ r₁ x + (uProb q' x + pProb q' x) ≤ 1) ∧
        (∀ x : Fin H, Lw mJ (bkS u b T H) lb (alG ls ff) (1, x) + p₀ ≤ 0.001) ∧ (∀ x : Fin H, (2, x) ∈ bkS u b T H → lb (2, x) + p₀ ≤ uProb q' x) ∧
        (∀ d : Fin H, Lw mJ (bkS u b T H) lb (alG ls ff) (3, d) + p₀/2 + (if d.1 ≤ 16*(u*b) then dProb q' d else 0) ≤ 1) ∧
        ∀ x : Fin H, (0, x) ∈ bkS u b T H → lb (0, x) + (Lc mJ (bkS u b T H) lb (alG ls ff) x + Lc mJ (bkS u b T H) lb (alG ls ff) (H-x) + Lc mJ (bkS u b T H) lb (alG ls ff) (H-1-x)) + r₀ + (uProb q' x + pProb q' x) + (ζL * ulE (20*u) X₀ X₁ b T x + ζL*la + 4*ρ₀) ≤ 1 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hub := Nat.mul_pos hu hb
  have hN : 1 ≤ 20*u := by omega
  have eM : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have pe0 : 0 ≤ pe := nu.p0.trans nu.pe0
  have N0 : (0:ℝ) ≤ Nc := Nat.cast_nonneg _
  have ρ1 : p₀ ≤ ρ₀ := by rw [nu.ρe]; nlinarith [nu.p0]
  have ρ0 : 0 ≤ ρ₀ := nu.p0.trans ρ1
  have rE : (Nc:ℝ)*p₀ = ρ₀ - p₀ := by rw [nu.ρe]; ring
  have la0 := nu.la0
  have ζL0 := nu.L0
  have ζD0 := nu.D0
  -- total loads as functions of natural numbers
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℕ → ℝ, Bd = fun x => if h : x < H then ∑ j ∈ range mJ, ls j (3, ⟨x, h⟩) else 0 := ⟨_, rfl⟩
  have Bd1 (x : Fin H) : Bd x = ∑ j ∈ range mJ, ls j (3, x) := by rw [hBd]; exact dif_pos x.2
  have Bd0 (x) : 0 ≤ Bd x := by rw [hBd]; dsimp only; split_ifs; exacts [sum_nonneg fun j _ => bd.nn _ _, le_rfl]
  have BL (d : ℕ) (hd : d < 20*(u*b)) : Bd d ≤ ζD * itp b (uwE (20*u) X₀ X₁) d + ζD*la := by
    have h := bd.len ⟨d, by omega⟩ hd
    rwa [← Bd1] at h
  have uw1 (d : ℕ) : itp b (uwE (20*u) X₀ X₁) d ≤ 1 := by
    have h : ∀ D, uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
    exact itp_leC hb (h _) (h _)
  have r2 := nu.o2
  rw [nu.v₁e] at r2
  have q00 := nu.q0
  obtain ⟨vl, hvl⟩ : ∃ vl : ℕ → ℝ, vl = fun y => if y < 20*(u*b) then 1 - plU q' H (T+y) - (ζL * ulE (20*u) X₀ X₁ b T (T+y) + ζL*la) - r₀ - 4*ρ₀ else 1 := ⟨_, rfl⟩
  obtain ⟨vd, hvd⟩ : ∃ vd : ℕ → ℝ, vd = fun d => 1 - plD q' H d - Bd d - ρ₀ := ⟨_, rfl⟩
  have ul0 (x) : 0 ≤ ulE (20*u) X₀ X₁ b T x := by unfold ulE; split_ifs; exacts [(ul_mem _ _).1, zero_le_one]
  have hv : ∀ j < 20*u, ∀ r < b, 1 - v₀ - ζL * ul (20*u) X₀ X₁ j ≤ vl (j*b+r) := fun j hj r hr => by
    have h2 : j*b + r < 20*(u*b) := by have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj); rw [Nat.succ_mul, eM] at this; omega
    rw [hvl]; dsimp only; rw [if_pos h2, nu.v₀e, ulE_at hj hr]
    linarith [(plU_le nu.H20 nu.q0 (T+(j*b+r))).2]
  have hv1 : ∀ x, vl x ≤ 1 := fun x => by
    rw [hvl]; dsimp only
    split_ifs
    · linarith [(plU_le nu.H20 nu.q0 (T+x)).1, mul_nonneg ζL0 (ul0 (T+x)), mul_nonneg ζL0 la0, nu.r0]
    · exact le_rfl
  have hvs : (20*(u*b) : ℕ) - sL ≤ ∑ x ∈ range (20*(u*b)), vl x := by
    have e1 : ∑ x ∈ range (20*(u*b)), vl x = (20*(u*b) : ℕ) - (∑ y ∈ range (20*(u*b)), plU q' H (T+y) + ∑ y ∈ range (20*(u*b)), (ζL * ulE (20*u) X₀ X₁ b T (T+y) + ζL*la) + (20*(u*b) : ℕ)*(r₀ + 4*ρ₀)) := by
      have e0 : ∀ y ∈ range (20*(u*b)), vl y = 1 - plU q' H (T+y) - (ζL * ulE (20*u) X₀ X₁ b T (T+y) + ζL*la) - r₀ - 4*ρ₀ := fun y hy => by rw [hvl]; exact if_pos (mem_range.1 hy)
      rw [sum_congr rfl e0]
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; ring
    have e2 : ∑ y ∈ range (20*(u*b)), plU q' H (T+y) ≤ 8*(q'*H) := by
      refine (sum_win (g := fun x : Fin H => uProb q' x + pProb q' x) (fun x => by unfold plU; rw [dif_pos x.2]) (fun x => ?_) (by omega)).trans ?_
      · have h1 := uProb_bounds nu.H20 nu.q0 x; have h2 := pProb_bounds nu.H20 nu.q0 x
        have h3 : 0 ≤ q'/20^5 := by positivity
        show 0 ≤ uProb q' x + pProb q' x; linarith
      · rw [sum_add_distrib]; linarith [uProb_sum (n := H) nu.q0.le, pProb_sum (n := H) nu.q0.le]
    have e3 : ∑ y ∈ range (20*(u*b)), (ζL * ulE (20*u) X₀ X₁ b T (T+y) + ζL*la) ≤ ζL*(b*(2*X₁+3)/2) + (20*(u*b) : ℕ)*(ζL*la) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have h3 := ulE_sum (T := T) hb X00 nu.X2 hN
      rw [eM] at h3
      linarith [mul_le_mul_of_nonneg_left h3 ζL0]
    rw [e1, nu.sLe]
    have e4 : (ζL*la + r₀ + 4*ρ₀)*((20*(u*b) : ℕ):ℝ) = (20*(u*b) : ℕ)*(ζL*la) + (20*(u*b) : ℕ)*(r₀ + 4*ρ₀) := by ring
    rw [e4]; linarith
  have short (d : ℕ) (hd : d ≤ 16*(u*b)) : Bd d ≤ ζD*la := by
    have h := BL d (by omega)
    rwa [uwE_short hb hu X00 nu.X2 nu.bal.len.X4 hd, mul_zero, zero_add] at h
  have hd : ∀ d, 1 ≤ d → d ≤ 16*(u*b) → 1 - v₁ ≤ vd d ∧ vd d ≤ 1 := fun d d1 d2 => by
    rw [hvd, nu.v₁e]; dsimp only
    constructor
    · linarith [short d d2, (plD_le nu.H20 nu.q0 d).2]
    · linarith [(plD_le nu.H20 nu.q0 d).1, Bd0 d]
  have hds : (16*(u*b) : ℕ) - sD ≤ ∑ d ∈ Ico 1 (16*(u*b)+1), vd d := by
    have e0 : ((16*(u*b)+1-1 : ℕ):ℝ) = (16*(u*b) : ℕ) := by rw [Nat.add_sub_cancel]
    have e1 : ∑ d ∈ Ico 1 (16*(u*b)+1), vd d = (16*(u*b) : ℕ) - (∑ d ∈ Ico 1 (16*(u*b)+1), plD q' H d + ∑ d ∈ Ico 1 (16*(u*b)+1), Bd d + (16*(u*b) : ℕ)*ρ₀) := by
      rw [hvd]; simp only [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; rw [e0]; ring
    have e2 : ∑ d ∈ Ico 1 (16*(u*b)+1), plD q' H d ≤ 7*(q'*H) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact (sum_win (g := fun x : Fin H => dProb q' x) (fun x => by unfold plD; rw [dif_pos x.2]) (fun x => (dProb_le nu.H20 nu.q0 x).1) (by omega)).trans (dProb_sum nu.q0.le)
    have e3 : ∑ d ∈ Ico 1 (16*(u*b)+1), Bd d ≤ (16*(u*b) : ℕ)*(ζD*la) := by
      refine (sum_le_card_nsmul _ _ _ fun d hd => short d (by have := mem_Ico.1 hd; omega)).trans_eq ?_
      rw [Nat.card_Ico, nsmul_eq_mul, e0]
    rw [e1, nu.sDe]
    have e4 : (ζD*la + ρ₀)*((16*(u*b) : ℕ):ℝ) = (16*(u*b) : ℕ)*(ζD*la) + (16*(u*b) : ℕ)*ρ₀ := by ring
    rw [e4]; linarith
  obtain ⟨Zs, F, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := bulk_fit (P₀ := P₀) (P₁ := P₁) hu hb hH hw ok fit h0 h1 hs X00 nu.X2 nu.bal hP₀ hP₁ hp hv hv1 hvs hd hds
  refine ⟨Zs, F, z1, z2, z3, z4, z5, z6, z9, fun lb lb0 B0 B3 B4 => ?_⟩
  -- slots of the main rows
  have mS (c : Fin 4) (x : Fin H) : (c, x) ∈ bkS u b T H ↔ (if c = 0 then T ≤ x.1 ∧ x.1 < T + 20*(u*b) else if c = 1 then (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ Val H x else if c = 2 then T + 9*(u*b) ≤ x.1 ∧ x.1 ≤ T + 11*(u*b) else (1 ≤ x.1 ∧ x.1 ≠ 20*(u*b)) ∧ x.1 < 20*(u*b) + T) :=
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have mS0 (x : Fin H) : (0, x) ∈ bkS u b T H ↔ T ≤ x.1 ∧ x.1 < T + 20*(u*b) := by rw [mS, if_pos rfl]
  have mS1 (x : Fin H) : (1, x) ∈ bkS u b T H ↔ (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ Val H x := by rw [mS, if_neg (by decide), if_pos rfl]
  have mS2 (x : Fin H) : (2, x) ∈ bkS u b T H ↔ T + 9*(u*b) ≤ x.1 ∧ x.1 ≤ T + 11*(u*b) := by rw [mS, if_neg (by decide), if_neg (by decide), if_pos rfl]
  have mS3 (x : Fin H) : (3, x) ∈ bkS u b T H ↔ (1 ≤ x.1 ∧ x.1 ≠ 20*(u*b)) ∧ x.1 < 20*(u*b) + T := by rw [mS, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  -- centres of the main rows
  obtain ⟨kc, hkc⟩ : ∃ kc : ℕ → ℝ, kc = fun y => if h : y < H then (if (1, ⟨y, h⟩) ∈ bkS u b T H then lb (1, ⟨y, h⟩) else 0) else 0 := ⟨_, rfl⟩
  obtain ⟨ba, hba⟩ : ∃ ba : ℕ → Fin 4 × Fin H → ℝ, ba = alG ls ff := ⟨_, rfl⟩
  have ba0 (j z) : 0 ≤ ba j z := by rw [hba]; unfold alG; split_ifs; exacts [add_nonneg (bd.nn _ _) (bd.f0 _), le_rfl]
  have baz {j z} (h : ls j z = 0) : ba j z = 0 := by rw [hba]; unfold alG; rw [if_neg (by rw [h]; exact lt_irrefl _)]
  have Lc_le (y : ℕ) : Lc mJ (bkS u b T H) lb ba y ≤ kc y := by
    rw [hkc]; unfold Lc Lw; dsimp only
    split_ifs
    · rw [sum_eq_zero fun j _ => baz (bd.c1 j _), add_zero]
    · rw [sum_eq_zero fun j _ => baz (bd.c1 j _), add_zero]
    · exact le_rfl
  have cenS (y : ℕ) : kc y ≤ ∑ p : Z.V 1, den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) y := by
    have nn : 0 ≤ ∑ p : Z.V 1, den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) y := sum_nonneg fun p _ => den_nn hw (by omega) hb h0 h1 hs (ok.k2 _ _).1 _ _
    rw [hkc]; dsimp only
    split_ifs with h h'
    · exact (B0 _ (show ¬ (1 : Fin 4) = 3 by decide)).trans (load1 hu hb hH hw ok h0 h1 hs hL _).le
    · exact nn
    · exact nn
  have cenO (y : ℕ) (hy : ¬ (T < y ∧ y < T + 20*(u*b))) : kc y = 0 := by
    rw [hkc]; dsimp only
    split_ifs with h h'
    · exact absurd ((mS1 _).1 h').1 hy
    · rfl
    · rfl
  rw [← hba]
  have H20 := nu.H20
  have pp := nu.p0
  have win (x : Fin H) (hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)) : lb (0, x) + (kc x + kc (H-x) + kc (H-1-x)) + r₀ + (uProb q' x + pProb q' x) + (ζL * ulE (20*u) X₀ X₁ b T x + ζL*la + 4*ρ₀) ≤ 1 := by
    have hp1 : plU q' H x = uProb q' x + pProb q' x := by unfold plU; rw [dif_pos x.2]
    have ex : T + (x.1 - T) = x.1 := by omega
    have h2 := z7 (x-T) (by omega)
    rw [hvl] at h2; dsimp only at h2
    rw [if_pos (by omega), ex, hp1] at h2
    have hb0 := B0 (0, x) (show ¬ (0 : Fin 4) = 3 by decide)
    rw [load0 hu hb hH hw ok h0 h1 hs hL z3 hx] at hb0
    unfold Bulk.cov at h2
    rw [sum_add_distrib, sum_add_distrib] at h2
    linarith [cenS x, cenS (H-x), cenS (H-1-x)]
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun d => ?_, fun x hx => by linarith [win x ((mS0 x).1 hx), Lc_le x, Lc_le (H-x), Lc_le (H-1-x)]⟩
  · -- labels
    have hp1 : plU q' H x = uProb q' x + pProb q' x := by unfold plU; rw [dif_pos x.2]
    have hx2 := x.2
    have a1 := Lc_le x
    have a2 := Lc_le (H-x)
    have a3 := Lc_le (H-1-x)
    unfold Lw
    by_cases hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)
    · have a0 := alG_sum (ff := ff) (z := ((0, x) : Fin 4 × Fin H)) (fun j => bd.nn j _) (bd.cnt _) nu.p0 fun j => bd.labf j x hx.1 hx.2
      rw [rE, ← hba] at a0
      have hr : rsv T (20*(u*b)) r₀ r₁ x = r₀ := if_pos hx
      rw [if_pos ((mS0 x).2 hx), hr]
      linarith [win x hx, bd.lab x hx.1 hx.2]
    · have a0 := alG_sum (ff := ff) (z := ((0, x) : Fin 4 × Fin H)) (fun j => bd.nn j _) (bd.cnt _) pe0 fun j _ => bd.fe j
      rw [cenO x (by omega)] at a1; rw [cenO (H-x) (by omega)] at a2; rw [cenO (H-1-x) (by omega)] at a3
      rw [← hba] at a0
      have hr : rsv T (20*(u*b)) r₀ r₁ x = r₁ := if_neg hx
      rw [if_neg fun h => hx ((mS0 x).1 h), hr]
      have h3 := bd.out x hx
      have h4 := nu.out
      have h5 : 0 ≤ (Nc:ℝ)*pe := mul_nonneg N0 pe0
      rw [add_mul, one_mul] at h4
      linarith [(plU_le nu.H20 nu.q0 x).2, nu.pe0]
  · -- centres
    have h2 : (if (1, x) ∈ bkS u b T H then lb (1, x) else 0) ≤ Fintype.card (Z.V 1) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) := by
      have hW : 0 < tw (20*u) X₀ X₁ := by
        have h3 := (tw_bounds X00 nu.X2 hN).1; have h4 := nu.bal.len.X4
        have u1 : (1:ℝ) ≤ u := by exact_mod_cast hu
        push_cast at h3; linarith
      have h5 : ∑ p : Z.V 1, den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) x ≤ Fintype.card (Z.V 1) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) := by
        refine (sum_le_card_nsmul _ _ _ fun p _ => den_le hu hb hw h0 h1 hs hW (ok.k2 _ _) _ _).trans_eq ?_
        rw [card_univ, nsmul_eq_mul]
      have h6 := cenS x
      rw [hkc] at h6; dsimp only at h6; rw [dif_pos x.2] at h6
      exact h6.trans h5
    unfold Lw
    rw [sum_eq_zero fun j _ => baz (bd.c1 j x), add_zero]
    linarith [nu.pe0, nu.ce]
  · have h2 := (mS2 x).1 hx
    have hb2 := B0 (2, x) (show ¬ (2 : Fin 4) = 3 by decide)
    rw [load2 hu hb hH hw ok h0 h1 hs hL z3 (by omega)] at hb2
    exact (add_le_add_right hb2 _).trans (hE x h2.1 h2.2)
  · -- lengths
    have hdH := d.2
    unfold Lw
    have hpd : plD q' H d = dProb q' d := by unfold plD; rw [dif_pos d.2]
    have hpd' := dProb_le nu.H20 nu.q0 d
    by_cases hdw : d.1 < 20*(u*b)
    swap
    · -- long lengths
      have z0 : (if (3, d) ∈ bkS u b T H then lb (3, d) else 0) ≤ p₀/2 := by
        split_ifs with h
        · have h' := ((mS3 d).1 h).1.2
          exact B4 d (by omega)
        · linarith
      rw [if_neg (by omega : ¬ d.1 ≤ 16*(u*b)), add_zero]
      obtain ⟨f, f0, h2, h3⟩ := bd.lng d (by omega)
      have a0 := alG_sum (ff := ff) (z := ((3, d) : Fin 4 × Fin H)) (fun j => bd.nn j _) (bd.cnt _) f0 h2
      rw [← hba] at a0; linarith
    have a0 := alG_sum (ff := ff) (z := ((3, d) : Fin 4 × Fin H)) (fun j => bd.nn j _) (bd.cnt _) nu.p0 fun j => bd.lenf j d hdw
    rw [← hba, rE, ← Bd1] at a0
    have hB := BL d hdw
    have h5 := mul_le_mul_of_nonneg_left (uw1 d) ζD0
    by_cases hdS : (3, d) ∈ bkS u b T H
    swap
    · rw [if_neg hdS]
      by_cases hc : d.1 ≤ 16*(u*b)
      · rw [uwE_short hb hu X00 nu.X2 nu.bal.len.X4 hc, mul_zero] at hB
        rw [if_pos hc]; linarith
      · rw [if_neg hc]; have h8 := nu.εe; have h9 := nu.o3; have h9' : 0 ≤ 2*(Fintype.card Z.Ed : ℝ)/(b:ℝ)^2 := by positivity
        linarith
    rw [if_pos hdS]
    have d1 := ((mS3 d).1 hdS).1.1; have d2 := hdw
    have h2 := B3 d d1 d2
    unfold lenU at h2
    by_cases hc : d.1 ≤ 16*(u*b)
    · have h4 := z8 d d1 hc
      rw [hvd] at h4; dsimp only at h4; rw [hpd] at h4
      rw [if_pos hc]; linarith
    · rw [if_neg hc]
      have h4 := z9 d d2 (by omega)
      have h6 : itp b (tgn (20*u) X₀ X₁ ε ζD) d ≤ 1 - ε - ζD * itp b (uwE (20*u) X₀ X₁) d := by
        have h7 : itp b (tgn (20*u) X₀ X₁ ε ζD) d ≤ itp b (fun D => (1-ε) - ζD * uwE (20*u) X₀ X₁ D) d := itp_mono hb (fun D => by
          unfold tgn uwE
          split_ifs
          · exact le_rfl
          · linarith [nu.o3]) d
        rwa [itp_sub, itp_const hb, itp_mul] at h7
      have h8 := nu.εe
      linarith
end LargeTrees.LongChains

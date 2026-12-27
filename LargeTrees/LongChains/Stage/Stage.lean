import LargeTrees.LongChains.Constants.FamilyAllotments
import LargeTrees.LongChains.Pools.TotalSizes
import LargeTrees.LongChains.Rows.FittingStrings
import LargeTrees.LongChains.Stage.SlotLoads

/-!
# Classes 3/4: strings, colouring and allotments together

`StageNum`: numerical conditions. **`stage`**: main rows `Z` and bundles `B` (numbers `bn` from the profile) fit into the labels and lengths together with the pools of D.3 and the reserve: there are laws `Zs`, `F` of the strings
and a colouring whose allotments `alo` exceed every load.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

variable {R J₀ E₀ St J E : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype J] [DecidableEq J] [Fintype E]

/-- Label weight, length weight and centre weight of a bundle. -/
def Bun.lam (B : Bun J E) : ℝ := ∑ i, (if B.ce i then 3 else 1) / (B.a i : ℝ)
def Bun.len (B : Bun J E) (ι : ℝ) : ℝ := ∑ e, (1/((B.a (B.l e) : ℝ) + B.a (B.r e)) + ι)
def Bun.cen (B : Bun J E) : ℝ := ∑ i, (if B.ce i then 1 else 0) / (B.a i : ℝ)

/-- Numerical conditions. The bundles live in the interval of `I = H - 2σ` labels, with density `kf j`, blocks `Qf j` and floors `ff j` on the scale `2^j U`. `late`: scales that reach the window of the main rows, with the small
constants `ϑ₀ ι₀ p₀`; `all`: every scale, with the absolute constants `ϑ₁ pe`; `gr`: long lengths, with constants for the scales that reach them. `r₀`, `r₁`: reserve inside and outside the window. `ζL`, `ζD`: share of the bundles
in labels and lengths at the ends; `la`: error of the profile; `ρ₀`: total surplus of the allotments. -/
structure StageNum (Z : Bulk R J₀ E₀ St) (B : Bun J E) (u b T H I σ m q L g U A : ℕ) (Qf : ℕ → ℕ) (kf ff : ℕ → ℝ) (θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ) : Prop where
  lae : la = Real.log (6*A) / Real.log (X₁/X₀)
  ρe : ρ₀ = ((52*A : ℕ)+1)*p₀
  ζLe : ζL = kb*(1 + 6*ϑ₀)/2*B.lam
  ζDe : ζD = kb*(1 + 6*ϑ₀)*B.len ι₀
  v₀e : v₀ = ζL*la + 808*q' + r₀ + 4*ρ₀
  v₁e : v₁ = ζD*la + 896*q' + ρ₀
  εe : ε = ζD*la + ρ₀ + 2*Fintype.card Z.Ed/b^2
  sLe : sL = 8*(q'*H) + ζL*(b*(2*X₁+3)/2) + (ζL*la + r₀ + 4*ρ₀)*(20*(u*b) : ℕ)
  sDe : sD = 7*(q'*H) + (ζD*la + ρ₀)*(16*(u*b) : ℕ)
  bal : BalNum Z u b q L g θ X₀ X₁ Ae Ce τ e₃ α G κ e p₁ ζL v₀ sL K ε ζD v₁ sD C₀
  fit : Z.Ok → Z.Bal g → Z.Fit (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) u b m T H θ X₀ X₁ Ae Ce τ e₃ κ e
  p0 : 0 ≤ p₀
  pe0 : p₀ ≤ pe
  r0 : 0 ≤ r₀
  r1 : 0 ≤ r₁
  k0 : 0 ≤ kb
  t0 : 0 ≤ ϑ₀
  t1 : 0 ≤ ϑ₁
  i0 : 0 ≤ ι₀
  A1 : 1 ≤ A
  U1 : 0 < U
  all : ∀ j, (0 ≤ kf j ∧ kf j ≤ kb) ∧ (0 < Qf j ∧ Qf j ≤ 2^j*U) ∧ (Qf j : ℝ) ≤ ϑ₁*((2^j*U : ℕ) : ℝ) ∧ 0 ≤ ff j ∧ ff j ≤ pe
  late : ∀ j, T-σ-1 ≤ 3*(A*(2^j*U)) → (Qf j : ℝ) ≤ ϑ₀*((2^j*U : ℕ) : ℝ) ∧ 1/(Qf j : ℝ) ≤ ι₀ ∧ ff j ≤ p₀
  bT : b ≤ T-σ
  X6 : 6*A*X₁*b + 1 ≤ I
  X1 : 1 ≤ X₀
  X2 : X₀ < X₁
  H20 : 20 ≤ H
  q0 : 0 < q'
  q1 : q' < 1/10000
  out : kb*(1 + 6*ϑ₁)/2*B.lam*(1 + la) + 808*q' + r₁ + 4*(((52*A : ℕ)+1)*pe) ≤ 1
  o2 : v₁ ≤ 1
  o3 : ε + ζD ≤ 1
  gr : ∀ d < I, 20*(u*b) ≤ d → ∃ y ϑ ι f : ℝ, (0 ≤ y ∧ 0 ≤ ϑ ∧ 0 ≤ ι ∧ 0 ≤ f) ∧ (∀ j, Rch U A j (I-2-d) (I-d) → (kf j ≤ y ∧ (Qf j : ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Qf j : ℝ) ≤ ι ∧ ff j ≤ f) ∧
    y*(1 + la)*(1 + 6*ϑ)*B.len ι + (52*A : ℕ)*f + p₀ ≤ 1
  ce : Fintype.card (Z.V 1) * ((4/tw (20*u) X₀ X₁ + (Bw*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b) + kb*(1 + 6*ϑ₁)*B.cen + ((52*A : ℕ)+1)*pe ≤ 0.001

/-- Reserve: `r₀` in the window of the main rows, `r₁` outside. -/
def rsv {H : ℕ} (T M : ℕ) (r₀ r₁ : ℝ) (x : Fin H) : ℝ := if T ≤ x.1 ∧ x.1 < T + M then r₀ else r₁
variable {H I σ u b T m q L g U A : ℕ} {Qf : ℕ → ℕ} {kf ff : ℕ → ℝ} {θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD : ℝ} {Z : Bulk R J₀ E₀ St} {B : Bun J E} {P₀ P₁ : Law (Fin (20*(u*b)))}

/-- Pools at a label. -/
def plU (q' : ℝ) (H x : ℕ) : ℝ := if h : x < H then uProb q' (⟨x, h⟩ : Fin H) + pProb q' (⟨x, h⟩ : Fin H) else 0
def plD (q' : ℝ) (H d : ℕ) : ℝ := if h : d < H then dProb q' (⟨d, h⟩ : Fin H) else 0

theorem dProb_le (hn : 20 ≤ H) (hq : 0 < q') (d : Fin H) : 0 ≤ dProb q' d ∧ dProb q' d ≤ 896*q' := by
  by_cases h : d ∈ lengthSet H
  · have := dProb_bounds hn hq h; exact ⟨le_trans (by positivity) this.1, this.2⟩
  · have : dProb q' d = 0 := if_neg h
    rw [this]; exact ⟨le_rfl, by linarith⟩

theorem plU_le (hn : 20 ≤ H) (hq : 0 < q') (x : ℕ) : 0 ≤ plU q' H x ∧ plU q' H x ≤ 808*q' := by
  unfold plU
  split_ifs with h
  · have h1 := uProb_bounds hn hq ⟨x, h⟩
    have h2 := pProb_bounds hn hq ⟨x, h⟩
    have h3 : 0 ≤ q'/20^5 := by positivity
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, by linarith⟩

theorem plD_le (hn : 20 ≤ H) (hq : 0 < q') (d : ℕ) : 0 ≤ plD q' H d ∧ plD q' H d ≤ 896*q' := by
  unfold plD
  split_ifs with h
  · exact dProb_le hn hq _
  · exact ⟨le_rfl, by linarith⟩

theorem sum_win {f : ℕ → ℝ} {g : Fin H → ℝ} (h : ∀ x : Fin H, f x = g x) (g0 : ∀ x, 0 ≤ g x) {a n : ℕ} (hn : a + n ≤ H) : ∑ y ∈ range n, f (a+y) ≤ ∑ x, g x := by
  rw [← sum_congr rfl fun x _ => h x, Fin.sum_univ_eq_sum_range f H, ← sum_Ico_eq_sum_range' f a n]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 ?_) fun x hx _ => ?_
  · have := mem_Ico.1 hx; omega
  · rw [h ⟨x, mem_range.1 hx⟩]; exact g0 _
where
  sum_Ico_eq_sum_range' (f : ℕ → ℝ) (a n : ℕ) : ∑ x ∈ Ico a (a+n), f x = ∑ y ∈ range n, f (a+y) := by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

omit [DecidableEq J] in
set_option maxHeartbeats 1600000 in
/-- **Strings, colouring and allotments.** -/
theorem stage (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hI : I + 2*σ = H) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (ok : Z.Ok) (bal : Z.Bal g) (okB : B.Ok A) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) Bw ω) (hL : 0 < L)
    (nu : StageNum Z B u b T H I σ m q L g U A Qf kf ff θ Bw ω X₀ X₁ Ae Ce τ e₃ α G κ e p₁ K C₀ kb ϑ₀ ϑ₁ ι₀ q' p₀ pe r₀ r₁ la ρ₀ ζL ζD v₀ v₁ ε sL sD)
    (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hp : ∀ x, mean P₁ (fun a => ch ((a:ℕ) = x)) ≤ p₁)
    (hE : ∀ x : Fin H, T + 9*(u*b) ≤ x.1 → x.1 ≤ T + 11*(u*b) → Fintype.card Z.An * mean P₀ (fun a => ch ((a:ℕ) = x-T)) + p₀ ≤ uProb q' x) (mJ : ℕ) :
    ∃ (Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))) (F : Law (Fin (0+13+1) → Fin (20*(u*b)))),
      (∀ ω, Zs.mass ω ≤ 2 * (zref hu hb q P₀ P₁).mass ω) ∧ (∀ ω, F.mass ω ≤ 2 * (win14 hu hb).mass ω) ∧
      (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) ∧ (∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω (Fin.last _))) = mean P₁ fun a => f a) ∧
      (∀ f : ℕ → ℝ, mean F (fun ω => f (ω 0)) = mean (un hu hb) fun a => f a) ∧ (∀ f : ℕ → ℝ, mean F (fun ω => f (ω (Fin.last _))) = mean (un hu hb) fun a => f a) ∧
      (∀ d < 20*(u*b), 16*(u*b) < d → itp b (Z.mnod m θ (baseW (20*u) X₀ X₁) u b) d + itp b (Z.anod m θ (baseW (20*u) X₀ X₁) u b) d +
        Fintype.card Z.An * (lenOf Zs d + L * lenOf F d + (cnl (20*(u*b)) (fun y => mean P₁ fun a => ch ((a:ℕ) = y)) d + (L-1) * (2*((20*(u*b) : ℕ) - (d:ℝ))/(20*(u*b) : ℕ)^2))) = itp b (tgn (20*u) X₀ X₁ ε ζD) d) ∧
      (∀ z k, alo mJ (bkS u b T H) (Z.load hu hb hH hw hL m θ Zs F) (B.al U Qf (eta U (bn kf X₀ X₁ U b)) I σ ff) p₀ (rsv T (20*(u*b)) r₀ r₁) z k ≤ 1) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (P : Tr2 H → Law Ω) (base : (Tr2 H → Ω) → Completion.Draw H → Hue) (col : Fin 4 × Fin H → (Tr2 H → Ω) → Option (Option (Option (Fin mJ)))),
        Pal (16*(u*b)) q' P base col (alo mJ (bkS u b T H) (Z.load hu hb hH hw hL m θ Zs F) (B.al U Qf (eta U (bn kf X₀ X₁ U b)) I σ ff) p₀ (rsv T (20*(u*b)) r₀ r₁)) ∧ ∃ tz, Trl col (fun _ => none) tz := by
  obtain ⟨η, hη⟩ : ∃ η, η = eta U (bn kf X₀ X₁ U b) := ⟨_, rfl⟩
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have hub := Nat.mul_pos hu hb
  have hN : 1 ≤ 20*u := by omega
  have eM : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have hU := nu.U1
  have hbT := nu.bT
  have hTI : 20*u*b + 2*(T-σ) = I := by omega
  have hI0 : 0 < I := by omega
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have Q0 : ∀ j, 0 < Qf j := fun j => (nu.all j).2.1.1
  have QU : ∀ j, Qf j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  have Q1 : ∀ j, (Qf j : ℝ) ≤ ϑ₁*((2^j*U : ℕ) : ℝ) := fun j => (nu.all j).2.2.1
  have f0 : ∀ j, 0 ≤ ff j := fun j => (nu.all j).2.2.2.1
  have fe : ∀ j, ff j ≤ pe := fun j => (nu.all j).2.2.2.2
  have pe0 : 0 ≤ pe := nu.p0.trans nu.pe0
  have η0 : ∀ j, 0 ≤ η j := hη ▸ eta_nn hU _
  have η1 : ∀ j, η j ≤ kb := fun j => hη ▸ (bn_eta1 hU k0 j).trans (nu.all j).1.2
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast nu.A1
  have a52 : (0:ℝ) ≤ (52*A : ℕ) := Nat.cast_nonneg _
  have la0 : 0 ≤ la := by rw [nu.lae]; exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div X00).2 nu.X2)).le
  have ρ0 : 0 ≤ ρ₀ := by rw [nu.ρe]; exact mul_nonneg (by positivity) nu.p0
  have lam0 : 0 ≤ B.lam := sum_nonneg fun i _ => div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have len0 {ι : ℝ} (h : 0 ≤ ι) : 0 ≤ B.len ι := sum_nonneg fun e _ => add_nonneg (by positivity) h
  have t0 := nu.t0
  have t1 := nu.t1
  have ζL0 : 0 ≤ ζL := by rw [nu.ζLe]; exact mul_nonneg (div_nonneg (mul_nonneg nu.k0 (by positivity)) zero_le_two) lam0
  have ζD0 : 0 ≤ ζD := by rw [nu.ζDe]; exact mul_nonneg (mul_nonneg nu.k0 (by positivity)) (len0 nu.i0)
  have BD (y : ℕ) (hy : y < 20*(u*b)) : Bd B U Qf η I mJ (T-σ+y) ≤ ζL * ulE (20*u) X₀ X₁ b (T-σ) (T-σ+y) + ζL*la := by
    have h := bn_lab (m := mJ) (x := T-σ+y) B.a B.ce okB.a1 nu.A1 hU Q0 QU k0 X00 nu.X2 hb nu.bT hTI nu.X6 (by omega) nu.k0 t0 fun j _ hj => ⟨(nu.all j).1.2, (nu.late j (by omega)).1⟩
    rw [← hη, ← nu.lae] at h
    refine h.trans_eq ?_
    rw [nu.ζLe]; unfold Bun.lam; ring
  have BDa (x : ℕ) (hx : x < I) : Bd B U Qf η I mJ x ≤ kb*(1 + 6*ϑ₁)/2*B.lam*(1 + la) := by
    have h := bn_lab (m := mJ) B.a B.ce okB.a1 nu.A1 hU Q0 QU k0 X00 nu.X2 hb nu.bT hTI nu.X6 hx nu.k0 t1 fun j _ _ => ⟨(nu.all j).1.2, Q1 j⟩
    rw [← hη, ← nu.lae] at h
    have ul1 : ulE (20*u) X₀ X₁ b (T-σ) x ≤ 1 := by unfold ulE; split_ifs; exacts [(ul_mem _ _).2, le_rfl]
    have c0 : 0 ≤ kb*(1 + 6*ϑ₁)/2*B.lam := mul_nonneg (div_nonneg (mul_nonneg nu.k0 (by positivity)) zero_le_two) lam0
    refine h.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (add_le_add_right ul1 la) c0))
    unfold Bun.lam; ring
  have BL (d : ℕ) (hd : d < 20*(u*b)) : BdL B U Qf η I mJ d ≤ ζD * itp b (uwE (20*u) X₀ X₁) d + ζD*la := by
    have h := bn_len (m := mJ) (fun e => B.a (B.l e)) (fun e => B.a (B.r e)) (fun e => okB.a1 _) (fun e => okB.a1 _) B.σ B.τ nu.A1 hU Q0 QU k0 X00 nu.X2 hb nu.bT hTI (by omega : d < I) nu.k0 t0 nu.i0
      fun j _ hj => by have hj1 := hj.1; have h2 := nu.late j (by omega); exact ⟨⟨(nu.all j).1.2, h2.1⟩, h2.2.1⟩
    rw [← hη, ← nu.lae] at h
    refine h.trans_eq ?_
    rw [nu.ζDe]; unfold Bun.len; ring
  have uw1 (d : ℕ) : itp b (uwE (20*u) X₀ X₁) d ≤ 1 := by
    have h : ∀ D, uwE (20*u) X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
    exact itp_leC hb (h _) (h _)
  have r2 := nu.o2
  rw [nu.v₁e] at r2
  have q00 := nu.q0
  obtain ⟨vl, hvl⟩ : ∃ vl : ℕ → ℝ, vl = fun y => if y < 20*(u*b) then 1 - plU q' H (T+y) - Bd B U Qf η I mJ (T-σ+y) - r₀ - 4*ρ₀ else 1 := ⟨_, rfl⟩
  obtain ⟨vd, hvd⟩ : ∃ vd : ℕ → ℝ, vd = fun d => 1 - plD q' H d - BdL B U Qf η I mJ d - ρ₀ := ⟨_, rfl⟩
  have hv : ∀ j < 20*u, ∀ r < b, 1 - v₀ - ζL * ul (20*u) X₀ X₁ j ≤ vl (j*b+r) := fun j hj r hr => by
    have h2 : j*b + r < 20*(u*b) := by have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj); rw [Nat.succ_mul, eM] at this; omega
    have h3 := BD (j*b+r) h2
    rw [ulE_at hj hr] at h3
    rw [hvl]; dsimp only; rw [if_pos h2, nu.v₀e]
    linarith [(plU_le nu.H20 nu.q0 (T+(j*b+r))).2]
  have hv1 : ∀ x, vl x ≤ 1 := fun x => by
    rw [hvl]; dsimp only
    split_ifs
    · linarith [(plU_le nu.H20 nu.q0 (T+x)).1, Bd_nn (B := B) (U := U) (Q := Qf) (I := I) (m := mJ) η0 (T-σ+x), nu.r0]
    · exact le_rfl
  have hvs : (20*(u*b) : ℕ) - sL ≤ ∑ x ∈ range (20*(u*b)), vl x := by
    have e1 : ∑ x ∈ range (20*(u*b)), vl x = (20*(u*b) : ℕ) - (∑ y ∈ range (20*(u*b)), plU q' H (T+y) + ∑ y ∈ range (20*(u*b)), Bd B U Qf η I mJ (T-σ+y) + (20*(u*b) : ℕ)*(r₀ + 4*ρ₀)) := by
      have e0 : ∀ y ∈ range (20*(u*b)), vl y = 1 - plU q' H (T+y) - Bd B U Qf η I mJ (T-σ+y) - r₀ - 4*ρ₀ := fun y hy => by rw [hvl]; exact if_pos (mem_range.1 hy)
      rw [sum_congr rfl e0]
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; ring
    have e2 : ∑ y ∈ range (20*(u*b)), plU q' H (T+y) ≤ 8*(q'*H) := by
      refine (sum_win (g := fun x : Fin H => uProb q' x + pProb q' x) (fun x => by unfold plU; rw [dif_pos x.2]) (fun x => ?_) (by omega)).trans ?_
      · have h1 := uProb_bounds nu.H20 nu.q0 x; have h2 := pProb_bounds nu.H20 nu.q0 x
        have h3 : 0 ≤ q'/20^5 := by positivity
        show 0 ≤ uProb q' x + pProb q' x; linarith
      · rw [sum_add_distrib]; linarith [uProb_sum (n := H) nu.q0.le, pProb_sum (n := H) nu.q0.le]
    have e3 : ∑ y ∈ range (20*(u*b)), Bd B U Qf η I mJ (T-σ+y) ≤ ζL*(b*(2*X₁+3)/2) + (20*(u*b) : ℕ)*(ζL*la) := by
      refine (sum_le_sum fun y hy => BD y (mem_range.1 hy)).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have h3 := ulE_sum (T := T-σ) hb X00 nu.X2 hN
      rw [eM] at h3
      linarith [mul_le_mul_of_nonneg_left h3 ζL0]
    rw [e1, nu.sLe]
    have e4 : (ζL*la + r₀ + 4*ρ₀)*((20*(u*b) : ℕ):ℝ) = (20*(u*b) : ℕ)*(ζL*la) + (20*(u*b) : ℕ)*(r₀ + 4*ρ₀) := by ring
    rw [e4]; linarith
  have short (d : ℕ) (hd : d ≤ 16*(u*b)) : BdL B U Qf η I mJ d ≤ ζD*la := by
    have h := BL d (by omega)
    rwa [uwE_short hb hu X00 nu.X2 nu.bal.len.X4 hd, mul_zero, zero_add] at h
  have hd : ∀ d, 1 ≤ d → d ≤ 16*(u*b) → 1 - v₁ ≤ vd d ∧ vd d ≤ 1 := fun d d1 d2 => by
    rw [hvd, nu.v₁e]; dsimp only
    constructor
    · linarith [short d d2, (plD_le nu.H20 nu.q0 d).2]
    · linarith [(plD_le nu.H20 nu.q0 d).1, BdL_nn (B := B) (U := U) (Q := Qf) (m := mJ) η0 (by omega : d < I)]
  have hds : (16*(u*b) : ℕ) - sD ≤ ∑ d ∈ Ico 1 (16*(u*b)+1), vd d := by
    have e0 : ((16*(u*b)+1-1 : ℕ):ℝ) = (16*(u*b) : ℕ) := by rw [Nat.add_sub_cancel]
    have e1 : ∑ d ∈ Ico 1 (16*(u*b)+1), vd d = (16*(u*b) : ℕ) - (∑ d ∈ Ico 1 (16*(u*b)+1), plD q' H d + ∑ d ∈ Ico 1 (16*(u*b)+1), BdL B U Qf η I mJ d + (16*(u*b) : ℕ)*ρ₀) := by
      rw [hvd]; simp only [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; rw [e0]; ring
    have e2 : ∑ d ∈ Ico 1 (16*(u*b)+1), plD q' H d ≤ 7*(q'*H) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact (sum_win (g := fun x : Fin H => dProb q' x) (fun x => by unfold plD; rw [dif_pos x.2]) (fun x => (dProb_le nu.H20 nu.q0 x).1) (by omega)).trans (dProb_sum nu.q0.le)
    have e3 : ∑ d ∈ Ico 1 (16*(u*b)+1), BdL B U Qf η I mJ d ≤ (16*(u*b) : ℕ)*(ζD*la) := by
      refine (sum_le_card_nsmul _ _ _ fun d hd => short d (by have := mem_Ico.1 hd; omega)).trans_eq ?_
      rw [Nat.card_Ico, nsmul_eq_mul, e0]
    rw [e1, nu.sDe]
    have e4 : (ζD*la + ρ₀)*((16*(u*b) : ℕ):ℝ) = (16*(u*b) : ℕ)*(ζD*la) + (16*(u*b) : ℕ)*ρ₀ := by ring
    rw [e4]; linarith
  obtain ⟨Zs, F, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := bulk_fit (P₀ := P₀) (P₁ := P₁) hu hb hH hw ok (nu.fit ok bal) h0 h1 hs X00 nu.X2 nu.bal hP₀ hP₁ hp hv hv1 hvs hd hds
  refine ⟨Zs, F, z1, z2, z3, z4, z5, z6, z9, ?_⟩
  rw [← hη]
  have lb0 := load_nn' (Z := Z) (Zs := Zs) (F := F) (m := m) (θ := θ) hu hb hH hw hL
  obtain ⟨lb, hlb⟩ : ∃ lb, lb = Z.load hu hb hH hw hL m θ Zs F := ⟨_, rfl⟩
  rw [← hlb] at lb0 ⊢
  -- slots of the main rows
  have mS (c : Fin 4) (x : Fin H) : (c, x) ∈ bkS u b T H ↔ (if c = 0 then T ≤ x.1 ∧ x.1 < T + 20*(u*b) else if c = 1 then (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ Val H x else if c = 2 then T + 9*(u*b) ≤ x.1 ∧ x.1 ≤ T + 11*(u*b) else (1 ≤ x.1 ∧ x.1 ≠ 20*(u*b)) ∧ x.1 < 20*(u*b) + T) :=
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have mS0 (x : Fin H) : (0, x) ∈ bkS u b T H ↔ T ≤ x.1 ∧ x.1 < T + 20*(u*b) := by rw [mS, if_pos rfl]
  have mS1 (x : Fin H) : (1, x) ∈ bkS u b T H ↔ (T < x.1 ∧ x.1 < T + 20*(u*b)) ∧ Val H x := by rw [mS, if_neg (by decide), if_pos rfl]
  have mS2 (x : Fin H) : (2, x) ∈ bkS u b T H ↔ T + 9*(u*b) ≤ x.1 ∧ x.1 ≤ T + 11*(u*b) := by rw [mS, if_neg (by decide), if_neg (by decide), if_pos rfl]
  have mS3 (x : Fin H) : (3, x) ∈ bkS u b T H ↔ (1 ≤ x.1 ∧ x.1 ≠ 20*(u*b)) ∧ x.1 < 20*(u*b) + T := by rw [mS, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have far : ∀ j, I ≤ 6*(A*(2^j*U)) + 1 → η j = 0 := fun j hj => by
    rw [hη]; unfold eta; rw [bn_far X00 nu.X2 hb nu.A1 nu.X6 hj, Nat.cast_zero, zero_div]
  -- centres of the main rows
  obtain ⟨kc, hkc⟩ : ∃ kc : ℕ → ℝ, kc = fun y => if h : y < H then (if (1, ⟨y, h⟩) ∈ bkS u b T H then lb (1, ⟨y, h⟩) else 0) else 0 := ⟨_, rfl⟩
  obtain ⟨ba, hba⟩ : ∃ ba : ℕ → Fin 4 × Fin H → ℝ, ba = B.al U Qf η I σ ff := ⟨_, rfl⟩
  have Lc_le (y : ℕ) {f : ℝ} (f0 : 0 ≤ f) (hf : ∀ j (h : y < H), B.loadS U Qf η I σ j ((1, ⟨y, h⟩) : Fin 4 × Fin H) ≠ 0 → ff j ≤ f) : Lc mJ (bkS u b T H) lb ba y ≤ kc y + BcS B U Qf η I σ H mJ y + (52*A : ℕ)*f := by
    rw [hkc, hba]; unfold Lc Lw BcS; dsimp only
    by_cases h : y < H
    · simp only [dif_pos h]
      rw [add_assoc]; exact add_le_add_left (al_sum okB nu.A1 hU QU η0 mJ _ f0 fun j => hf j h) _
    · simp only [dif_neg h]; positivity
  have lateL (c : Fin 4) (hc : c ≠ 3) (y : ℕ) (hy : T ≤ y ∧ y ≤ T + 20*(u*b)) (j : ℕ) (h : y < H) (h' : B.loadS U Qf η I σ j ((c, ⟨y, h⟩) : Fin 4 × Fin H) ≠ 0) : ff j ≤ p₀ := by
    have h1 := loadS_win okB hU QU h'
    rw [if_neg hc] at h1
    have h2 := h1.2.2
    dsimp only at h2
    exact (nu.late j (by omega)).2.2
  have cenS (y : ℕ) : kc y ≤ ∑ p : Z.V 1, den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) y := by
    have nn : 0 ≤ ∑ p : Z.V 1, den (20*u) m θ (baseW (20*u) X₀ X₁) b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) y := sum_nonneg fun p _ => den_nn hw (by omega) hb h0 h1 hs (ok.k2 _ _).1 _ _
    rw [hkc]; dsimp only
    split_ifs with h h'
    · rw [hlb]; exact (load1 hu hb hH hw ok h0 h1 hs hL _).le
    · exact nn
    · exact nn
  have cenO (y : ℕ) (hy : ¬ (T < y ∧ y < T + 20*(u*b))) : kc y = 0 := by
    rw [hkc]; dsimp only
    split_ifs with h h'
    · exact absurd ((mS1 _).1 h').1 hy
    · rfl
    · rfl
  have rE : ((52*A : ℕ):ℝ)*p₀ = ρ₀ - p₀ := by rw [nu.ρe]; ring
  rw [← hba]
  refine budget (feasible nu.H20 nu.q0 nu.q1) (fun x => ⟨(uProb_bounds nu.H20 nu.q0 x).1, le_trans (by positivity) (pProb_bounds nu.H20 nu.q0 x).1, (dProb_le nu.H20 nu.q0 x).1⟩)
    (fun x => by have h1 := uProb_bounds nu.H20 nu.q0 x; have h2 := pProb_bounds nu.H20 nu.q0 x; have := nu.q1; norm_num at this ⊢; linarith) nu.p0 (fun x => by unfold rsv; split_ifs; exacts [nu.r0, nu.r1]) lb0 (fun j z => hba ▸ al_nn f0 j z)
    (fun x hx => ⟨fun h => hx ((mS1 x).1 h).2, fun j _ => hba ▸ al_zero (Classical.byContradiction fun h => hx (bd_val okB hU QU hI (far j) h))⟩) (fun x j => hba ▸ al_zero (loadS_c2 _ _ _ _ _ _)) (fun x => ?_) (fun x => ?_) (fun x hx => ?_) (fun d => ?_)
  · -- labels
    have hB := BdS_le (B := B) (U := U) (Q := Qf) (m := mJ) hI0 hI η0 x
    have hp1 : plU q' H x = uProb q' x + pProb q' x := by unfold plU; rw [dif_pos x.2]
    have hx2 := x.2
    unfold Lw
    by_cases hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)
    · have ex : T + (x.1 - T) = x.1 := by omega
      have h2 := z7 (x-T) (by omega)
      rw [hvl] at h2; dsimp only at h2
      rw [if_pos (by omega), ex, hp1] at h2
      rw [if_pos (by omega), show x.1 - σ = T-σ+(x.1-T) by omega] at hB
      have a0 := al_sum (fl := ff) (I := I) (σ := σ) okB nu.A1 hU QU η0 mJ (0, x) nu.p0 (lateL 0 (by decide) x ⟨hx.1, hx.2.le⟩ · hx2)
      have a1 := Lc_le x nu.p0 (lateL 1 (by decide) x ⟨hx.1, hx.2.le⟩)
      have a2 := Lc_le (H-x) nu.p0 (lateL 1 (by decide) (H-x) (by omega))
      have a3 := Lc_le (H-1-x) nu.p0 (lateL 1 (by decide) (H-1-x) (by omega))
      rw [rE] at a0 a1 a2 a3
      rw [← hba] at a0
      have hr : rsv T (20*(u*b)) r₀ r₁ x = r₀ := if_pos hx
      rw [if_pos ((mS0 x).2 hx), hlb, load0 hu hb hH hw ok h0 h1 hs hL z3 hx, ← hlb, hr]
      unfold Bulk.cov at h2
      rw [sum_add_distrib, sum_add_distrib] at h2
      linarith [cenS x, cenS (H-x), cenS (H-1-x)]
    · have a0 := al_sum (fl := ff) (I := I) (σ := σ) okB nu.A1 hU QU η0 mJ (0, x) pe0 fun j _ => fe j
      have a1 := Lc_le x pe0 fun j _ _ => fe j
      have a2 := Lc_le (H-x) pe0 fun j _ _ => fe j
      have a3 := Lc_le (H-1-x) pe0 fun j _ _ => fe j
      rw [cenO x (by omega)] at a1; rw [cenO (H-x) (by omega)] at a2; rw [cenO (H-1-x) (by omega)] at a3
      rw [← hba] at a0
      have hr : rsv T (20*(u*b)) r₀ r₁ x = r₁ := if_neg hx
      rw [if_neg fun h => hx ((mS0 x).1 h), hr]
      have h3 := hB.trans (BDa _ (by split_ifs with h; exacts [h.2, hI0]))
      have h4 := nu.out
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
    have cn0 : 0 ≤ B.cen := sum_nonneg fun i _ => div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    have h3 : ∑ j ∈ range mJ, B.loadS U Qf η I σ j (1, x) ≤ kb*(1 + 6*ϑ₁)*B.cen := by
      by_cases h : σ ≤ x.1 ∧ x.1 - σ < I
      · rw [sum_congr rfl fun j _ => (loadS_lab (by decide) j x).trans (dif_pos h)]
        exact Bc_le okB hU Q0 QU η0 nu.k0 t1 (fun j => ⟨η1 j, Q1 j⟩) _
      · rw [sum_congr rfl fun j _ => (loadS_lab (by decide) j x).trans (dif_neg h), sum_const_zero]
        exact mul_nonneg (mul_nonneg nu.k0 (by positivity)) cn0
    have a0 := al_sum (fl := ff) (I := I) (σ := σ) okB nu.A1 hU QU η0 mJ (1, x) pe0 fun j _ => fe j
    rw [← hba] at a0
    have h4 := nu.ce
    rw [add_mul, one_mul] at h4
    unfold Lw
    linarith [nu.pe0]
  · have h2 := (mS2 x).1 hx
    rw [hlb, load2 hu hb hH hw ok h0 h1 hs hL z3 (by omega)]
    exact hE x h2.1 h2.2
  · -- lengths
    have hdH := d.2
    unfold Lw
    have hpd : plD q' H d = dProb q' d := by unfold plD; rw [dif_pos d.2]
    have hpd' := dProb_le nu.H20 nu.q0 d
    have hsum := BdLS_eq (B := B) (U := U) (Q := Qf) (η := η) (I := I) (σ := σ) (m := mJ) d
    by_cases hdw : d.1 < 20*(u*b)
    swap
    · -- long lengths
      have z0 : (if (3, d) ∈ bkS u b T H then lb (3, d) else 0) = 0 := ite_eq_right_iff.2 fun h => by
        have h' := ((mS3 d).1 h).1.2
        rw [hlb]; exact bk_far hu hb hH hw hL ok h0 h1 hs (by omega)
      rw [z0, if_neg (by omega), zero_add, add_zero]
      by_cases hdI : d.1 < I
      · obtain ⟨y, ϑ, ι, f, ⟨y0, h2, h3, h4⟩, h5, h6⟩ := nu.gr d hdI (by omega)
        have a0 := al_sum (fl := ff) (I := I) (σ := σ) okB nu.A1 hU QU η0 mJ (3, d) h4 fun j h => by
          have h7 := loadS_win okB hU QU h
          rw [if_pos rfl] at h7
          exact (h5 j h7.2).2.2
        rw [← hba, hsum, if_pos hdI] at a0
        have h := bn_len (m := mJ) (fun e => B.a (B.l e)) (fun e => B.a (B.r e)) (fun e => okB.a1 _) (fun e => okB.a1 _) B.σ B.τ nu.A1 hU Q0 QU k0 X00 nu.X2 hb nu.bT hTI hdI y0 h2 h3 fun j _ hj => ⟨(h5 j hj).1, (h5 j hj).2.1⟩
        rw [← hη, ← nu.lae] at h
        have h7 : y * (itp b (uwE (20*u) X₀ X₁) d + la) * (1 + 6*ϑ) * ∑ e, (1/((B.a (B.l e) : ℝ) + B.a (B.r e)) + ι) ≤ y*(1 + la)*(1 + 6*ϑ)*B.len ι :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right (uw1 d) la) y0) (by positivity)) (len0 h3)
        have h8 : BdL B U Qf η I mJ d ≤ y*(1 + la)*(1 + 6*ϑ)*B.len ι := h.trans h7
        linarith
      · have a0 : ∑ j ∈ range mJ, ba j (3, d) = 0 := sum_eq_zero fun j _ => hba ▸ al_zero ((loadS_len j d).trans (dif_neg hdI))
        rw [a0, zero_add]
        have h4 := nu.o3; have h4' := nu.εe; have h4'' : 0 ≤ 2*(Fintype.card Z.Ed : ℝ)/(b:ℝ)^2 := by positivity
        have h5 : p₀ ≤ ρ₀ := by rw [nu.ρe]; linarith [mul_nonneg a52 nu.p0]
        linarith [mul_nonneg ζD0 la0]
    have a0 := al_sum (fl := ff) (I := I) (σ := σ) okB nu.A1 hU QU η0 mJ (3, d) nu.p0 fun j h => by
      have h7 := loadS_win okB hU QU h
      rw [if_pos rfl] at h7
      have h8 := h7.2.1
      dsimp only at h8
      exact (nu.late j (by omega)).2.2
    rw [← hba, hsum, if_pos (by omega), rE] at a0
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
    have h2 := bk_len (P₁ := P₁) hu hb hH hw ok h0 h1 hs hL z4 z5 z6 d1 d2.le
    have h3 : lb (3, d) = ∑ ρ, ∑ r, pr (rowL (Z.C hu hb hH hw m θ ρ) (strL (fitT hH) Zs F)) (fun ω => ((Z.D ρ).f hL r).slot ω = some (3, d)) := by rw [hlb]; rfl
    rw [← h3] at h2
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

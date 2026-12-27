import LargeTrees.LongChains.Class3.Quotas
import LargeTrees.LongChains.Class3.TreeSetup
import LargeTrees.LongChains.Flow.MirroredExpansion
import LargeTrees.LongChains.Layout.BlockAllocation
import LargeTrees.LongChains.Layout.UnitRows

/-!
# Classes 3 and 4: the layout of a tree dealt into rows

**`unit_lay`**: from `UnitRows` build the net between long units, places for the flanks of short packets, lengths of all units, and the design `D`; check `D.Wk`, `D.Net` and all counts that do not depend on the degrees of frozen units.
`kt * g_row` tilted units and `g_row` compensators a row and side; `κ` divides the angle of the tilt. Class 3: `kt = κ = 1`; Class 4: `kt = 3`, `κ = Δ+7`.
The proof is the second half of the Class 3 layout, with the fork type, the tiltable units and the contacts as parameters.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- An injection into a product that spreads a set over the first entries, at most `q` for each. -/
theorem exists_inj_spread {α τ : Type} [Fintype α] [Fintype τ] {K q : ℕ} (h : Fintype.card α ≤ Fintype.card (Fin K × τ)) (hq : q ≤ Fintype.card τ) (S : Finset α) (hS : S.card ≤ q*K) :
    ∃ f : α → Fin K × τ, Function.Injective f ∧ ∀ c, (S.filter fun x => (f x).1 = c).card ≤ q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain ⟨f, hf⟩ := exists_inj_le h
    exact ⟨f, hf, fun c => by simp⟩
  obtain ⟨t₀, ht₀⟩ := exists_inj_le (α := Fin q) (β := τ) (by rwa [Fintype.card_fin])
  obtain ⟨g, hg⟩ := exists_inj_le (α := {x // x ∈ S}) (β := Fin K × Fin q) (by rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]; exact hS)
  let g₀ : {x // x ∈ S} → Fin K × τ := fun x => ((g x).1, t₀ (g x).2)
  have hg₀ : Function.Injective g₀ := fun x y h1 => by
    obtain ⟨a1, a2⟩ := Prod.mk.inj h1; exact hg (Prod.ext a1 (ht₀ a2))
  let f₀ : α → Fin K × τ := fun x => if hx : x ∈ S then g₀ ⟨x, hx⟩ else g₀ ⟨a, ha⟩
  have e : ∀ x (hx : x ∈ S), f₀ x = g₀ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have h1 : (S.image f₀).card ≤ Fintype.card α := card_image_le.trans (card_le_univ S)
  obtain ⟨t, h2, h3⟩ := exists_superset_card_eq h1 h
  obtain ⟨F, hF⟩ := Finset.exists_equiv_extend_of_card_eq h3.symm h2 (fun x hx y hy h4 => by
    rw [e x hx, e y hy] at h4; exact congrArg Subtype.val (hg₀ h4))
  have hinj : Function.Injective fun x => (F x).1 := fun x y h4 => F.injective (Subtype.ext h4)
  refine ⟨fun x => (F x).1, hinj, fun c => ?_⟩
  refine (card_le_card_of_injOn (t := univ.image t₀) (fun x => (F x).1.2) (fun x hx => ?_) fun x hx y hy h4 => ?_).trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
  · have hx := (mem_filter.1 (mem_coe.1 hx)).1
    dsimp only; rw [hF x hx, e x hx]
    exact mem_coe.2 (mem_image_of_mem _ (mem_univ _))
  · exact hinj (Prod.ext ((mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm) h4)

/-- Load of a row: with `K` rows of `v` long units there is room for `Kb + Ct ≤ 2ρ₂H` units with reserved packets, `sq` a row, and `sq` is small against `v₀`. -/
theorem row_load {T_u v₀ v K Kt Kb Ct H : ℕ} {s β ρ₂ : ℝ} (hTu : 10^12 ≤ T_u) (hv₀ : 0 < v₀) (hH : 0 < H) (hs0 : 0 < s) (hs1 : s ≤ 1) (hs_bd : s ≤ 1/(10^6*T_u)) (hβ : 0 < β) (hβ1 : β ≤ 1) (hρ₂ : 0 < ρ₂)
    (hρ₂_sq : ρ₂ ≤ (β*s)^2/10^66) (hv0_2 : 10^20/s ≤ (v₀:ℝ)) (hv0_5 : (10:ℝ)^15 ≤ v₀*β) (h1 : (H:ℝ)/(4*T_u) ≤ (2*v*K : ℕ)) (hK : K ≤ Kt) (h2 : (Kt:ℝ) ≤ 2*(H:ℝ)/v₀) (hv : v < v₀) (hKb : (Kb:ℝ) ≤ ρ₂*H) (hCt : (Ct:ℝ) ≤ ρ₂*H) :
    v₀ ≤ 16*T_u*v ∧ ∃ sq : ℕ, 1 ≤ sq ∧ 10^14*(sq:ℝ) ≤ v₀*β ∧ 10^7*T_u*sq ≤ v₀ ∧ Kb + Ct ≤ sq*K := by
  have hT1 : (10:ℝ)^12 ≤ T_u := by have : ((10^12 : ℕ):ℝ) ≤ T_u := Nat.cast_le.2 hTu; rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hT0 : (0:ℝ) < T_u := lt_of_lt_of_le (by norm_num) hT1
  have hv0 : (0:ℝ) < v₀ := Nat.cast_pos.2 hv₀
  have hH0 : (0:ℝ) < H := Nat.cast_pos.2 hH
  have r1 : (H:ℝ) ≤ 8*T_u*(v*K) := by
    have h3 := (div_le_iff₀ (mul_pos (by norm_num) hT0)).1 h1
    push_cast at h3; linarith only [h3]
  have hKR : (K:ℝ) ≤ Kt := Nat.cast_le.2 hK
  refine ⟨?_, ?_⟩
  · have h4 := (le_div_iff₀ hv0).1 (hKR.trans h2)
    have h5 : (H:ℝ)*v₀ ≤ H*(16*T_u*v) := by
      have a1 := mul_le_mul_of_nonneg_right r1 hv0.le
      have a2 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hT0.le) (Nat.cast_nonneg (α := ℝ) v))
      linarith only [a1, a2]
    exact_mod_cast le_of_mul_le_mul_left h5 hH0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T_u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = v₀ := ⟨_, rfl⟩
  rw [← ht] at hs_bd hT1 hT0 r1
  have b1 : s*t ≤ 1/10^6 := by
    have h3 := (le_div_iff₀ (mul_pos (by norm_num) hT0)).1 hs_bd
    rw [le_div_iff₀ (by norm_num)]; linarith only [h3]
  have st0 : 0 ≤ s*t := by positivity
  have b2 : ρ₂*t ≤ β/10^72 := by
    have a1 := mul_le_mul_of_nonneg_right hρ₂_sq hT0.le
    have a3 : β*β*s*(s*t) ≤ β*1*1*(1/10^6) := by gcongr
    have a2 : (β*s)^2/10^66*t = β*β*s*(s*t)/10^66 := by ring
    rw [a2] at a1; linarith only [a1, a3]
  have b3 : ρ₂*t*t ≤ 1/10^78 := by
    have a1 := mul_le_mul_of_nonneg_right hρ₂_sq (mul_nonneg hT0.le hT0.le)
    have a3 : β*β*((s*t)*(s*t)) ≤ 1*1*((1/10^6)*(1/10^6)) := by gcongr
    have a2 : (β*s)^2/10^66*(t*t) = β*β*((s*t)*(s*t))/10^66 := by ring
    rw [a2] at a1; linarith only [a1, a3]
  have b4 : (10:ℝ)^26*t ≤ w := by
    rw [hw]; refine le_trans ?_ hv0_2
    rw [le_div_iff₀ hs0]; linarith only [b1]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈16*t*ρ₂*w⌉₊ + 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ hv0
  have b5 : (q:ℝ) ≤ 16*t*ρ₂*w + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16*t*ρ₂*w by positivity); rw [hq]; push_cast; linarith only [this]
  have b6 : 16*t*ρ₂*w ≤ q := by rw [hq]; push_cast; linarith only [Nat.le_ceil (16*t*ρ₂*w)]
  refine ⟨q, by omega, ?_, ?_, ?_⟩
  · rw [← hw] at hv0_5 ⊢
    have a1 := mul_le_mul_of_nonneg_right b2 hw0.le
    have a2 := mul_le_mul_of_nonneg_left b5 (by norm_num : (0:ℝ) ≤ 10^14)
    linarith only [a1, a2, hv0_5]
  · have a1 := mul_le_mul_of_nonneg_right b3 hw0.le
    have a2 := mul_le_mul_of_nonneg_left b5 (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^7) hT0.le)
    have a3 : (10:ℝ)^7*t*q ≤ w := by linarith only [a1, a2, b4, hw0]
    rw [ht, hw] at a3
    have : ((10^7*T_u*q : ℕ):ℝ) ≤ v₀ := by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact a3
    exact Nat.cast_le.1 this
  · have hvR : (v:ℝ) ≤ w := hw ▸ Nat.cast_le.2 hv.le
    have a2 := mul_le_mul_of_nonneg_right b6 (Nat.cast_nonneg (α := ℝ) K)
    have a3 : ρ₂*H ≤ ρ₂*(8*t*(w*K)) := by
      refine mul_le_mul_of_nonneg_left (r1.trans ?_) hρ₂.le; gcongr
    have : ((Kb + Ct : ℕ):ℝ) ≤ ((q*K : ℕ):ℝ) := by push_cast; linarith only [a2, a3, hKb, hCt]
    exact Nat.cast_le.1 this

/-- Layout of a tree dealt into rows. -/
structure UnitLay {n : ℕ} {G : SimpleGraph (Fin n)} {C E : Type} [Fintype C] {K : Fk C E} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ : ℕ}
    {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ} (rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b)
    (L n₁ Zb kB W_row kt κ : ℕ) (s ρ : ℝ) where
  ln : rp.X → ℕ
  hpos : ∀ x, 0 < ln x
  hln_sum : ∑ x, ln x = rp.H
  A_ty : Type
  fA : Fintype A_ty
  Ix_n : ℕ
  m' : ℕ
  g_row : ℕ
  σ : Fin 24 → Equiv.Perm (Fin rp.v)
  τ : Fin 24 → Equiv.Perm (Fin rp.K_rows)
  φ : A_ty → Ru rp.K_rows rp.v
  /-- `sq`: units with reserved packets a row; `nB`: links between rows. -/
  sq : ℕ
  nB : ℕ
  hnB : 1 ≤ nB
  ps : Fin nB × Fin 24 → Fin rp.v
  ru : Ru rp.K_rows rp.v ⊕ A_ty → rp.X
  hh : Fin Ix_n → rp.X
  cr : Fin Ix_n → Fin rp.K_rows
  hhIx : Fin Ix_n → Ru rp.K_rows rp.v
  D : Dsg (rp.U.uf ln hpos rp.x₀ rp.ct_u) (Fin rp.K_rows) (Nk rp.K_rows rp.v lamN aN nB A_ty × Bool) (Fin Ix_n) (Fin rp.K_bun) C
  ok : D.Wk K U₁ rp.c₀ m' rp.ct_sp kB
  net : D.Net σ τ φ ps ru
  hZb : D.Zb = Zb
  hn₁ : D.n₁ = n₁
  hσ : ∀ T : Finset (Fin rp.v × Bool), min T.card Tᶜ.card ≤ 4 *
    ((univ.filter fun p : Fin 24 × Fin rp.v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card +
     (univ.filter fun p : Fin (24 + 0) × Fin rp.v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card)
  hτ : ∀ S : Finset (Fin rp.K_rows), 2 * S.card ≤ rp.K_rows →
    S.card ≤ (univ.filter fun p : Fin 24 × Fin rp.K_rows => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card
  hφ : Function.Injective φ
  hp_inj : Function.Injective ps
  hhIx_inj : Function.Injective hhIx
  hhh_eq : ∀ i, hh i = ru (.inl (hhIx i)) ∧ cr i = (hhIx i).1
  hhh_ok : ∀ i, D.base (hh i) = some (cr i) ∧ D.zk (hh i) = some i
  hmn : ∀ e k, ¬ D.mn (e, k) →
    (∃ y : A_ty, ∃ j : Fin aN, e = .inr (.inr (.inl (y, j)))) ∨
    (∃ t : Fin nB × Fin 24, ∃ c : Fin rp.K_rows, e = .inr (.inr (.inr (t, c))))
  hx₁ : ¬ D.lg rp.x₁ ∧ (rp.U.uf ln hpos rp.x₀ rp.ct_u).len rp.x₁ = 1 ∧ D.gk U₁ rp.c₀ rp.x₁ ∧
    (rp.U.uf ln hpos rp.x₀ rp.ct_u).up rp.x₁ = some (.inr rp.y₁) ∧ ∀ y, (rp.U.uf ln hpos rp.x₀ rp.ct_u).up y ≠ some (.inr rp.x₁)
  htl_card : ∀ β : Bool, (univ.filter fun x => D.tl x ∧ D.hf x = β).card = rp.K_rows * (kt * g_row)
  htq_card : ∀ β : Bool, (univ.filter fun x => D.tq x ∧ D.hf x = β).card = rp.K_rows * g_row
  hbase_card : ∀ c, (univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => D.base p.1 = some c).card ≤ W_row
  hsh_spec : ∀ x, ¬ D.lg x →
    (shD (rp.U.C x).length = 0 ∧ ln x = 1 ∧ ((rp.U.C x).length : ℤ) = 1) ∨
    (12 ≤ shD (rp.U.C x).length ∧ 64 * shD (rp.U.C x).length ≤ W ∧ shD (rp.U.C x).length % 8 = 4 ∧
      ln x = 2 ∧ ((rp.U.C x).length : ℤ) = 2 * (2 * shD (rp.U.C x).length + 1))
  hlg_spec : ∀ x, D.lg x → 2 ≤ ln x ∧ (((rp.U.C x).length : ℤ) - ln x) % 2 = 0 ∧ ln x ≤ 3 * T_u + 7
  hneed_j : ∀ j : {x : rp.X // D.lg x},
    |need W (fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => p.1) (fun x => ((rp.U.C x).length : ℤ))
      (fun x => ¬ D.lg x) (fun x => shD (rp.U.C x).length) D.ctr (D.sd K) j.1| < 7 * (2 * W + 1)
  hneed_c : ∀ c : Fin rp.K_rows,
    |∑ x ∈ univ.filter (fun _ : Fin rp.v × Bool => True),
        need W (fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => p.1) (fun x => ((rp.U.C x).length : ℤ))
          (fun x => ¬ D.lg x) (fun x => shD (rp.U.C x).length) D.ctr (D.sd K) (ru (.inl (c, x))) +
      ∑ y ∈ univ.filter (fun y : A_ty => (φ y).1 = c),
        need W (fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => p.1) (fun x => ((rp.U.C x).length : ℤ))
          (fun x => ¬ D.lg x) (fun x => shD (rp.U.C x).length) D.ctr (D.sd K) (ru (.inr y))| < 3 * (2 * W + 1)
  h_x0_len : 1 < ln rp.x₀
  h_G0_le : ((univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => (D.lay K U₁ rp.c₀ m').st p = .g).card : ℝ) ≤ 2 * β * rp.H
  h_m_lo : β / 5 * rp.H ≤ m'
  h_m_hi : (m' : ℝ) ≤ β / 4 * rp.H
  h_Ix_eq : Ix_n = ⌊(1 / 10^28 * s - ρ₂) * (20 * u * rp.b')⌋₊
  h_Ix_lo : 1 / 10^28 * s * rp.H ≤ Ix_n + ρ * rp.H / 24
  h_Ix_hi : (Ix_n : ℝ) ≤ 1 / 10^28 * s * rp.H + ρ * rp.H / 48
  h_An_lo : (2 / 10^28 * s - β / 100) * (20 * u * rp.b') ≤ (2 * Ix_n : ℕ)
  h_An_hi : ((2 * Ix_n : ℕ) : ℝ) + ρ₂ * (20 * u * rp.b') ≤ 2 / 10^28 * s * (20 * u * rp.b')
  h_g_big : 2 * (rp.K_rows : ℝ) ≤ 28 * (L : ℝ) * (2 * Ix_n : ℕ) * 10^14
  h_g_row_def : ∃ θ : ℝ, 1 / (2 * 10^14) ≤ (κ : ℝ) * θ ∧ (κ : ℝ) * θ ≤ 1 / 10^14 ∧
    ((2 * (rp.K_rows * (kt * g_row)) : ℕ) : ℝ) * θ = 28 * (L : ℝ) * (2 * Ix_n : ℕ)
  h_rest_hi : (2 * m' + (univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => (D.lay K U₁ rp.c₀ m').st p = .g).card +
      (univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => (D.lay K U₁ rp.c₀ m').st p = .z).card +
      (univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => ∃ r i σ, (D.lay K U₁ rp.c₀ m').st p = .b r i σ).card : ℝ) ≤ 4 * β * rp.H
  h_fz_card : 2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 8 * Fintype.card {p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P // D.fz p.1} + 100 ≤ rp.b'
  h_y2_le : ((5 * Fintype.card {p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P // D.fz p.1} : ℕ) : ℝ) ≤ η * rp.b'
  h_S0_le : ((univ.filter fun p : (rp.U.uf ln hpos rp.x₀ rp.ct_u).P => (D.lay K U₁ rp.c₀ m').st p = .z).card : ℝ) ≤ β / 10 * rp.H
  h_V1_le : (((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * Zb : ℕ) : ℝ) ≤ 2 / 10^4 * (20 * u * rp.b')
  h_e_W : 2 * e < 2 * W + 1 ∧ 100 * (((W / 200 : ℕ) : ℤ) + 8 * (4 * (e + 12 + 2 * b) + 8)) ≤ W
  /-- `18(W+2b)`: allowance of a unit for seven reserved packets and four sides of late contacts. -/
  h_net_cap : 2 * (7 * (2 * W + 1) + 18 * (W + 2 * b) + (2 * e + 8 * (3 * T_u + 7))) + (2 * (W / 200 : ℕ) : ℤ) * 2 ≤ (2 * (W / 200 : ℕ) : ℤ) * lamN ∧
    (3 * (2 * W + 1) + 18 * (W + 2 * b) * sq + 4 * (v₀ : ℤ) * (2 * e + 8 * (3 * T_u + 7))) ≤ (2 * (W / 200 : ℕ) : ℤ) * nB ∧
    (7 * (2 * W + 1) + 18 * (W + 2 * b) + (2 * e + 8 * (3 * T_u + 7))) ≤ (2 * (W / 200 : ℕ) : ℤ) * aN
  hDlg : ∀ x, D.lg x ↔ T_u * (2 * W + 1) ≤ (rp.U.C x).length
  hDbase : D.base = rp.base
  hDhf : D.hf = rp.hf
  hDfz : ∀ x, D.fz x ↔ ¬ D.lg x ∧ x ∈ rp.X_cut ∧ (∀ r c, x ≠ rp.cu r c) ∧ ¬ D.sk U₁ rp.c₀ x
  hDcu : D.cu = rp.cu
  hDsu : ∀ i (hi : i < U₁), D.su i = rp.su ⟨i, hi⟩
  hDtl : ∀ x, D.tl x → rp.Tc x ∧ rp.base x ≠ none

section spread
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C E : Type} [Fintype C] {K : Fk C E} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ : ℕ}
    {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ} {rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b}
    {L n₁ Zb kB W_row kt κ : ℕ} {s ρ : ℝ}

/-- The long unit `y` outside the rows carries a bundle or a side block of a unit in `Ct`. -/
def UnitLay.Sy (P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ) (Ct : Finset rp.X) (y : P.A_ty) : Prop :=
  (∃ r, P.D.pu r = P.ru (.inr y)) ∨ ∃ v : {v : (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).P // ¬ P.D.lg v.1}, v.1.1 ∈ Ct ∧ (P.D.ho (.inl v)).1 = P.ru (.inr y)

/-- Bundles and side blocks of `Ct` are spread: at most two side blocks a unit, at most `sq` such units attached to a row. -/
structure UnitLay.Spread (P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ) (Ct : Finset rp.X) : Prop where
  row : ∀ (S : Finset P.A_ty) (c), (∀ y ∈ S, P.Sy Ct y ∧ (P.φ y).1 = c) → S.card ≤ P.sq
  two : ∀ x, (univ.filter fun v : {v : (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).P // ¬ P.D.lg v.1} => v.1.1 ∈ Ct ∧ (P.D.ho (.inl v)).1 = x).card ≤ 2
end spread

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **Layout of a tree dealt into rows.** -/
theorem unit_lay {n : ℕ} {G : SimpleGraph (Fin n)} {C E : Type} [Fintype C] [Fintype E] {K : Fk C E} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ : ℕ}
    {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ} (rp : UnitRows G K kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b)
    {L n₁ Zb kB W_row kt κ : ℕ} {s ρ : ℝ} (hK : K.Ok 1200) (hC : Fintype.card C ≤ 528)
    (hU₁ : 2 ≤ U₁) (hL : L = 108000 * 1022) (hn₁ : n₁ = 500 + 14 + 14 * L) (hZb : Zb = ZbC U₁)
    (hTu : T_u = 10^5 * Zb + 2 * n₁ + 10^12 + K.n + 2 * U₁ + 2000)
    (hε0 : 0 < ε₃) (hε_sm : ε₃ ≤ 1 / T_u) (hkt : 1 ≤ kt) (hkt3 : kt ≤ 3) (hκ : 1 ≤ κ) (hκs : (κ : ℝ) * s ≤ ε₃)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hs_bd : s ≤ 1 / (10^6 * T_u))
    (hkB : 1 ≤ kB) (hkBΔ : Δ ≤ kB)
    (hu : 0 < u) (hρ : 0 < ρ) (hβ : 0 < β) (hρ₂ : 0 < ρ₂)
    (hsβ : β ≤ s / 10^30) (hρ₂β : ρ₂ ≤ β / 1000) (hbu : 3 ≤ β * u)
    (hρ₂_sq : ρ₂ ≤ (β * s)^2 / 10^66) (hβρ : β ≤ ρ / 1000) (hρ₂1 : ρ₂ ≤ 1 / 10^66)
    (hv0_1 : 1000000 ≤ v₀) (hv0_2 : 10^20 / s ≤ (v₀ : ℝ)) (hv0_5 : (10:ℝ)^15 ≤ (v₀ : ℝ) * β)
    (hWrow : W_row = max (3 * Fintype.card K.J) (2 * v₀ * (3 * T_u + 8)))
    (hsh : Shifts W e b)
    (he_le : e ≤ 18 + 16 * (2 * (20000 + 40000) + 1))
    (hb_le : (40000 : ℤ) * b ≤ 2 * W)
    (hW_11 : 10^11 ≤ W) (hW_vT : 10^9 * v₀ * T_u ≤ W)
    {Ct : Finset rp.X} (hCtN : Ct ⊆ rp.N_all) (hCt1 : ∀ x ∈ Ct, (rp.U.C x).length = 1) (hCtK : (Ct.card : ℝ) ≤ ρ₂ * rp.H) :
    ∃ P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ, P.Spread Ct := by
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  -- units with reserved packets a row
  obtain ⟨hrow2, sq, hsq, hv0_5, hv0_6, hCtK⟩ := row_load (T_u := T_u) (v₀ := v₀) (v := rp.v) (K := rp.K_rows) (Kt := rp.K_tot) (Kb := rp.K_bun) (Ct := Ct.card) (H := rp.H) (by omega) (by omega)
    (by have := rp.h_even_ok.2.2.2; have := rp.h_q_ok.1; have := rp.h_q_ok.2.1; omega) hs0 hs1 hs_bd hβ (by linarith only [hsβ, hs1]) hρ₂ hρ₂_sq hv0_2 hv0_5 rp.h_row_lg_ge
    (rp.hK_split.1.trans_le (Nat.sub_le _ _)) rp.h_Ktot_hi rp.h_v_lt rp.h_Kbun_le hCtK
  obtain ⟨nB, hnB⟩ : ∃ nB : ℕ, nB = 10000*sq := ⟨_, rfl⟩
  have hv0_5 : 10^10 * (nB : ℝ) ≤ (v₀ : ℝ) * β := by rw [hnB]; push_cast; linarith only [hv0_5]
  have hTu_12 : 10^12 ≤ T_u := by omega
  have hZb_ge : 4 ≤ Zb ∧ U₁ + 12 ≤ 8 * Zb ∧ 2 + 576 * lamN + 2 * aN + 6 < Zb ∧ U₁ + 2 + 2 * aN + U₁ + 2 < Zb :=
    hZb ▸ ZbC_ge U₁
  have hβ1 : β ≤ 1 := by linarith
  have hρ₂_le1 : ρ₂ ≤ 1 := by linarith
  have hsT : s ≤ 1 / T_u := hs_bd.trans (div_le_div_of_nonneg_left one_pos.le hTu_pos (by linarith only [hTu_pos]))
  have hκR : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hs_ε : s ≤ ε₃ := (le_mul_of_one_le_left hs0.le hκR).trans hκs
  have hZb_eq : Zb = ZbC U₁ := hZb
  clear hZb
  let U := rp.U
  let lg : rp.X → Prop := fun x => T_u * (2 * W + 1) ≤ (U.C x).length
  have hHR_pos : (0 : ℝ) < rp.H := by
    have := rp.h_even_ok.2.2.2; have := rp.h_q_ok.1; have := rp.h_q_ok.2.1; exact_mod_cast (show 0 < rp.H by omega)
  have hHb'_lo : 20 * u * rp.b' ≤ rp.H := by have := rp.h_even_ok.2.2.2; omega
  have hHb'_hi : rp.H ≤ 26 * u * rp.b' := by
    have hT3 := rp.h_even_ok.2.2.1
    have hHeq := rp.h_even_ok.2.2.2
    have hu1 : 1 ≤ u := hu
    calc rp.H = 20 * u * rp.b' + 2 * rp.T' := hHeq.symm
      _ ≤ 20 * u * rp.b' + 6 * rp.b' := by omega
      _ = (20 * u + 6) * rp.b' := by ring
      _ ≤ (26 * u) * rp.b' := Nat.mul_le_mul_right _ (by omega)
      _ = 26 * u * rp.b' := by ring
  have hQ5_H := rp.sz1
  have hKrows_lo : 0.98 * (rp.K_tot : ℝ) ≤ rp.K_rows := by
    have h1 : (rp.K_rows : ℝ) + rp.K_gr = rp.K_tot := by
      have := rp.hK_split; exact_mod_cast (by omega : rp.K_rows + rp.K_gr = rp.K_tot)
    have h2 : β / 50 * (rp.K_tot : ℝ) ≤ 0.02 * (rp.K_tot : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ1]) (Nat.cast_nonneg _)
    linarith only [h1, rp.hKgr_hi, h2]
  have hbase_of_ba : ∀ x (c : Fin rp.K_rows), rp.base x = some c ↔
      rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ := fun x c => by
    rw [rp.hbase_def]
    rcases h : rp.base_all x with _ | c'
    · simp
    · dsimp only
      split_ifs with hlt
      · constructor
        · intro e; cases e; congr 1
        · intro e; cases e; rfl
      · constructor
        · intro e; cases e
        · intro e; cases e; exact absurd c.2 hlt
  -- the long units: which row they belong to, on which side, and the gluing edges
  let A_ty : Type := {x : rp.X // lg x ∧ rp.base x = none}
  let RuLg (c : Fin rp.K_rows) (β' : Bool) := {x : rp.X // lg x ∧ rp.base x = some c ∧ rp.hf x = β'}
  have hRuLg_card : ∀ c β', Fintype.card (RuLg c β') = rp.v := fun c β' => by
    rw [Fintype.card_subtype]
    have hsum := rp.hV_sum 0 ⟨c.1, by have := rp.hK_split; omega⟩ β'
    rw [← rp.hV0_eq] at hsum
    have hf1 : (univ.filter fun x : rp.X => lg x ∧ rp.base x = some c ∧ rp.hf x = β') =
        (univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β').filter lg := by
      ext x; simp only [mem_filter, mem_univ, true_and, hbase_of_ba]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
    rw [hf1, ← hsum, sum_boole, Nat.cast_id]
  let e_ru : ∀ c β', Fin rp.v ≃ RuLg c β' := fun c β' =>
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hRuLg_card c β'])
  let ru : Ru rp.K_rows rp.v ⊕ A_ty → rp.X
    | .inl (c, i, β') => (e_ru c β' i).1
    | .inr y => y.1
  have hru_br : ∀ c i β', rp.base (ru (.inl (c, i, β'))) = some c ∧ rp.hf (ru (.inl (c, i, β'))) = β' :=
    fun c i β' => (e_ru c β' i).2.2
  have hru_ba : ∀ y : A_ty, rp.base (ru (.inr y)) = none := fun y => y.2.2
  have hru_inj : Function.Injective ru := by
    rintro (⟨c, i, β'⟩ | y) (⟨c', i', β''⟩ | y') h
    · have h1 := hru_br c i β'; have h2 := hru_br c' i' β''
      rw [h] at h1
      obtain rfl := Option.some.inj (h1.1.symm.trans h2.1)
      obtain rfl := h1.2.symm.trans h2.2
      exact congrArg Sum.inl (congrArg (fun j => (c, j, β')) ((e_ru c β').injective (Subtype.ext h)))
    · exfalso; have h1 := (hru_br c i β').1; rw [h, hru_ba y'] at h1; cases h1
    · exfalso; have h1 := (hru_br c' i' β'').1; rw [← h, hru_ba y] at h1; cases h1
    · exact congrArg Sum.inr (Subtype.ext h)
  have hru_lg : ∀ x, lg x ↔ ∃ w, ru w = x := fun x => by
    constructor
    · intro hlg
      rcases hb : rp.base x with _ | c
      · exact ⟨.inr ⟨x, hlg, hb⟩, rfl⟩
      · let z : RuLg c (rp.hf x) := ⟨x, hlg, hb, rfl⟩
        exact ⟨.inl (c, (e_ru c (rp.hf x)).symm z, rp.hf x), by
          show (e_ru c (rp.hf x) ((e_ru c (rp.hf x)).symm z)).1 = x; simp [z]⟩
    · rintro ⟨(⟨c, i, β'⟩ | y), rfl⟩
      · exact (e_ru c β' i).2.1
      · exact y.2.1
  have hAty_card : Fintype.card A_ty = (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card :=
    Fintype.card_subtype _
  have hRu_card : Fintype.card (Ru rp.K_rows rp.v) = 2 * rp.v * rp.K_rows := by
    simp only [Ru, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hvB : nB * 24 ≤ rp.v := by
    have h7 : 16*T_u*(nB*24) ≤ 16*T_u*rp.v := by
      refine le_trans (le_trans ?_ hv0_6) hrow2
      rw [hnB]; calc 16*T_u*(10000*sq*24) = 3840000*(T_u*sq) := by ring
        _ ≤ 10^7*(T_u*sq) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 10^7*T_u*sq := by ring
    exact Nat.le_of_mul_le_mul_left h7 (by omega)
  obtain ⟨ps, hp_inj⟩ := exists_inj_le (α := Fin nB × Fin 24) (β := Fin rp.v) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; exact hvB)
  obtain ⟨σ, hσ⟩ := double_expander rp.v 0
  obtain ⟨τ, hτ⟩ := exists_expander rp.K_rows
  have hx₀_base : rp.base rp.x₀ = none := by
    rw [rp.hbase_def, rp.hbase_all_excl rp.x₀ (by rw [rp.hXexcl_def]; exact mem_union_left _ rp.hx₀_cut)]
  let y₀ : A_ty := ⟨rp.x₀, rp.hx₀_lg, hx₀_base⟩
  have hpu_fit : Fintype.card (Fin rp.K_bun) ≤ (univ.filter fun y : A_ty => y ≠ y₀).card := by
    rw [Fintype.card_fin, show (univ.filter fun y : A_ty => y ≠ y₀) = univ.erase y₀ by ext y; simp,
      card_erase_of_mem (mem_univ y₀), card_univ, hAty_card]
    have hfit := rp.h_Kbun_fit
    dsimp only [lg, U] at *; omega
  obtain ⟨puA, hpuA_inj, hpuA_mem⟩ := exists_inj_finset (α := Fin rp.K_bun) (univ.filter fun y : A_ty => y ≠ y₀) hpu_fit
  let pu : Fin rp.K_bun → rp.X := fun r => (puA r).1
  have hpu1 : ∀ r, lg (pu r) ∧ rp.base (pu r) = none ∧ pu r ≠ rp.x₀ := fun r =>
    ⟨(puA r).2.1, (puA r).2.2, fun e => (mem_filter.1 (hpuA_mem r)).2 (Subtype.ext e)⟩
  have hpu2 : ∀ r r', pu r = pu r' → r = r' := fun r r' e => hpuA_inj (Subtype.ext e)
  -- Pick `Ix_n`, `hhIx`, `hh`, `cr`, `zk`
  let Ix_n : ℕ := ⌊(1 / 10^28 * s - ρ₂) * (20 * u * rp.b')⌋₊
  have hρ_sq_le : ρ₂ ≤ β * s / 10^66 := by
    have hβs0 : 0 ≤ β * s := mul_nonneg hβ.le hs0.le
    have hβs1 : β * s ≤ 1 := mul_le_one₀ hβ1 hs0.le hs1
    have hsq : (β * s)^2 ≤ β * s := by
      have := mul_le_mul_of_nonneg_left hβs1 hβs0
      linarith only [this]
    linarith only [hρ₂_sq, div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 10^66)]
  have h_sρ_pos : 0 < 1 / 10^28 * s - ρ₂ := by
    have h1 : β * s / 10^66 ≤ s / 10^66 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hs0.le hβ1) (by norm_num)
    linarith only [hρ_sq_le, h1, hs0]
  have huR_nn : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hbR_nn : (0 : ℝ) ≤ rp.b' := Nat.cast_nonneg _
  have hM_nn : (0 : ℝ) ≤ 20 * (u : ℝ) * rp.b' := mul_nonneg (mul_nonneg (by norm_num) huR_nn) hbR_nn
  have hIx_hi_raw : (Ix_n : ℝ) ≤ (1 / 10^28 * s - ρ₂) * (20 * u * rp.b') :=
    Nat.floor_le (mul_nonneg h_sρ_pos.le hM_nn)
  have hIx_lo_raw : (1 / 10^28 * s - ρ₂) * (20 * u * rp.b') - 1 < (Ix_n : ℝ) := by
    dsimp only [Ix_n]
    linarith only [Nat.lt_floor_add_one ((1 / 10^28 * s - ρ₂) * (20 * u * rp.b'))]
  have hM_le_H : 20 * (u : ℝ) * rp.b' ≤ rp.H := by
    have h1 : ((20 * u * rp.b' : ℕ) : ℝ) ≤ rp.H := Nat.cast_le.2 hHb'_lo
    push_cast at h1; exact h1
  have hM_hi_H : (rp.H : ℝ) ≤ (1 + β / 10) * (20 * (u : ℝ) * rp.b') := by
    have t3 : (rp.T' : ℝ) ≤ 3 * rp.b' := by exact_mod_cast rp.h_even_ok.2.2.1
    have hH : (rp.H : ℝ) = 20 * (u : ℝ) * rp.b' + 2 * rp.T' := by
      have h1 : (rp.H : ℝ) = ((20 * u * rp.b' : ℕ) : ℝ) + 2 * rp.T' := by exact_mod_cast rp.h_even_ok.2.2.2.symm
      push_cast at h1; exact h1
    have h6 : 6 * (rp.b' : ℝ) ≤ β / 10 * (20 * (u : ℝ) * rp.b') := by
      have hbu' := mul_le_mul_of_nonneg_right hbu hbR_nn
      linarith only [hbu']
    linarith only [hH, t3, h6]
  have hM_ge_half : (rp.H : ℝ) / 2 ≤ 20 * (u : ℝ) * rp.b' := by
    have h1 : 1 + β / 10 ≤ 2 := by linarith only [hβ1]
    have h2 := mul_le_mul_of_nonneg_right h1 hM_nn
    linarith only [hM_hi_H, h2]
  have hQ5_H_mul : 10^9 * (u : ℝ) * T_u * v₀ ≤ rp.H * (β * ρ₂) :=
    (div_le_iff₀ (mul_pos hβ hρ₂)).1 hQ5_H
  have hIx_lo_H : 1 / 10^28 * s * rp.H ≤ Ix_n + ρ * rp.H / 24 := by
    have h1_le : (1 : ℝ) ≤ ρ * rp.H / 100 := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) * T_u * v₀ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) (by exact_mod_cast (show 1 ≤ T_u by omega))) (by exact_mod_cast (show 1 ≤ v₀ by omega))
      have h2 : β * ρ₂ ≤ ρ / 1000 :=
        (mul_le_of_le_one_right hβ.le hρ₂_le1).trans hβρ
      have h3 : (rp.H : ℝ) * (β * ρ₂) ≤ rp.H * (ρ / 1000) := mul_le_mul_of_nonneg_left h2 hHR_pos.le
      linarith only [h1, hQ5_H_mul, h3]
    have hs_nn28 : (0 : ℝ) ≤ 1 / 10^28 * s := mul_nonneg (by norm_num) hs0.le
    have h2 : 1 / 10^28 * s * rp.H ≤ 1 / 10^28 * s * (20 * (u : ℝ) * rp.b') + β / 10 * rp.H := by
      have ha := mul_le_mul_of_nonneg_left hM_hi_H hs_nn28
      have hsc : 1 / 10^28 * s ≤ 1 := by linarith only [hs1, hs0]
      have hb1 : 1 / 10^28 * s * (β / 10 * (20 * (u : ℝ) * rp.b')) ≤ 1 * (β / 10 * (20 * (u : ℝ) * rp.b')) :=
        mul_le_mul_of_nonneg_right hsc (mul_nonneg (div_nonneg hβ.le (by norm_num)) hM_nn)
      have hb2 : β / 10 * (20 * (u : ℝ) * rp.b') ≤ β / 10 * rp.H :=
        mul_le_mul_of_nonneg_left hM_le_H (div_nonneg hβ.le (by norm_num))
      linarith only [ha, hb1, hb2]
    have hρM : ρ₂ * (20 * (u : ℝ) * rp.b') ≤ ρ₂ * rp.H := mul_le_mul_of_nonneg_left hM_le_H hρ₂.le
    have hρH : (ρ₂ + β / 10) * rp.H ≤ (ρ / 24 - ρ / 100) * rp.H := by
      have hc : ρ₂ + β / 10 ≤ ρ / 24 - ρ / 100 := by linarith only [hρ₂β, hβρ, hρ]
      exact mul_le_mul_of_nonneg_right hc hHR_pos.le
    linarith only [hIx_lo_raw, h2, hρM, h1_le, hρH]
  have hIx_hi_H : (Ix_n : ℝ) ≤ 1 / 10^28 * s * rp.H + ρ * rp.H / 48 := by
    have h1 : (Ix_n : ℝ) ≤ 1 / 10^28 * s * (20 * (u : ℝ) * rp.b') :=
      hIx_hi_raw.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ₂]) hM_nn)
    have h2 : 1 / 10^28 * s * (20 * (u : ℝ) * rp.b') ≤ 1 / 10^28 * s * rp.H :=
      mul_le_mul_of_nonneg_left hM_le_H (mul_nonneg (by norm_num) hs0.le)
    have h3 : (0 : ℝ) ≤ ρ * rp.H / 48 := div_nonneg (mul_nonneg hρ.le hHR_pos.le) (by norm_num)
    linarith only [h1, h2, h3]
  have hAn_lo : (2 / 10^28 * s - β / 100) * (20 * (u : ℝ) * rp.b') ≤ (2 * Ix_n : ℕ) := by
    have h1_le : (1 : ℝ) ≤ β / 1000 * (20 * (u : ℝ) * rp.b') := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) * T_u * v₀ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) (by exact_mod_cast (show 1 ≤ T_u by omega))) (by exact_mod_cast (show 1 ≤ v₀ by omega))
      have h2 : (rp.H : ℝ) * (β * ρ₂) ≤ rp.H * β := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hβ.le hρ₂_le1) hHR_pos.le
      have h3 : β * (rp.H / 2) ≤ β * (20 * (u : ℝ) * rp.b') := mul_le_mul_of_nonneg_left hM_ge_half hβ.le
      linarith only [h1, hQ5_H_mul, h2, h3]
    have h2 : (2 / 10^28 * s - 2 * ρ₂) * (20 * (u : ℝ) * rp.b') - 2 ≤ (2 * Ix_n : ℕ) := by
      push_cast; linarith only [hIx_lo_raw]
    have h3 : (2 / 10^28 * s - β / 100) * (20 * (u : ℝ) * rp.b') ≤
        (2 / 10^28 * s - 2 * ρ₂ - 2 * β / 1000) * (20 * (u : ℝ) * rp.b') :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ₂β, hβ]) hM_nn
    linarith only [h1_le, h2, h3]
  have hAn_hi : ((2 * Ix_n : ℕ) : ℝ) + ρ₂ * (20 * (u : ℝ) * rp.b') ≤ 2 / 10^28 * s * (20 * (u : ℝ) * rp.b') := by
    have hρM_nn : (0 : ℝ) ≤ ρ₂ * (20 * (u : ℝ) * rp.b') := mul_nonneg hρ₂.le hM_nn
    push_cast; linarith only [hIx_hi_raw, hρM_nn]
  have hIx_fit : Ix_n ≤ 2 * rp.v * rp.K_rows := by
    have h1 : (Ix_n : ℝ) ≤ 1 / 10^28 * s * rp.H := by
      have ha : (Ix_n : ℝ) ≤ 1 / 10^28 * s * (20 * (u : ℝ) * rp.b') :=
        hIx_hi_raw.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ₂]) hM_nn)
      exact ha.trans (mul_le_mul_of_nonneg_left hM_le_H (mul_nonneg (by norm_num) hs0.le))
    have h2 : 1 / 10^28 * s ≤ 1 / (4 * T_u) := by
      have hs1' : s ≤ 1 / T_u := hsT
      have hm1 := mul_le_mul_of_nonneg_left hs1' (by norm_num : (0 : ℝ) ≤ 1 / 10^28)
      have hsm := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 10^28 ≤ 1 / 4) (div_nonneg one_pos.le hTu_pos.le)
      linarith only [hm1, hsm, show (1 / 4 : ℝ) * (1 / T_u) = 1 / (4 * T_u) by ring]
    have h3 : (Ix_n : ℝ) ≤ ((2 * rp.v * rp.K_rows : ℕ) : ℝ) :=
      h1.trans ((mul_le_mul_of_nonneg_right h2 hHR_pos.le).trans (by rw [one_div_mul_eq_div]; exact rp.h_row_lg_ge))
    exact_mod_cast h3
  obtain ⟨hhIx, hhIx_inj⟩ := exists_inj_le (α := Fin Ix_n) (β := Ru rp.K_rows rp.v) (by
    rw [Fintype.card_fin, hRu_card]; exact hIx_fit)
  let hh : Fin Ix_n → rp.X := fun i => ru (.inl (hhIx i))
  let cr : Fin Ix_n → Fin rp.K_rows := fun i => (hhIx i).1
  let zk : rp.X → Option (Fin Ix_n) := fun x =>
    if h : ∃ i : Fin Ix_n, hh i = x then some h.choose else none
  have hhh_inj : Function.Injective hh := fun i i' e => hhIx_inj (Sum.inl.inj (hru_inj e))
  have hhh_ok : ∀ i, rp.base (hh i) = some (cr i) ∧ zk (hh i) = some i := fun i => by
    refine ⟨(hru_br (hhIx i).1 (hhIx i).2.1 (hhIx i).2.2).1, ?_⟩
    have hex : ∃ j, hh j = hh i := ⟨i, rfl⟩
    simp only [zk, dif_pos hex]
    exact congrArg some (hhh_inj hex.choose_spec)
  have hzk1 : ∀ x i, zk x = some i → lg x := fun x i hx => by
    by_cases hex : ∃ j, hh j = x
    · simp only [zk, dif_pos hex] at hx; cases hx
      rw [← hex.choose_spec]; exact (hru_lg _).2 ⟨.inl (hhIx hex.choose), rfl⟩
    · simp only [zk, dif_neg hex] at hx; cases hx
  have hzk2 : ∀ x x' i, zk x = some i → zk x' = some i → x = x' := fun x x' i h1 h2 => by
    have ex1 : ∃ j, hh j = x := by by_cases h : ∃ j, hh j = x; exact h; simp only [zk, dif_neg h] at h1; cases h1
    have ex2 : ∃ j, hh j = x' := by by_cases h : ∃ j, hh j = x'; exact h; simp only [zk, dif_neg h] at h2; cases h2
    simp only [zk, dif_pos ex1] at h1; simp only [zk, dif_pos ex2] at h2
    rw [← ex1.choose_spec, ← ex2.choose_spec, Option.some.inj h1, Option.some.inj h2]
  -- Pick `g_row`, `θ`, `tl`, `tq`, `x₁`, `y₁`, `m'`, `rp_blk`
  have hsH_nn : (0 : ℝ) ≤ s * rp.H := mul_nonneg hs0.le hHR_pos.le
  have h_g_big3 : 6 * (rp.K_rows : ℝ) ≤ 28 * (L : ℝ) * (2 * Ix_n : ℕ) * 10^14 := by
    have hK_hi : 2 * (rp.K_rows : ℝ) ≤ 4 * rp.H / v₀ := by
      have : (rp.K_rows : ℝ) ≤ rp.K_tot := by exact_mod_cast (by have := rp.hK_split; omega : rp.K_rows ≤ rp.K_tot)
      linarith only [this, rp.h_Ktot_hi, show 2 * (2 * (rp.H : ℝ) / v₀) = 4 * rp.H / v₀ by ring]
    have h4v : 4 * (rp.H : ℝ) / v₀ ≤ 4 / 10^20 * s * rp.H := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < v₀ by omega))]
      have h1 := (div_le_iff₀ hs0).1 hv0_2
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 10^20) hHR_pos.le)
      have heq1 : (4 / 10^20 * s * (rp.H : ℝ)) * (v₀ : ℝ) = (v₀ : ℝ) * s * (4 / 10^20 * rp.H) := by ring
      have heq2 : 10^20 * (4 / 10^20 * (rp.H : ℝ)) = 4 * rp.H := by ring
      linarith only [h2, heq1, heq2]
    have hAn_ge : (1 / 10^29 * s) * rp.H ≤ (2 * Ix_n : ℕ) := by
      have h1 : 2 / 10^29 * s ≤ 2 / 10^28 * s - β / 100 := by linarith only [hsβ, hs0]
      have h2 : (2 / 10^29 * s) * ((rp.H : ℝ) / 2) ≤ (2 / 10^28 * s - β / 100) * (20 * (u : ℝ) * rp.b') :=
        mul_le_mul h1 hM_ge_half (div_nonneg hHR_pos.le (by norm_num)) (by linarith only [h1, hs0])
      have heq : (2 / 10^29 * s) * ((rp.H : ℝ) / 2) = (1 / 10^29 * s) * rp.H := by ring
      linarith only [heq, h2, hAn_lo]
    have hL_ge : (10^8 : ℝ) ≤ L := by rw [hL]; norm_num
    have hLmul : 28 * (10^8 : ℝ) * ((1 / 10^29 * s) * rp.H) * 10^14 ≤ 28 * (L : ℝ) * ((2 * Ix_n : ℕ) : ℝ) * 10^14 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hL_ge (by norm_num)) hAn_ge
          (mul_nonneg (mul_nonneg (by norm_num) hs0.le) hHR_pos.le) (by norm_num [hL])) (by norm_num)
    have h3K : (12 / 10^20 : ℝ) * (s * rp.H) ≤ (28 * 10^8 * (1 / 10^29) * 10^14 : ℝ) * (s * rp.H) :=
      mul_le_mul_of_nonneg_right (by norm_num) hsH_nn
    have hcf : (4 / 10^20 : ℝ) * (s * rp.H) ≤ (28 * 10^8 * (1 / 10^29) * 10^14 : ℝ) * (s * rp.H) :=
      mul_le_mul_of_nonneg_right (by norm_num) hsH_nn
    linarith only [hK_hi, h4v, hcf, hLmul, hsH_nn, h3K]
  have hktR : (1 : ℝ) ≤ kt := by exact_mod_cast hkt
  have hkt3R : (kt : ℝ) ≤ 3 := by exact_mod_cast hkt3
  have h_g_big : 2 * (rp.K_rows : ℝ) ≤ 28 * (L : ℝ) * (2 * Ix_n : ℕ) * 10^14 := by
    linarith only [h_g_big3, Nat.cast_nonneg (α := ℝ) rp.K_rows]
  have hAκ : ((κ * (2 * Ix_n) : ℕ) : ℝ) = κ * ((2 * Ix_n : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨g_row, θ', hg_row1, hθ1, hθ2, hθe', hg_row_le'⟩ := pick_g_theta (K := kt * rp.K_rows) (L := L) (An := κ * (2 * Ix_n))
    (Nat.mul_pos hkt rp.h_Krows_ge) (by
      have h1 : 2 * ((kt * rp.K_rows : ℕ) : ℝ) ≤ 6 * rp.K_rows := by
        push_cast; have := mul_le_mul_of_nonneg_right hkt3R (Nat.cast_nonneg (α := ℝ) rp.K_rows); linarith only [this]
      have h2 : 28 * (L : ℝ) * ((2 * Ix_n : ℕ) : ℝ) * 10^14 ≤ 28 * (L : ℝ) * ((κ * (2 * Ix_n) : ℕ) : ℝ) * 10^14 := by
        rw [hAκ]
        have := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (2 * Ix_n)) hκR
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)
      exact h1.trans (h_g_big3.trans h2))
  have hκ0 : (0 : ℝ) < κ := one_pos.trans_le hκR
  have hθκ : (κ : ℝ) * (θ' / κ) = θ' := by field_simp
  have hθe : ((2 * (rp.K_rows * (kt * g_row)) : ℕ) : ℝ) * (θ' / κ) = 28 * (L : ℝ) * (2 * Ix_n : ℕ) := by
    rw [hAκ] at hθe'
    have h1 : ((2 * (rp.K_rows * (kt * g_row)) : ℕ) : ℝ) = ((2 * (kt * rp.K_rows * g_row) : ℕ) : ℝ) := by push_cast; ring
    rw [h1, ← mul_div_assoc, hθe', div_eq_iff hκ0.ne']; ring
  have hg_row_le : ((kt * g_row : ℕ) : ℝ) ≤ 28 * (L : ℝ) * (κ * ((2 * Ix_n : ℕ) : ℝ)) * 10^14 / (rp.K_rows : ℝ) := by
    have hKR_pos : (0 : ℝ) < rp.K_rows := by exact_mod_cast rp.h_Krows_ge
    have hkt0 : (0 : ℝ) < kt := one_pos.trans_le hktR
    rw [hAκ] at hg_row_le'
    rw [le_div_iff₀ hKR_pos]
    have h1 := (le_div_iff₀ (by push_cast; exact mul_pos hkt0 hKR_pos)).1 hg_row_le'
    push_cast at h1 ⊢; linarith only [h1]
  have hg_row_bd : ((kt * g_row : ℕ) : ℝ) ≤ 10^(-4 : ℤ) * ε₃ * rp.H / rp.K_tot := by
    have hKR_pos : (0 : ℝ) < rp.K_rows := by exact_mod_cast rp.h_Krows_ge
    have hKt_pos : (0 : ℝ) < rp.K_tot := by exact_mod_cast (show 0 < rp.K_tot by have := rp.hK_split; have := rp.h_Krows_ge; omega)
    have hAn_hi0 : ((2 * Ix_n : ℕ) : ℝ) ≤ 2 / 10^28 * s * rp.H :=
      (by linarith only [hAn_hi, mul_nonneg hρ₂.le hM_nn] :
        ((2 * Ix_n : ℕ) : ℝ) ≤ 2 / 10^28 * s * (20 * (u : ℝ) * rp.b')).trans
        (mul_le_mul_of_nonneg_left hM_le_H (mul_nonneg (by norm_num) hs0.le))
    have hAn_hi' : (κ : ℝ) * ((2 * Ix_n : ℕ) : ℝ) ≤ 2 / 10^28 * ε₃ * rp.H := by
      have h1 := mul_le_mul_of_nonneg_left hAn_hi0 hκ0.le
      have h2 := mul_le_mul_of_nonneg_right hκs hHR_pos.le
      linarith only [h1, h2]
    have hL_hi : (L : ℝ) ≤ 1.2 * 10^8 := by rw [hL]; norm_num
    have hnum : 28 * (L : ℝ) * (κ * ((2 * Ix_n : ℕ) : ℝ)) * 10^14 ≤ 8 * 10^(-5 : ℤ) * ε₃ * rp.H := by
      have h1 : 28 * (L : ℝ) * (κ * ((2 * Ix_n : ℕ) : ℝ)) * 10^14 ≤
          28 * (1.2 * 10^8) * (2 / 10^28 * ε₃ * rp.H) * 10^14 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hL_hi (by norm_num))
            hAn_hi'
            (mul_nonneg hκ0.le (Nat.cast_nonneg _)) (by norm_num)) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (by norm_num : (28 * (1.2 * 10^8) * (2 / 10^28) * 10^14 : ℝ) ≤ 8 * 10^(-5 : ℤ)) (mul_nonneg hε0.le hHR_pos.le)
      calc 28 * (L : ℝ) * (κ * ((2 * Ix_n : ℕ) : ℝ)) * 10^14
          ≤ 28 * (1.2 * 10^8) * (2 / 10^28 * ε₃ * rp.H) * 10^14 := h1
        _ = (28 * (1.2 * 10^8) * (2 / 10^28) * 10^14) * (ε₃ * rp.H) := by ring
        _ ≤ 8 * 10^(-5 : ℤ) * (ε₃ * rp.H) := h2
        _ = 8 * 10^(-5 : ℤ) * ε₃ * rp.H := by ring
    have h1 := hg_row_le.trans (div_le_div_of_nonneg_right hnum hKR_pos.le)
    refine h1.trans ?_
    rw [div_le_div_iff₀ hKR_pos hKt_pos]
    have h5 : (8 * 10^(-5 : ℤ) : ℝ) * rp.K_tot ≤ 10^(-4 : ℤ) * rp.K_rows := by
      have ha := mul_le_mul_of_nonneg_left hKrows_lo (by norm_num : (0 : ℝ) ≤ 10^(-4 : ℤ))
      have hb := mul_le_mul_of_nonneg_right (by norm_num : (8 * 10^(-5 : ℤ) : ℝ) ≤ 10^(-4 : ℤ) * 0.98) hKt_pos.le
      exact hb.trans (by rw [mul_assoc]; exact ha)
    have h3 : (8 * 10^(-5 : ℤ) * ε₃ * rp.H) * rp.K_tot = (ε₃ * rp.H) * (8 * 10^(-5 : ℤ) * rp.K_tot) := by ring
    have h4 : (10^(-4 : ℤ) * ε₃ * rp.H) * rp.K_rows = (ε₃ * rp.H) * (10^(-4 : ℤ) * rp.K_rows) := by ring
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hε0.le hHR_pos.le)
    linarith only [h3, h4, h7]
  have hg_row_V3 : kt * g_row ≤ rp.V 3 := by
    have h1 : ((kt * g_row : ℕ) : ℝ) ≤ (ε₃ / 40) * rp.H / rp.K_tot :=
      hg_row_bd.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by have := mul_le_mul_of_nonneg_right (by norm_num : (10^(-4 : ℤ) : ℝ) ≤ 1 / 40) hε0.le; linarith only [this])
          hHR_pos.le) (Nat.cast_nonneg _))
    exact_mod_cast h1.trans rp.h_V3_ge
  have hg_row_v : g_row ≤ rp.v := by
    have hKR_pos : (0 : ℝ) < rp.K_rows := by exact_mod_cast rp.h_Krows_ge
    have h4T_pos : (0 : ℝ) < 4 * T_u := mul_pos (by norm_num) hTu_pos
    have hv_lo : (rp.H : ℝ) / (8 * T_u * rp.K_rows) ≤ rp.v := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hTu_pos) hKR_pos)]
      have h1 : (rp.H : ℝ) / (4 * T_u) ≤ 2 * rp.v * rp.K_rows := by exact_mod_cast rp.h_row_lg_ge
      have h2 := (div_le_iff₀ h4T_pos).1 h1
      linarith only [h2]
    have hg_hi : (g_row : ℝ) ≤ 10^(-4 : ℤ) * ε₃ * rp.H / rp.K_rows :=
      ((by exact_mod_cast Nat.le_mul_of_pos_left _ hkt : (g_row : ℝ) ≤ ((kt * g_row : ℕ) : ℝ)).trans hg_row_bd).trans (div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hHR_pos.le) hKR_pos
        (by have := rp.hK_split; exact_mod_cast (by omega : rp.K_rows ≤ rp.K_tot)))
    have hε_sm : 10^(-4 : ℤ) * ε₃ ≤ 1 / (8 * T_u) := by
      have h1 := hε_sm
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10^(-4 : ℤ))
      have h3 := mul_le_mul_of_nonneg_right (by norm_num : (10^(-4 : ℤ) : ℝ) ≤ 1 / 8) (div_nonneg one_pos.le hTu_pos.le)
      exact h2.trans (h3.trans_eq (by ring))
    have hfin : (g_row : ℝ) ≤ (rp.H : ℝ) / (8 * T_u * rp.K_rows) := by
      refine hg_hi.trans ?_
      rw [show (rp.H : ℝ) / (8 * T_u * rp.K_rows) = (1 / (8 * T_u)) * rp.H / rp.K_rows by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε_sm hHR_pos.le) hKR_pos.le
    exact_mod_cast hfin.trans hv_lo
  have h_tl_ex : ∀ (c : Fin rp.K_rows) (β' : Bool), ∃ f : Fin (kt * g_row) → rp.X, Function.Injective f ∧
      ∀ k, rp.Tc (f k) ∧ rp.base (f k) = some c ∧ rp.hf (f k) = β' := by
    intro c β'
    have hS : kt * g_row ≤ (univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β' ∧ rp.Tc x).card := by
      have hsum := rp.hV_sum 3 ⟨c.1, by have := rp.hK_split; omega⟩ β'
      dsimp only at hsum
      rw [← card_filter, filter_filter] at hsum
      refine hg_row_V3.trans (le_of_eq (hsum.symm.trans (congrArg card ?_)))
      ext x; simp only [mem_filter, mem_univ, true_and, and_assoc]
    obtain ⟨f, hf_inj, hf_mem⟩ := exists_inj_finset (α := Fin (kt * g_row)) _ (by rw [Fintype.card_fin]; exact hS)
    refine ⟨f, hf_inj, fun k => ?_⟩
    obtain ⟨hba, hhf, hT⟩ := (mem_filter.1 (hf_mem k)).2
    exact ⟨hT, (hbase_of_ba _ c).2 hba, hhf⟩
  choose tl_f htl_inj htl_spec using h_tl_ex
  let tl : rp.X → Prop := fun x => ∃ c β' k, x = tl_f c β' k
  let tq : rp.X → Prop := fun x => ∃ (c : Fin rp.K_rows) (β' : Bool) (k : Fin g_row),
    x = ru (.inl (c, ⟨k.1, Nat.lt_of_lt_of_le k.2 hg_row_v⟩, β'))
  obtain ⟨hx₁_len, hx₁_nk, hx₁_up, hx₁_nC, hx₁_nF, hx₁_b⟩ := rp.hx₁
  -- `m'` and `rp_blk`
  let m' : ℕ := ⌊β / 4 * rp.H⌋₊
  have hm'_hi : (m' : ℝ) ≤ β / 4 * rp.H := Nat.floor_le (mul_nonneg (div_nonneg hβ.le (by norm_num)) hHR_pos.le)
  have hm'_lo : β / 5 * rp.H ≤ m' := by
    have h1 := (Nat.lt_floor_add_one (β / 4 * rp.H)).le
    have h2 : (20 : ℝ) ≤ β * rp.H := by
      have h1' : (1 : ℝ) ≤ (u : ℝ) * T_u * v₀ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) (by exact_mod_cast (show 1 ≤ T_u by omega))) (by exact_mod_cast (show 1 ≤ v₀ by omega))
      have h2' : (rp.H : ℝ) * (β * ρ₂) ≤ rp.H * β := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hβ.le hρ₂_le1) hHR_pos.le
      linarith only [h1', hQ5_H_mul, h2']
    linarith only [h1, h2]
  have hm'_fit : m' ≤ Fintype.card (Ru rp.K_rows rp.v) := by
    rw [hRu_card]
    have h1 : (m' : ℝ) ≤ (rp.H : ℝ) / (4 * T_u) := by
      have hs1' : s ≤ 1 / T_u := hsT
      have h2 : β / 4 ≤ 1 / (4 * T_u) := by
        have hβT : β ≤ 1 / T_u := (by linarith only [hsβ, hs0] : β ≤ s).trans hs1'
        have := mul_le_mul_of_nonneg_right hβT (by norm_num : (0 : ℝ) ≤ 1 / 4)
        calc β / 4 = β * (1 / 4) := by ring
          _ ≤ (1 / T_u) * (1 / 4) := this
          _ = 1 / (4 * T_u) := by ring
      exact hm'_hi.trans (by
        calc β / 4 * (rp.H : ℝ) ≤ (1 / (4 * T_u)) * rp.H := mul_le_mul_of_nonneg_right h2 hHR_pos.le
          _ = rp.H / (4 * T_u) := by ring)
    exact_mod_cast h1.trans rp.h_row_lg_ge
  obtain ⟨rpU, hrpU_inj⟩ := exists_inj_le (α := Fin m') (β := Ru rp.K_rows rp.v) (by rw [Fintype.card_fin]; exact hm'_fit)
  let rp_blk : ℕ → rp.X × ℕ := fun k =>
    if hk : k < m' then (ru (.inl (rpU ⟨k, hk⟩)), ruBlk (576 * lamN + 2 * aN + 4)) else (rp.x₀, 0)
  -- Short packet allocation `srow`, `shR`, `shG`, `hspos`, `hp`
  let Sp := (x : {x : rp.X // ¬ lg x}) × Fin (shLen (U.C x.1).length)
  let srow : Sp → Option (Fin rp.K_rows × Bool) := fun p => (rp.base p.1.1).map fun c => (c, rp.hf p.1.1)
  have hsh_row_fit : ∀ (c : Fin rp.K_rows) (β' : Bool),
      (univ.filter fun p : Sp => srow p = some (c, β')).card ≤ rp.v := fun c β' => by
    let S1 := univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β' ∧ (U.C x).length = 1
    let S2 := univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β' ∧ ¬ lg x ∧ (U.C x).length ≠ 1
    have c1 : S1.card = rp.V 1 := by
      have hsum := rp.hV_sum 1 ⟨c.1, by have := rp.hK_split; omega⟩ β'
      rw [← hsum]
      have h1 : S1 = (univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β').filter (fun x => (U.C x).length = 1) := by
        ext x; simp only [S1, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
      rw [h1, sum_boole, Nat.cast_id]
    have c2 : S2.card = rp.V 2 := by
      have hsum := rp.hV_sum 2 ⟨c.1, by have := rp.hK_split; omega⟩ β'
      rw [← hsum]
      have h1 : S2 = (univ.filter fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β').filter (fun x => ¬ lg x ∧ (U.C x).length ≠ 1) := by
        ext x; simp only [S2, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩
      rw [h1, sum_boole, Nat.cast_id]
    have hdisj : Disjoint S1 S2 := disjoint_left.2 fun x h1 h2 => (mem_filter.1 h2).2.2.2.2 (mem_filter.1 h1).2.2.2
    have hcov : (univ.filter fun p : Sp => srow p = some (c, β')).card = ∑ x ∈ S1 ∪ S2, shLen (U.C x).length := by
      have hsig : ((S1 ∪ S2).sigma fun x => (univ : Finset (Fin (shLen (U.C x).length)))).card =
          ∑ x ∈ S1 ∪ S2, shLen (U.C x).length := by
        rw [card_sigma]; simp only [card_univ, Fintype.card_fin]
      rw [← hsig]
      refine card_nbij (fun p : Sp => (⟨p.1.1, p.2⟩ : (x : rp.X) × Fin (shLen (U.C x).length)))
        (fun p hp => ?_) (fun p _ p' _ h => ?_) fun ⟨x, k⟩ h => ?_
      · obtain ⟨c', hbc, hc'⟩ := Option.map_eq_some_iff.1 (mem_filter.1 hp).2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc'
        have hba := (hbase_of_ba p.1.1 c').1 hbc
        refine mem_sigma.2 ⟨?_, mem_univ _⟩
        by_cases hlen : (U.C p.1.1).length = 1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hba, rfl, hlen⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hba, rfl, p.1.2, hlen⟩)
      · cases p with | mk x₁ k₁ => cases p' with | mk x₂ k₂ =>
        simp only [Sigma.mk.injEq] at h
        have hx : x₁ = x₂ := Subtype.ext h.1
        cases hx; exact congrArg (Sigma.mk x₁) (by simpa using h.2)
      · obtain ⟨hx, -⟩ := mem_sigma.1 (mem_coe.1 h)
        have hba : rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ := by
          rcases mem_union.1 hx with h1 | h2
          · exact (mem_filter.1 h1).2.1
          · exact (mem_filter.1 h2).2.1
        have hhf : rp.hf x = β' := by
          rcases mem_union.1 hx with h1 | h2
          · exact (mem_filter.1 h1).2.2.1
          · exact (mem_filter.1 h2).2.2.1
        have hnl : ¬ lg x := by
          rcases mem_union.1 hx with h1 | h2
          · have h1' := (mem_filter.1 h1).2.2.2
            intro hlg; dsimp only [lg] at hlg; rw [h1'] at hlg
            have hge : 2 ≤ T_u * (2 * W + 1) :=
              calc 2 ≤ 2 * W + 1 := by omega
                _ = 1 * (2 * W + 1) := by ring
                _ ≤ T_u * (2 * W + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          · exact (mem_filter.1 h2).2.2.2.1
        exact ⟨⟨⟨x, hnl⟩, k⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simp [srow, (hbase_of_ba x c).2 hba, hhf]⟩), rfl⟩
    rw [hcov, sum_union hdisj,
      sum_congr rfl fun x hx => (show shLen (U.C x).length = 1 by unfold shLen; rw [if_pos (mem_filter.1 hx).2.2.2]),
      sum_congr rfl fun x hx => (show shLen (U.C x).length = 2 by unfold shLen; rw [if_neg (mem_filter.1 hx).2.2.2.2]),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, c1, c2]
    have := rp.h_row_sh_fit; rw [← rp.hV0_eq] at this; omega
  choose shR hshR_inj using fun c β' => exists_inj_le (α := {p : Sp // srow p = some (c, β')}) (β := Fin rp.v) (by
    rw [Fintype.card_subtype, Fintype.card_fin]; exact hsh_row_fit c β')
  let isCu : rp.X → Prop := fun x => ∃ r c, x = rp.cu r c
  let isSu : rp.X → Prop := fun x => ∃ i : Fin U₁, x = rp.su i
  let Sgl : Finset Sp := univ.filter fun p => srow p = none ∧ ¬ isSu p.1.1 ∧ ¬ isCu p.1.1
  let A_gl : Finset A_ty := univ.filter fun y => y ≠ y₀
  have hSgl_fit : Sgl.card ≤ Fintype.card (A_gl × Bool) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
    have hAgl : A_gl.card = (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card - 1 := by
      rw [show A_gl = univ.erase y₀ by ext y; simp [A_gl], card_erase_of_mem (mem_univ y₀), card_univ, hAty_card]
    let T := univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none ∧ (∀ r c, x ≠ rp.cu r c) ∧ ∀ i, x ≠ rp.su i
    have hle : Sgl.card ≤ 2 * T.card := by
      rw [mul_comm, ← Fintype.card_bool, ← card_univ (α := Bool), ← card_product]
      refine card_le_card_of_injOn (fun p : Sp => (p.1.1, decide (p.2.1 = 1))) (fun p hp => ?_) (fun p _ p' _ h => ?_)
      · obtain ⟨hsr, hnsu, hncu⟩ := (mem_filter.1 hp).2
        have hb : rp.base p.1.1 = none := by rcases h : rp.base p.1.1 with _ | c <;> simp [srow, h] at hsr ⊢
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, p.1.2, hb, fun r c e => hncu ⟨r, c, e⟩, fun i e => hnsu ⟨i, e⟩⟩, mem_univ _⟩
      · obtain ⟨hx, hb⟩ := Prod.mk.inj h
        have h1 : p.1 = p'.1 := Subtype.ext hx
        have hlt1 : p.2.1 < 2 := p.2.2.trans_le (by unfold shLen; split_ifs <;> omega)
        have hlt2 : p'.2.1 < 2 := p'.2.2.trans_le (by unfold shLen; split_ifs <;> omega)
        have hk : p.2.1 = p'.2.1 := by
          by_cases a : p.2.1 = 1 <;> by_cases b : p'.2.1 = 1 <;> simp [a, b] at hb ⊢; omega
        exact Sigma.ext h1 (by cases p with | mk x₁ k₁ => cases p' with | mk x₂ k₂ =>
          dsimp only at h1 hk; subst h1; simpa using Fin.ext hk)
    rw [hAgl]; exact hle.trans (by convert rp.h_gl_sh_fit)
  obtain ⟨shG, hshG_inj, hshG_mem⟩ := exists_inj_finset (α := {p : Sp // p ∈ Sgl}) (A_gl ×ˢ (univ : Finset Bool)) (by
    rw [card_product, card_univ, Fintype.card_bool, ← Fintype.card_coe (s := A_gl), ← Fintype.card_bool, ← Fintype.card_prod]
    rwa [Fintype.card_coe])
  have hge_2Tu : 2 ≤ T_u * (2 * W + 1) :=
    calc 2 ≤ 2 * W + 1 := by omega
      _ = 1 * (2 * W + 1) := by ring
      _ ≤ T_u * (2 * W + 1) := Nat.mul_le_mul_right _ (by omega)
  let hspos : Sp → rp.X × ℕ := fun p =>
    match hr : srow p with
    | some (c, β') => (ru (.inl (c, shR c β' ⟨p, hr⟩, !β')), ruBlk (576 * lamN + 2 * aN + 5))
    | none =>
      if hsk : isSu p.1.1 then
        (rp.x₀, glBlk U₁ (2 * aN + hsk.choose.1))
      else if hcu : isCu p.1.1 then
        (pu hcu.choose, 0)
      else
        let z := shG ⟨p, mem_filter.2 ⟨mem_univ _, hr, hsk, hcu⟩⟩
        (ru (.inr z.1), glBlk U₁ (2 * aN + U₁ + b2n z.2))
  have hspos_some : ∀ p c β' (hr : srow p = some (c, β')),
      hspos p = (ru (.inl (c, shR c β' ⟨p, hr⟩, !β')), ruBlk (576 * lamN + 2 * aN + 5)) := fun p c β' hr => by
    dsimp only [hspos]
    split
    · rename_i c' β'' hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr'.symm.trans hr))
      rfl
    · rename_i hr'; rw [hr] at hr'; cases hr'
  have hspos_su : ∀ p (hr : srow p = none) (hsk : isSu p.1.1),
      hspos p = (rp.x₀, glBlk U₁ (2 * aN + hsk.choose.1)) := fun p hr hsk => by
    dsimp only [hspos]; split
    · rename_i c' β'' hr'; rw [hr] at hr'; cases hr'
    · rw [dif_pos hsk]
  have hspos_cu : ∀ p (hr : srow p = none) (hns : ¬ isSu p.1.1) (hcu : isCu p.1.1),
      hspos p = (pu hcu.choose, 0) := fun p hr hns hcu => by
    dsimp only [hspos]; split
    · rename_i c' β'' hr'; rw [hr] at hr'; cases hr'
    · rw [dif_neg hns, dif_pos hcu]
  have hspos_gl : ∀ p (hr : srow p = none) (hns : ¬ isSu p.1.1) (hnc : ¬ isCu p.1.1),
      hspos p = (ru (.inr (shG ⟨p, mem_filter.2 ⟨mem_univ _, hr, hns, hnc⟩⟩).1),
        glBlk U₁ (2 * aN + U₁ + b2n (shG ⟨p, mem_filter.2 ⟨mem_univ _, hr, hns, hnc⟩⟩).2)) := fun p hr hns hnc => by
    dsimp only [hspos]; split
    · rename_i c' β'' hr'; rw [hr] at hr'; cases hr'
    · rw [dif_neg hns, dif_neg hnc]
  let hp : (x : rp.X) → ¬ lg x → Fin (shLen (U.C x).length) → {j : rp.X // lg j} := fun x hx k =>
    ⟨(hspos ⟨⟨x, hx⟩, k⟩).1, by
      rcases hr : srow ⟨⟨x, hx⟩, k⟩ with _ | ⟨c, β'⟩
      · by_cases s1 : isSu x
        · rw [hspos_su _ hr s1]; exact rp.hx₀_lg
        · by_cases c1 : isCu x
          · rw [hspos_cu _ hr s1 c1]; exact (hpu1 _).1
          · rw [hspos_gl _ hr s1 c1]; exact (shG _).1.2.1
      · rw [hspos_some _ c β' hr]; exact (e_ru c (!β') (shR c β' ⟨⟨⟨x, hx⟩, k⟩, hr⟩)).2.1⟩
  let Short := {p : Sp // ¬ isCu p.1.1}
  have hsi : Function.Injective (fun w : Short => hspos w.1) := by
    rintro ⟨p₁, hc₁⟩ ⟨p₂, hc₂⟩ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rcases hr₁ : srow p₁ with _ | ⟨c₁, β₁⟩ <;> rcases hr₂ : srow p₂ with _ | ⟨c₂, β₂⟩
    · by_cases s1 : isSu p₁.1.1 <;> by_cases s2 : isSu p₂.1.1
      · rw [hspos_su _ hr₁ s1, hspos_su _ hr₂ s2] at h1 h2
        have hch : s1.choose = s2.choose := Fin.ext (by unfold glBlk at h2; omega)
        have hxe : p₁.1.1 = p₂.1.1 := s1.choose_spec.trans ((congrArg rp.su hch).trans s2.choose_spec.symm)
        have hl1 : (U.C p₁.1.1).length = 1 := by rw [s1.choose_spec]; exact rp.hsu_len _
        have hl2 : (U.C p₂.1.1).length = 1 := by rw [s2.choose_spec]; exact rp.hsu_len _
        cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
        have hx' : x₁ = x₂ := Subtype.ext hxe
        cases hx'
        have hk1 : k₁.1 = 0 := by have := k₁.2; simp only [hl1, shLen, ↓reduceIte] at this; omega
        have hk2 : k₂.1 = 0 := by have := k₂.2; simp only [hl2, shLen, ↓reduceIte] at this; omega
        exact Subtype.ext (congrArg (Sigma.mk x₁) (Fin.ext (hk1.trans hk2.symm)))
      · rw [hspos_su _ hr₁ s1, hspos_gl _ hr₂ s2 hc₂] at h1
        have hne : (shG ⟨p₂, mem_filter.2 ⟨mem_univ _, hr₂, s2, hc₂⟩⟩).1 ≠ y₀ :=
          (mem_filter.1 (mem_product.1 (hshG_mem _)).1).2
        exact False.elim (hne (Subtype.ext h1.symm))
      · rw [hspos_gl _ hr₁ s1 hc₁, hspos_su _ hr₂ s2] at h1
        have hne : (shG ⟨p₁, mem_filter.2 ⟨mem_univ _, hr₁, s1, hc₁⟩⟩).1 ≠ y₀ :=
          (mem_filter.1 (mem_product.1 (hshG_mem _)).1).2
        exact False.elim (hne (Subtype.ext h1))
      · rw [hspos_gl _ hr₁ s1 hc₁, hspos_gl _ hr₂ s2 hc₂] at h1 h2
        have hz1 : (shG ⟨p₁, mem_filter.2 ⟨mem_univ _, hr₁, s1, hc₁⟩⟩).1 =
            (shG ⟨p₂, mem_filter.2 ⟨mem_univ _, hr₂, s2, hc₂⟩⟩).1 := Subtype.ext h1
        have hlt1 := b2n_lt (shG ⟨p₁, mem_filter.2 ⟨mem_univ _, hr₁, s1, hc₁⟩⟩).2
        have hlt2 := b2n_lt (shG ⟨p₂, mem_filter.2 ⟨mem_univ _, hr₂, s2, hc₂⟩⟩).2
        have hz2 : (shG ⟨p₁, mem_filter.2 ⟨mem_univ _, hr₁, s1, hc₁⟩⟩).2 =
            (shG ⟨p₂, mem_filter.2 ⟨mem_univ _, hr₂, s2, hc₂⟩⟩).2 := b2n_inj (by unfold glBlk at h2; omega)
        have hpe := congrArg Subtype.val (hshG_inj (Prod.ext hz1 hz2))
        exact Subtype.ext hpe
    · exfalso
      by_cases s1 : isSu p₁.1.1
      · rw [hspos_su _ hr₁ s1, hspos_some _ c₂ β₂ hr₂] at h1; dsimp only at h1
        have := (hru_br c₂ (shR c₂ β₂ ⟨p₂, hr₂⟩) !β₂).1; rw [← h1, hx₀_base] at this; cases this
      · rw [hspos_gl _ hr₁ s1 hc₁, hspos_some _ c₂ β₂ hr₂] at h1; dsimp only at h1
        have := (hru_br c₂ (shR c₂ β₂ ⟨p₂, hr₂⟩) !β₂).1; rw [← h1, (shG _).1.2.2] at this; cases this
    · exfalso
      by_cases s2 : isSu p₂.1.1
      · rw [hspos_some _ c₁ β₁ hr₁, hspos_su _ hr₂ s2] at h1; dsimp only at h1
        have := (hru_br c₁ (shR c₁ β₁ ⟨p₁, hr₁⟩) !β₁).1; rw [h1, hx₀_base] at this; cases this
      · rw [hspos_some _ c₁ β₁ hr₁, hspos_gl _ hr₂ s2 hc₂] at h1; dsimp only at h1
        have := (hru_br c₁ (shR c₁ β₁ ⟨p₁, hr₁⟩) !β₁).1; rw [h1, (shG _).1.2.2] at this; cases this
    · rw [hspos_some _ c₁ β₁ hr₁, hspos_some _ c₂ β₂ hr₂] at h1; dsimp only [ru] at h1
      have ha := hru_br c₁ (shR c₁ β₁ ⟨p₁, hr₁⟩) !β₁
      have hb := hru_br c₂ (shR c₂ β₂ ⟨p₂, hr₂⟩) !β₂
      dsimp only [ru] at ha hb
      rw [h1] at ha
      obtain rfl := Option.some.inj (ha.1.symm.trans hb.1)
      obtain rfl := Bool.not_inj (ha.2.symm.trans hb.2)
      have hri := (e_ru c₁ (!β₁)).injective (Subtype.ext h1)
      exact Subtype.ext (congrArg (fun z : {p : Sp // srow p = some (c₁, β₁)} => z.1) (hshR_inj c₁ β₁ hri))
  -- The units of `Ct` and the attachment `φ`, which spreads the units with reserved packets
  have hCt_ty : ∀ p : Sp, p.1.1 ∈ Ct → srow p = none ∧ ¬ isSu p.1.1 ∧ ¬ isCu p.1.1 := fun p hp' => by
    have h1 := hCtN hp'
    refine ⟨?_, fun ⟨i, hi⟩ => rp.hN_not_cut _ h1 (hi ▸ rp.hsu_cut i), fun ⟨r, c, h⟩ => rp.hN_F _ h1 ((rp.hF_def _).2 ⟨r, c, h⟩)⟩
    show (rp.base p.1.1).map _ = none
    rw [rp.hbase_def, rp.hbase_all_excl _ (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_right _ h1))]; rfl
  let Sc : Finset Sp := univ.filter fun p => p.1.1 ∈ Ct
  have hSc : Sc.card ≤ Ct.card := by
    refine card_le_card_of_injOn (fun p : Sp => p.1.1) (fun p hp' => (mem_filter.1 hp').2) fun p hp₁ p' hp₂ h => ?_
    have e1 := hCt1 _ (mem_filter.1 (mem_coe.1 hp₁)).2; have e2 := hCt1 _ (mem_filter.1 (mem_coe.1 hp₂)).2
    cases p with | mk x k => cases p' with | mk x' k' =>
    obtain rfl : x = x' := Subtype.ext h
    have e3 : shLen (U.C x.1).length = 1 := by rw [show (U.C x.1).length = 1 from e1]; decide
    have hk : k.1 = 0 := Nat.lt_one_iff.1 (k.2.trans_eq e3)
    have hk' : k'.1 = 0 := Nat.lt_one_iff.1 (k'.2.trans_eq e3)
    exact congrArg (Sigma.mk x) (Fin.ext (hk.trans hk'.symm))
  let shA : Sp → A_ty := fun p => if h : p ∈ Sgl then (shG ⟨p, h⟩).1 else y₀
  have hshA : ∀ p (h1 : srow p = none) (h2 : ¬ isSu p.1.1) (h3 : ¬ isCu p.1.1), (hspos p).1 = ru (.inr (shA p)) := fun p h1 h2 h3 => by
    have h4 : p ∈ Sgl := mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩
    rw [hspos_gl p h1 h2 h3]; dsimp only [shA]; rw [dif_pos h4]
  let Sr : Finset A_ty := univ.image puA ∪ Sc.image shA
  have hSr : Sr.card ≤ sq * rp.K_rows := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add (card_image_le.trans_eq ?_) (card_image_le.trans hSc)) hCtK)
    rw [card_univ, Fintype.card_fin]
  obtain ⟨φ, hφ, hφS⟩ := exists_inj_spread (α := A_ty) (τ := Fin rp.v × Bool) (K := rp.K_rows)
    (by rw [hAty_card, show Fintype.card (Fin rp.K_rows × Fin rp.v × Bool) = 2 * rp.v * rp.K_rows from hRu_card]; exact rp.h_Aty_fit) (q := sq)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Sr hSr
  -- Cluster map `cl` and `quota_units`
  let cl : {j : rp.X // lg j} → Fin rp.K_rows := fun j =>
    match hb : rp.base j.1 with
    | some c => c
    | none => (φ ⟨j.1, j.2, hb⟩).1
  have hcl_ge : ∀ c : Fin rp.K_rows, 7 ≤ (univ.filter fun j => cl j = c).card := fun c => by
    let f : Fin rp.v → {j : rp.X // lg j} := fun i => ⟨(e_ru c false i).1, (e_ru c false i).2.1⟩
    have hf_inj : Function.Injective f := fun i i' h =>
      (e_ru c false).injective (Subtype.ext (show (e_ru c false i).1 = (e_ru c false i').1 from congrArg (fun z : {j : rp.X // lg j} => z.1) h))
    have hsub : univ.image f ⊆ univ.filter fun j => cl j = c := fun j hj => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hj
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [cl, f]
      split
      · rename_i c' hc'; exact Option.some.inj (hc'.symm.trans (e_ru c false i).2.2.1)
      · rename_i hc'; rw [(e_ru c false i).2.2.1] at hc'; cases hc'
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin] at hc
    have := rp.h_v_ge; omega
  let Tlo : ℕ := T_u - U₁ - 600
  let Thi : ℕ := 3 * T_u
  have hshort_U : ∀ x, ¬ lg x → (U.C x).length = 1 ∨
      ∃ d, 12 ≤ d ∧ 64 * d ≤ (W : ℤ).toNat ∧ d % 8 = 4 ∧ (U.C x).length = 2 * (2 * d + 1) := fun x hx => by
    rcases rp.h_len_cls x with h | ⟨d, hd1, hd2, hd3, hd4⟩ | ⟨h, _⟩
    · exact .inl h
    · exact .inr ⟨d, hd1, by rw [Int.toNat_natCast]; exact hd2, hd3, hd4⟩
    · exact absurd h hx
  have heW : 2 * e < 2 * (W : ℤ) + 1 := by
    have : (10^11 : ℤ) ≤ W := by exact_mod_cast hW_11
    omega
  have hhp_card : ∀ j : {j : rp.X // lg j},
      (univ.filter fun p : Sp => hp p.1.1 p.1.2 p.2 = j).card ≤ U₁ + 530 := fun j => by
    let F_j := univ.filter fun p : Sp => hp p.1.1 p.1.2 p.2 = j
    by_cases hjb : ∃ c, rp.base j.1 = some c
    · obtain ⟨c, hc⟩ := hjb
      have hsub : F_j.card ≤ 1 := card_le_one.2 fun p₁ hp₁ p₂ hp₂ => by
        have e1 : (hspos p₁).1 = j.1 := congrArg Subtype.val (mem_filter.1 hp₁).2
        have e2 : (hspos p₂).1 = j.1 := congrArg Subtype.val (mem_filter.1 hp₂).2
        have hsr : ∀ p, (hspos p).1 = j.1 → srow p = some (c, !rp.hf j.1) := fun p ep => by
          rcases hr : srow p with _ | ⟨c', β'⟩
          · exfalso
            by_cases s1 : isSu p.1.1
            · rw [hspos_su _ hr s1] at ep; dsimp only at ep; rw [← ep, hx₀_base] at hc; cases hc
            · by_cases c1 : isCu p.1.1
              · rw [hspos_cu _ hr s1 c1] at ep; dsimp only at ep; rw [← ep, (hpu1 _).2.1] at hc; cases hc
              · rw [hspos_gl _ hr s1 c1] at ep; dsimp only at ep; rw [← ep, (shG _).1.2.2] at hc; cases hc
          · rw [hspos_some _ c' β' hr] at ep; dsimp only at ep
            have hb := hru_br c' (shR c' β' ⟨p, hr⟩) !β'
            rw [ep] at hb
            obtain rfl := Option.some.inj (hb.1.symm.trans hc)
            have hβeq : β' = !rp.hf j.1 := by rw [hb.2, Bool.not_not]
            rw [hβeq]
        have hsr1 := hsr p₁ e1; have hsr2 := hsr p₂ e2
        have hnc : ∀ p, srow p = some (c, !rp.hf j.1) → ¬ isCu p.1.1 := fun p h ⟨r, c', he⟩ => by
          have hb : rp.base (rp.cu r c') = none := by
            rw [rp.hbase_def, rp.hbase_all_excl _ (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_left _ ((rp.hF_def _).2 ⟨r, c', rfl⟩)))]
          simp [srow, he, hb] at h
        have hblk : hspos p₁ = hspos p₂ := Prod.ext (e1.trans e2.symm) (by
          rw [hspos_some _ c (!rp.hf j.1) hsr1, hspos_some _ c (!rp.hf j.1) hsr2])
        exact congrArg Subtype.val (hsi (a₁ := ⟨p₁, hnc p₁ hsr1⟩) (a₂ := ⟨p₂, hnc p₂ hsr2⟩) hblk)
      exact hsub.trans (by omega)
    · have hbn : rp.base j.1 = none := by rcases h : rp.base j.1 with _ | c; exact rfl; exact absurd ⟨c, h⟩ hjb
      let F_su := F_j.filter fun p => srow p = none ∧ isSu p.1.1
      let F_cu := F_j.filter fun p => srow p = none ∧ ¬ isSu p.1.1 ∧ isCu p.1.1
      let F_gl := F_j.filter fun p => srow p = none ∧ ¬ isSu p.1.1 ∧ ¬ isCu p.1.1
      have hcov : F_j ⊆ F_su ∪ (F_cu ∪ F_gl) := fun p hp' => by
        have ep : (hspos p).1 = j.1 := congrArg Subtype.val (mem_filter.1 hp').2
        rcases hr : srow p with _ | ⟨c', β'⟩
        · by_cases s1 : isSu p.1.1
          · exact mem_union_left _ (mem_filter.2 ⟨hp', hr, s1⟩)
          · by_cases c1 : isCu p.1.1
            · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hp', hr, s1, c1⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hp', hr, s1, c1⟩))
        · exfalso; rw [hspos_some _ c' β' hr] at ep; dsimp only at ep
          have := (hru_br c' (shR c' β' ⟨p, hr⟩) !β').1; rw [ep, hbn] at this; cases this
      have heq_sp : ∀ {x₁ x₂ : {x : rp.X // ¬ lg x}} {k₁ : Fin (shLen (U.C x₁.1).length)} {k₂ : Fin (shLen (U.C x₂.1).length)},
          x₁.1 = x₂.1 → k₁.1 = k₂.1 → (⟨x₁, k₁⟩ : Sp) = ⟨x₂, k₂⟩ := by
        intro x₁ x₂ k₁ k₂ hx hk
        cases x₁ with | mk x₁ hx₁ => cases x₂ with | mk x₂ hx₂ =>
        dsimp only at hx; subst hx
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
      have hc_su : F_su.card ≤ U₁ := by
        have hsub : F_su ⊆ univ.image fun i : Fin U₁ => (⟨⟨rp.su i, by
            intro hlg; dsimp only [lg] at hlg; rw [rp.hsu_len] at hlg; have := hge_2Tu; omega⟩,
            ⟨0, by show 0 < shLen (U.C (rp.su i)).length; rw [rp.hsu_len i]; decide⟩⟩ : Sp) := fun p hp' => by
          obtain ⟨-, -, i, hi⟩ := mem_filter.1 hp'
          refine mem_image.2 ⟨i, mem_univ _, ?_⟩
          have hlen : (U.C p.1.1).length = 1 := by rw [hi]; exact rp.hsu_len i
          have hsh1 : shLen (U.C p.1.1).length = 1 := by rw [hlen]; decide
          have hk0 : p.2.1 = 0 := by have := p.2.2; omega
          exact heq_sp hi.symm hk0.symm
        exact (card_le_card hsub).trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
      have hc_cu : F_cu.card ≤ 528 := by
        by_cases hpu : ∃ r : Fin rp.K_bun, pu r = j.1
        · obtain ⟨r₀, hr₀⟩ := hpu
          have hsub : F_cu ⊆ univ.image fun c : C =>
              (⟨⟨rp.cu r₀ c, by intro hlg; dsimp only [lg] at hlg; rw [rp.hcu_len] at hlg; have := hge_2Tu; omega⟩,
                ⟨0, by show 0 < shLen (U.C (rp.cu r₀ c)).length; rw [rp.hcu_len r₀ c]; decide⟩⟩ : Sp) := fun p hp' => by
            obtain ⟨hpj, hr, s1, c1⟩ := mem_filter.1 hp'
            have ep : (hspos p).1 = j.1 := congrArg Subtype.val (mem_filter.1 hpj).2
            rw [hspos_cu _ hr s1 c1] at ep; dsimp only at ep
            have hre : c1.choose = r₀ := hpu2 _ _ (ep.trans hr₀.symm)
            obtain ⟨c', hc'⟩ := c1.choose_spec
            have hx : rp.cu r₀ c' = p.1.1 := by rw [← hre, ← hc']
            refine mem_image.2 ⟨c', mem_univ _, ?_⟩
            have hlen : (U.C p.1.1).length = 1 := by rw [← hx]; exact rp.hcu_len r₀ c'
            have hsh1 : shLen (U.C p.1.1).length = 1 := by rw [hlen]; decide
            have hk0 : p.2.1 = 0 := by have := p.2.2; omega
            exact heq_sp hx hk0.symm
          exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ]; exact hC))
        · have he : F_cu = ∅ := eq_empty_of_forall_not_mem fun p hp' => by
            obtain ⟨hpj, hr, s1, c1⟩ := mem_filter.1 hp'
            have ep : (hspos p).1 = j.1 := congrArg Subtype.val (mem_filter.1 hpj).2
            rw [hspos_cu _ hr s1 c1] at ep; dsimp only at ep
            exact hpu ⟨c1.choose, ep⟩
          rw [he, card_empty]; omega
      have hc_gl : F_gl.card ≤ 2 := by
        let yj : A_ty := ⟨j.1, j.2, hbn⟩
        have hsub : F_gl ⊆ (univ : Finset Bool).biUnion fun b' =>
            (univ.filter fun p : Sp => ∃ h : p ∈ Sgl, shG ⟨p, h⟩ = (yj, b')) := fun p hp' => by
          obtain ⟨hpj, hr, s1, c1⟩ := mem_filter.1 hp'
          have ep : (hspos p).1 = j.1 := congrArg Subtype.val (mem_filter.1 hpj).2
          rw [hspos_gl _ hr s1 c1] at ep; dsimp only at ep
          exact mem_biUnion.2 ⟨(shG ⟨p, mem_filter.2 ⟨mem_univ _, hr, s1, c1⟩⟩).2, mem_univ _,
            mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hr, s1, c1⟩, Prod.ext (Subtype.ext ep) rfl⟩⟩
        calc F_gl.card ≤ ∑ b' : Bool, (univ.filter fun p : Sp => ∃ h : p ∈ Sgl, shG ⟨p, h⟩ = (yj, b')).card :=
              (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _b' : Bool, 1 := sum_le_sum fun b' _ => card_le_one.2 fun p₁ h₁ p₂ h₂ => by
              obtain ⟨g₁, e₁⟩ := (mem_filter.1 h₁).2; obtain ⟨g₂, e₂⟩ := (mem_filter.1 h₂).2
              exact congrArg Subtype.val (hshG_inj (e₁.trans e₂.symm))
          _ = 2 := by simp
      calc F_j.card ≤ (F_su ∪ (F_cu ∪ F_gl)).card := card_le_card hcov
        _ ≤ F_su.card + (F_cu.card + F_gl.card) := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
        _ ≤ U₁ + (528 + 2) := Nat.add_le_add hc_su (Nat.add_le_add hc_cu hc_gl)
        _ = U₁ + 530 := by omega
  have hlo_quota : ∀ j : {j : rp.X // lg j},
      ((Tlo : ℤ) + 8) * (2 * (W : ℤ) + 1) ≤ ((U.C j.1).length : ℤ) -
        ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length) := by
    intro j
    have hD_nn : (0 : ℤ) ≤ 2 * (W : ℤ) + 1 := by omega
    have hsum_le : ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length) ≤
        ((U₁ + 530 : ℕ) : ℤ) * (2 * (W : ℤ) + 1) := by
      refine (sum_le_card_nsmul _ _ (2 * (W : ℤ) + 1) fun p _ => ?_).trans ?_
      · have hsd : 0 ≤ shD (U.C p.1.1).length := by
          rcases sh_eq (hshort_U p.1.1 p.1.2) with ⟨_, hd, _, _⟩ | ⟨hd, _, _, _, _⟩ <;> omega
        omega
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhp_card j) hD_nn
    have hlen_j : (T_u : ℤ) * (2 * (W : ℤ) + 1) ≤ ((U.C j.1).length : ℤ) := by exact_mod_cast j.2
    have hTlo : (Tlo : ℤ) + 8 + ((U₁ + 530 : ℕ) : ℤ) ≤ T_u := by dsimp only [Tlo]; omega
    have hmul1 : ((Tlo : ℤ) + 8 + ((U₁ + 530 : ℕ) : ℤ)) * (2 * (W : ℤ) + 1) ≤ (T_u : ℤ) * (2 * (W : ℤ) + 1) :=
      Int.mul_le_mul_of_nonneg_right hTlo hD_nn
    linarith only [hmul1, hlen_j, hsum_le]
  haveI : Nonempty (Fin rp.K_rows) := ⟨⟨0, rp.h_Krows_ge⟩⟩
  obtain ⟨ln, hpos, hln_sh, hln_lg, hln_sum, hln_ev, hln_bd, hln_cl⟩ :=
    quota_units U rp.S_st hsh lg hshort_U cl (fun c => by convert hcl_ge c) hp (Tlo := Tlo) (Thi := Thi)
      (fun j => by convert hlo_quota j)
      (fun j => by
        rcases rp.h_len_cls j.1 with h | ⟨d, _, hd, _, h⟩ | ⟨_, h⟩
        · exfalso; have hj : T_u * (2 * W + 1) ≤ (rp.U.C j.1).length := j.2; rw [h] at hj
          have hge : 2 ≤ T_u * (2 * W + 1) :=
            calc 2 ≤ 2 * W + 1 := by omega
              _ = 1 * (2 * W + 1) := by ring
              _ ≤ T_u * (2 * W + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        · exfalso; have hj : T_u * (2 * W + 1) ≤ (rp.U.C j.1).length := j.2; rw [h] at hj
          have h1 : 2 * (2 * d + 1) < 2 * W + 1 := by omega
          have h2 : 2 * W + 1 ≤ T_u * (2 * W + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        · have hR : ((rp.U.C j.1).length : ℤ) ≤ 3 * ((T_u : ℤ) * (2 * W + 1)) := by exact_mod_cast h
          dsimp only [Thi]; push_cast; linarith only [hR])
      heW
  -- Build `F`, `dp`, `D`
  let F := U.uf ln hpos rp.x₀ rp.ct_u
  obtain ⟨dp, hdp1⟩ := dp_of_uf F
  let fz : rp.X → Prop := fun x => ¬ lg x ∧ x ∈ rp.X_cut ∧ (∀ r c, x ≠ rp.cu r c) ∧
    ¬ ∃ i, ∃ hf : fok U₁ rp.c₀ (.g i none), x = rp.su ⟨i, hf.1⟩
  have hfz_eq : ∀ x, fz x ↔ ¬ lg x ∧ x ∈ rp.X_cut ∧ (∀ r c, x ≠ rp.cu r c) ∧
      ¬ ∃ i, fok U₁ rp.c₀ (.g i none) ∧ x = (if hi : i < U₁ then rp.su ⟨i, hi⟩ else rp.x₀) := fun x => by
    simp only [fz]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨i, hf, e⟩; exact ⟨i, hf, by rw [dif_pos hf.1]; exact e⟩
    · rintro ⟨i, hf, e⟩; exact ⟨i, hf, by rw [dif_pos hf.1] at e; exact e⟩
  let toSp : {v : F.P // ¬ lg v.1} → Sp := fun v =>
    ⟨⟨v.1.1, v.2⟩, ⟨v.1.2.1, by have := v.1.2.2; change v.1.2.1 < ln v.1.1 at this; rwa [hln_sh v.1.1 v.2] at this⟩⟩
  let toSp_inj : Function.Injective toSp := fun v₁ v₂ h => by
    have hx : v₁.1.1 = v₂.1.1 := congrArg (fun p : Sp => p.1.1) h
    have hk : v₁.1.2.1 = v₂.1.2.1 := by
      cases v₁ with | mk p₁ h₁ => cases v₂ with | mk p₂ h₂ =>
      cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
      dsimp only [toSp] at h hx
      subst hx
      have := congrArg (fun p : Sp => p.2.1) h
      simpa using this
    exact Subtype.ext (Sigma.ext hx (by
      rcases v₁ with ⟨⟨x₁, k₁⟩, h₁⟩; rcases v₂ with ⟨⟨x₂, k₂⟩, h₂⟩
      dsimp only at hx hk; subst hx; exact heq_of_eq (Fin.ext hk)))
  let D : Dsg F (Fin rp.K_rows) (Nk rp.K_rows rp.v lamN aN nB A_ty × Bool) (Fin Ix_n) (Fin rp.K_bun) C :=
    { Zb := Zb
      n₁ := n₁
      lg := lg
      base := rp.base
      hf := rp.hf
      fz := fz
      su := fun i => if hi : i < U₁ then rp.su ⟨i, hi⟩ else rp.x₀
      cu := rp.cu
      pu := pu
      mn := fun (e, _) => match e with
        | .inl _ => True
        | .inr (.inl _) => True
        | _ => False
      ho := fun g => match g with
        | .inl v => hspos (toSp v)
        | .inr l => allocHoL σ τ φ ps ru l
      ce := allocCe U₁ ps ru
      rp := rp_blk
      zk := zk
      tl := tl
      tq := tq
      dp := dp }
  -- Apply `alloc_ok`
  have halloc := alloc_ok (X := rp.X) (A := A_ty) (K := rp.K_rows) (v := rp.v) (U₁ := U₁) (m' := m') (s := U₁)
    (σ := σ) (τ := τ)
    le_rfl hφ hp_inj hru_inj hru_lg ⟨y₀, rfl⟩ hru_br
    (rp := rp_blk) (fun k hk => ⟨rpU ⟨k, hk⟩, dif_pos hk⟩)
    (fun k hk k' hk' heq => by
      dsimp only [rp_blk] at heq; rw [dif_pos hk, dif_pos hk'] at heq
      have h1 := congrArg Prod.fst heq
      have := hrpU_inj (Sum.inl.inj (hru_inj h1))
      exact congrArg Fin.val this)
    (Short := Short) (fun w => srow w.1) (fun w => hspos w.1)
    (fun w c β' h => ⟨shR c β' ⟨w.1, h⟩, hspos_some w.1 c β' h⟩)
    (fun w h => by
      dsimp only at h ⊢
      by_cases s1 : isSu w.1.1.1
      · left; rw [hspos_su w.1 h s1]; exact ⟨rfl, s1.choose.1, s1.choose.2, rfl⟩
      · right; rw [hspos_gl w.1 h s1 w.2]
        exact ⟨(shG ⟨w.1, mem_filter.2 ⟨mem_univ _, h, s1, w.2⟩⟩).1, rfl,
          (shG ⟨w.1, mem_filter.2 ⟨mem_univ _, h, s1, w.2⟩⟩).2, rfl⟩)
  obtain ⟨hce1, hce2, hhoL1, hhoL2, hhoLce, hsh1, hshce, hshhoL, hrp1, hrp2, hrpsh, hrphoL, hrpce, hnet⟩ := halloc
  -- Helper: `D.sk` and `D.gk`
  have hsk_iff : ∀ x, D.sk U₁ rp.c₀ x ↔ ∃ i, ∃ hf : fok U₁ rp.c₀ (.g i none), x = rp.su ⟨i, hf.1⟩ := fun x => by
    constructor
    · rintro ⟨i, hf, e⟩; exact ⟨i, hf, by simpa [D, dif_pos hf.1] using e⟩
    · rintro ⟨i, hf, e⟩; exact ⟨i, hf, by simpa [D, dif_pos hf.1] using e⟩
  have hsu_excl : ∀ i : Fin U₁, rp.su i ∈ rp.X_excl := fun i => by
    rw [rp.hXexcl_def]; exact mem_union_left _ (rp.hsu_cut i)
  have hcu_excl : ∀ r c, rp.cu r c ∈ rp.X_excl := fun r c => by
    rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_left _ ((rp.hF_def _).2 ⟨r, c, rfl⟩))
  have hcu_base : ∀ r c, rp.base (rp.cu r c) = none := fun r c => by
    rw [rp.hbase_def, rp.hbase_all_excl _ (hcu_excl r c)]
  have hsu_base : ∀ i : Fin U₁, rp.base (rp.su i) = none := fun i => by
    rw [rp.hbase_def, rp.hbase_all_excl _ (hsu_excl i)]
  have hN_base : ∀ y ∈ rp.N_all, rp.base y = none := fun y hy => by
    rw [rp.hbase_def, rp.hbase_all_excl y (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_right _ hy))]
  have hcut_base : ∀ x ∈ rp.X_cut, rp.base x = none := fun x hx => by
    rw [rp.hbase_def, rp.hbase_all_excl x (by rw [rp.hXexcl_def]; exact mem_union_left _ hx)]
  have hgk_of_N : ∀ y ∈ rp.N_all, D.gk U₁ rp.c₀ y := fun y hy => by
    refine ⟨hN_base y hy, .inr ⟨fun hf => rp.hN_not_cut y hy hf.2.1, fun hs => ?_, fun r c he => ?_⟩⟩
    · obtain ⟨i, hf, rfl⟩ := (hsk_iff y).1 hs
      exact rp.hN_not_cut _ hy (rp.hsu_cut ⟨i, hf.1⟩)
    · exact rp.hN_F y hy ((rp.hF_def y).2 ⟨r, c, he⟩)
  have h_hd_to_short : ∀ v : {v : F.P // ¬ lg v.1}, D.hd (.inl v) → ¬ isCu (toSp v).1.1 := fun v hd ⟨r, c, he⟩ =>
    hd ⟨r, c, he⟩
  -- Prove `ok : D.Wk K U₁ rp.c₀ m' rp.ct_sp kB`
  have ok : D.Wk K U₁ rp.c₀ m' rp.ct_sp kB :=
    { z4 := ⟨hZb_ge.1, hZb_ge.2.1, by change 0 < n₁; rw [hn₁]; omega⟩
      ll := fun x hx => by
        have hl : T_u - U₁ - 600 ≤ ln x := (hln_lg ⟨x, hx⟩).1
        have h1 : 8 * Zb + 2 * n₁ + 6 < T_u - U₁ - 600 := by omega
        have h2 : 8 * Zb + 2 + K.n < T_u - U₁ - 600 := by omega
        exact ⟨by change 8 * Zb + 2 * n₁ + 6 < ln x; omega, by change 8 * Zb + 2 + K.n < ln x; omega⟩
      ls := fun x hx => by
        change ln x ≤ 2; rw [hln_sh x hx]; unfold shLen; split_ifs <;> omega
      x0 := ⟨rp.hx₀_lg, hx₀_base⟩
      lnk := fun x y c c' hup hx hy => by
        change rp.base x = some c at hx
        change rp.base y = some c' at hy
        obtain ⟨-, hup'⟩ := U.uf_inr.1 hup
        have hxE : x ∉ rp.X_excl := fun h => by have := rp.hbase_all_excl x h; rw [rp.hbase_def, this] at hx; cases hx
        have hyE : y ∉ rp.X_excl := fun h => by have := rp.hbase_all_excl y h; rw [rp.hbase_def, this] at hy; cases hy
        obtain ⟨hba, hhf⟩ := rp.hbase_all_eq x hxE y hyE hup'
        have h1 := (hbase_of_ba x c).1 hx
        have h2 := (hbase_of_ba y c').1 hy
        rw [hba] at h1
        rw [h1] at h2
        exact ⟨Fin.ext (congrArg (fun z : Fin rp.K_tot => z.1) (Option.some.inj h2)), hhf⟩
      con := fun x c hup => by
        obtain ⟨hne, -, a, hup'⟩ := U.uf_inl.1 hup
        refine ⟨fun r c' he => rp.hcu_not_inl r c' a ((show x = rp.cu r c' from he) ▸ hup'), fun hb => ?_⟩
        have hxC : x ∉ rp.X_cut := fun h => hb (hcut_base x h)
        obtain ⟨h1, h2⟩ := rp.hcon_cut x a hup' hxC
        have hnl : ¬ lg x := by intro hlg; dsimp only [lg] at hlg; rw [show (U.C x).length = 1 from h1] at hlg; have := hge_2Tu; omega
        refine ⟨?_, fun y hy hf => h2 y (U.uf_inr.1 hy).2 hf.2.1⟩
        change ln x = 1; rw [hln_sh x hnl, show (U.C x).length = 1 from h1]; decide
      fz1 := fun x hx => ⟨hx.1, hcut_base x hx.2.1, hx.2.2.1, (hsk_iff x).not.2 hx.2.2.2⟩
      su1 := fun i hi => by
        have hsu : D.su i = rp.su ⟨i, hi⟩ := dif_pos hi
        rw [hsu]
        obtain ⟨a, -, ha₀, hup'⟩ := rp.hsu_up ⟨i, hi⟩
        have hnsu : ¬ lg (rp.su ⟨i, hi⟩) := by intro hlg; dsimp only [lg] at hlg; rw [rp.hsu_len] at hlg; have := hge_2Tu; omega
        refine ⟨hnsu, hsu_base ⟨i, hi⟩, ?_, ?_, fun r c he => rp.hcu_not_cut r c (by change rp.su ⟨i, hi⟩ = rp.cu r c at he; rw [← he]; exact rp.hsu_cut ⟨i, hi⟩)⟩
        · change ln (rp.su ⟨i, hi⟩) = 1; rw [hln_sh _ hnsu, show (U.C (rp.su ⟨i, hi⟩)).length = 1 from rp.hsu_len ⟨i, hi⟩]; decide
        · exact U.uf_inl.2 ⟨rp.hsu_ne_x₀ ⟨i, hi⟩, (rp.hsu_ct ⟨i, hi⟩).symm, a, hup'⟩
      su2 := fun i hi j hj he => by
        simp only [D, dif_pos hi, dif_pos hj] at he
        exact congrArg Fin.val (rp.hsu_inj he)
      cu1 := fun r c =>
        have hncu : ¬ lg (rp.cu r c) := by intro hlg; dsimp only [lg] at hlg; rw [rp.hcu_len] at hlg; have := hge_2Tu; omega
        ⟨hncu,
          by change ln (rp.cu r c) = 1; rw [hln_sh _ hncu, show (U.C (rp.cu r c)).length = 1 from rp.hcu_len r c]; decide,
          hcu_base r c⟩
      cu2 := rp.hcu_inj
      pu1 := fun r => ⟨(hpu1 r).1, (hpu1 r).2.1, (hpu1 r).2.2⟩
      pu2 := hpu2
      be := fun r e => by
        rcases rp.hcu_be r e with h | h
        · exact .inl (U.uf_inr.2 ⟨fun he => rp.hcu_not_cut r (K.e1 e) (by change rp.cu r (K.e1 e) = rp.x₀ at he; rw [he]; exact rp.hx₀_cut), h⟩)
        · exact .inr (U.uf_inr.2 ⟨fun he => rp.hcu_not_cut r (K.e2 e) (by change rp.cu r (K.e2 e) = rp.x₀ at he; rw [he]; exact rp.hx₀_cut), h⟩)
      bu := fun r r' c c' hup => rp.hcu_bu r r' c c' (U.uf_inr.1 hup).2
      bg := fun x y hup r c => by
        obtain ⟨-, hup'⟩ := U.uf_inr.1 hup
        constructor
        · intro hx; subst hx
          by_cases hyF : y ∈ rp.F_all
          · obtain ⟨r', c', rfl⟩ := (rp.hF_def y).1 hyF; exact .inl ⟨r', c', rfl⟩
          · exact .inr (hgk_of_N y (rp.hN_nb y hyF (rp.cu r c) ((rp.hF_def _).2 ⟨r, c, rfl⟩) (.inl hup')))
        · intro hy; subst hy
          by_cases hxF : x ∈ rp.F_all
          · obtain ⟨r', c', rfl⟩ := (rp.hF_def x).1 hxF; exact .inl ⟨r', c', rfl⟩
          · exact .inr (hgk_of_N x (rp.hN_nb x hxF (rp.cu r c) ((rp.hF_def _).2 ⟨r, c, rfl⟩) (.inr hup')))
      sm := fun x y hsk hup => by
        obtain ⟨i, hf, rfl⟩ := (hsk_iff y).1 hsk
        exact hcut_base x (rp.hsm_cut x ⟨i, hf.1⟩ (U.uf_inr.1 hup).2)
      tight := fun x c w w' hx hw hw' h1 h2 => by
        change rp.base x = some c at hx
        exact rp.htight_cut x (fun hC => by have := hcut_base x hC; rw [this] at hx; cases hx)
          w hw.2.1 w' hw'.2.1
          (h1.imp (fun h => (U.uf_inr.1 h).2) (fun h => (U.uf_inr.1 h).2))
          (h2.imp (fun h => (U.uf_inr.1 h).2) (fun h => (U.uf_inr.1 h).2))
      kid := fun y hy T hT => by
        by_cases hly : lg y
        · obtain ⟨z, _, hz⟩ := rp.h_one_kid y (fun e => by dsimp only [lg] at hly; rw [show (U.C y).length = 1 from e] at hly; have := hge_2Tu; omega)
          exact (card_le_one.2 fun a ha b hb =>
            (hz a (U.uf_inr.1 (hT a ha).1).2).trans (hz b (U.uf_inr.1 (hT b hb).1).2).symm).trans hkB
        · by_cases hyN : y ∈ rp.N_all
          · by_cases hlen1 : (U.C y).length = 1
            · have hle : T.card ≤ (univ.filter fun x : rp.X => U.up x = .inr y ∧ x ∉ rp.N_all).card :=
                card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (U.uf_inr.1 (hT x hx).1).2, fun hN => (hT x hx).2 (hgk_of_N x hN)⟩
              exact hle.trans ((rp.hN_deg y hyN hlen1).trans hkBΔ)
            · obtain ⟨z, _, hz⟩ := rp.h_one_kid y hlen1
              exact (card_le_one.2 fun a ha b hb =>
                (hz a (U.uf_inr.1 (hT a ha).1).2).trans (hz b (U.uf_inr.1 (hT b hb).1).2).symm).trans hkB
          · have hyE : y ∉ rp.X_excl := by
              rw [rp.hXexcl_def]
              intro h; rcases mem_union.1 h with hC | hFN
              · rcases hy.2 with hlg | ⟨hnf, hns, hnc⟩
                · exact hly hlg
                · by_cases hsk' : D.sk U₁ rp.c₀ y
                  · exact hns hsk'
                  · exact hnf ⟨hly, hC, hnc, (hsk_iff y).not.1 hsk'⟩
              · rcases mem_union.1 hFN with hF | hN
                · obtain ⟨r, c, rfl⟩ := (rp.hF_def y).1 hF
                  exact (hy.2.resolve_left hly).2.2 r c rfl
                · exact hyN hN
            have hsub : ∀ x ∈ T, x ∈ rp.X_cut := fun x hx => by
              have hup' := (U.uf_inr.1 (hT x hx).1).2
              have hng := (hT x hx).2
              refine Classical.byContradiction fun hnotC => ?_
              by_cases hxF : x ∈ rp.F_all
              · exact hyN (rp.hN_nb y (fun h => hyE (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_left _ h)))
                  x hxF (.inl hup'))
              · by_cases hxN : x ∈ rp.N_all
                · exact hng (hgk_of_N x hxN)
                · have hxE : x ∉ rp.X_excl := by
                    rw [rp.hXexcl_def]
                    intro h; rcases mem_union.1 h with hC | hFN
                    · exact hnotC hC
                    · rcases mem_union.1 hFN with hF | hN
                      · exact hxF hF
                      · exact hxN hN
                  have hba := (rp.hbase_all_eq x hxE y hyE hup').1
                  have hbx : rp.base x = none := by
                    have h1 := hy.1; dsimp only [D] at h1
                    rw [rp.hbase_def] at h1 ⊢
                    rw [hba]; exact h1
                  exact hng ⟨hbx, .inr ⟨fun hf => hnotC hf.2.1,
                    fun hs => by obtain ⟨i, hf, rfl⟩ := (hsk_iff x).1 hs; exact hnotC (rp.hsu_cut ⟨i, hf.1⟩),
                    fun r c he => hxF ((rp.hF_def x).2 ⟨r, c, he⟩)⟩⟩
            have hcard1 : T.card ≤ 1 := card_le_one.2 fun x₁ h₁ x₂ h₂ =>
              rp.htight_cut y (fun hC => hyE (by rw [rp.hXexcl_def]; exact mem_union_left _ hC))
                x₁ (hsub x₁ h₁) x₂ (hsub x₂ h₂)
                (.inr (U.uf_inr.1 (hT x₁ h₁).1).2) (.inr (U.uf_inr.1 (hT x₂ h₂).1).2)
            exact hcard1.trans hkB
      ho1 := fun g hd => by
        rcases g with v | l
        · obtain ⟨a, b, c, d⟩ := hsh1 ⟨toSp v, h_hd_to_short v hd⟩
          exact ⟨a, b, lt_of_lt_of_eq c hZb_eq.symm, d⟩
        · obtain ⟨a, b, c, d⟩ := hhoL1 l
          exact ⟨a, b, lt_of_lt_of_eq c hZb_eq.symm, d⟩
      ho2 := fun g g' hd hd' heq => by
        rcases g with v | l <;> rcases g' with v' | l'
        · exact congrArg Sum.inl (toSp_inj (congrArg Subtype.val (hsi (a₁ := ⟨toSp v, h_hd_to_short v hd⟩) (a₂ := ⟨toSp v', h_hd_to_short v' hd'⟩) heq)))
        · exact absurd heq (hshhoL ⟨toSp v, h_hd_to_short v hd⟩ l')
        · exact absurd heq.symm (hshhoL ⟨toSp v', h_hd_to_short v' hd'⟩ l)
        · exact congrArg Sum.inr (hhoL2 l l' heq)
      ce1 := fun l => by
        obtain ⟨a, b, c, d⟩ := hce1 l
        exact ⟨a, b, lt_of_lt_of_eq c hZb_eq.symm, d⟩
      ce2 := hce2
      hc := fun g l hd => by
        rcases g with v | l'
        · exact hshce ⟨toSp v, h_hd_to_short v hd⟩ l
        · exact hhoLce l' l
      rp1 := fun k hk => by
        obtain ⟨a, b, c, d⟩ := hrp1 k hk
        exact ⟨a, b, c, lt_of_lt_of_eq d hZb_eq.symm⟩
      rp2 := hrp2
      rh := fun k hk => ⟨fun g hd => by
          rcases g with v | l
          · exact hrpsh k hk ⟨toSp v, h_hd_to_short v hd⟩
          · exact hrphoL k hk l,
        fun l => hrpce k hk l⟩
      hm := fun v c hbv => by
        change rp.base v.1.1 = some c at hbv
        have hsr : srow (toSp v) = some (c, rp.hf v.1.1) := by simp [srow, toSp, hbv]
        change rp.base (hspos (toSp v)).1 = some c ∧ rp.hf (hspos (toSp v)).1 = !rp.hf v.1.1
        rw [hspos_some (toSp v) c (rp.hf v.1.1) hsr]
        exact hru_br c (shR c (rp.hf v.1.1) ⟨toSp v, hsr⟩) (!rp.hf v.1.1)
      hn := fun v hbv hd => by
        change rp.base v.1.1 = none at hbv
        have hsr : srow (toSp v) = none := by simp [srow, toSp, hbv]
        change rp.base (hspos (toSp v)).1 = none
        by_cases s1 : isSu v.1.1
        · rw [hspos_su (toSp v) hsr s1]; exact hx₀_base
        · rw [hspos_gl (toSp v) hsr s1 (h_hd_to_short v hd)]; exact (shG _).1.2.2
      hx := fun v hsk => by
        obtain ⟨i, hf, he⟩ := (hsk_iff v.1.1).1 hsk
        have hbv : rp.base v.1.1 = none := he ▸ hsu_base ⟨i, hf.1⟩
        have hsr : srow (toSp v) = none := by simp [srow, toSp, hbv]
        change (hspos (toSp v)).1 = rp.x₀
        rw [hspos_su (toSp v) hsr ⟨⟨i, hf.1⟩, he⟩]
      lm := by
        rintro ⟨⟨l', i, c, x, β'⟩ | ⟨l', i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩, k⟩ hmn
        · refine ⟨c, ?_, ?_, ?_⟩
          · dsimp only [D, allocCe]; exact (hru_br c x β').1
          · dsimp only [D, allocHoL]; exact (hru_br c (σ i x) (!β')).1
          · dsimp only [D, allocCe, allocHoL]; rw [(hru_br c (σ i x) (!β')).2, (hru_br c x β').2]
        · refine ⟨c, ?_, ?_, ?_⟩
          · dsimp only [D, allocCe]; exact (hru_br c x false).1
          · dsimp only [D, allocHoL]; exact (hru_br c x true).1
          · dsimp only [D, allocCe, allocHoL]; rw [(hru_br c x true).2, (hru_br c x false).2]; rfl
        · cases hmn
        · cases hmn
      tl1 := fun x hx => by
        obtain ⟨c, β', k, rfl⟩ := hx
        obtain ⟨hT, hbc, -⟩ := htl_spec c β' k
        obtain ⟨hlen, hk⟩ := rp.hTc _ hT
        have hnl : ¬ lg (tl_f c β' k) := by intro hlg; dsimp only [lg] at hlg; rw [show (U.C (tl_f c β' k)).length = 1 from hlen] at hlg; have := hge_2Tu; omega
        refine ⟨?_, by change rp.base _ ≠ none; rw [hbc]; simp, fun y hy => ?_⟩
        · change ln _ = 1; rw [hln_sh _ hnl, show (U.C (tl_f c β' k)).length = 1 from hlen]; decide
        · rintro ⟨c', β'', k', rfl⟩; exact hk _ (U.uf_inr.1 hy).2 (htl_spec c' β'' k').1
      tq1 := fun x hx => by
        obtain ⟨c, β', k, rfl⟩ := hx
        exact ⟨(e_ru c β' ⟨k.1, Nat.lt_of_lt_of_le k.2 hg_row_v⟩).2.1, by change rp.base _ ≠ none; rw [(hru_br c _ β').1]; simp⟩
      dp1 := hdp1
      zk1 := hzk1
      zk2 := hzk2 }
  have net : D.Net σ τ φ ps ru := ⟨hru_inj, hru_lg, fun e k => (hnet e k).1, fun e k => (hnet e k).2⟩
  -- `hmn`, `h_bad_le`, `h_G0_le`, `h_S0_le`, `h_rest_hi`, `h_fz_card`, `h_y2_le`, `h_nL_bd`, `h_V1_le`, `h_e_W`, `h_net_cap`
  have hmn : ∀ e k, ¬ D.mn (e, k) →
      (∃ y : A_ty, ∃ j : Fin aN, e = .inr (.inr (.inl (y, j)))) ∨
      (∃ t : Fin nB × Fin 24, ∃ c : Fin rp.K_rows, e = .inr (.inr (.inr (t, c)))) := by
    rintro (⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨y, j⟩ | ⟨t, c⟩) k h
    · exact absurd trivial h
    · exact absurd trivial h
    · exact .inl ⟨y, j, rfl⟩
    · exact .inr ⟨t, c, rfl⟩
  have hKbun_le := rp.h_Kbun_le
  have hF_card : rp.F_all.card ≤ 528 * rp.K_bun := by
    have hsub : rp.F_all ⊆ univ.image fun p : Fin rp.K_bun × C => rp.cu p.1 p.2 := fun x hx => by
      obtain ⟨r, c, rfl⟩ := (rp.hF_def x).1 hx; exact mem_image.2 ⟨(r, c), mem_univ _, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]; exact Nat.mul_le_mul_right _ hC))
  have hXcut_le := rp.h_cut1
  have hXcut_η := rp.h_cut2
  have hXcut_ρ := rp.h_cut3
  have hKbun_le := rp.h_Kbun_le
  have h_G0_le : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .g).card : ℝ) ≤ 2 * β * rp.H := by
    have hgb := (card_g_bounds D ok hmn).2
    have hsh_pkts : ((univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card : ℝ) ≤
        2 * (univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none).card := by
      have hnat : (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card ≤
          2 * (univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none).card := by
        calc (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card
            ≤ ((univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none) ×ˢ (univ : Finset Bool)).card :=
              card_le_card_of_injOn (fun p : F.P => (p.1, decide (p.2.1 = 1)))
                (fun p hp => by
                  obtain ⟨hb, hnl⟩ := (mem_filter.1 hp).2
                  exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hnl, hb⟩, mem_univ _⟩)
                (fun p₁ hp₁ p₂ hp₂ heq => by
                  obtain ⟨hx, hb⟩ := Prod.mk.inj heq
                  have l1 : p₁.2.1 < 2 := p₁.2.2.trans_le (ok.ls p₁.1 (mem_filter.1 (mem_coe.1 hp₁)).2.2)
                  have l2 : p₂.2.1 < 2 := p₂.2.2.trans_le (ok.ls p₂.1 (mem_filter.1 (mem_coe.1 hp₂)).2.2)
                  have hk : p₁.2.1 = p₂.2.1 := by
                    by_cases a : p₁.2.1 = 1 <;> by_cases b : p₂.2.1 = 1 <;> simp [a, b] at hb ⊢; omega
                  cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
                  dsimp only at hx hk; subst hx; exact congrArg (Sigma.mk x₁) (Fin.ext hk))
          _ = (univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none).card * 2 := by
              rw [card_product, card_univ, Fintype.card_bool]
          _ = 2 * (univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none).card := mul_comm _ _
      exact_mod_cast hnat
    have hlg_pkts : ((univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card : ℝ) ≤
        ((univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card : ℝ) * (3 * T_u + 7) := by
      have hnat : (univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card ≤
          (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card * (3 * T_u + 7) := by
        have hsub : (univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1) ⊆
            (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).biUnion fun x => univ.filter fun p : F.P => p.1 = x :=
          fun p hp => by
            obtain ⟨hb, hl⟩ := (mem_filter.1 hp).2
            exact mem_biUnion.2 ⟨p.1, mem_filter.2 ⟨mem_univ _, hl, hb⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        calc _ ≤ ∑ x ∈ univ.filter (fun x : rp.X => lg x ∧ rp.base x = none), (univ.filter fun p : F.P => p.1 = x).card :=
              (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _x ∈ univ.filter (fun x : rp.X => lg x ∧ rp.base x = none), (3 * T_u + 7) := sum_le_sum fun x hx => by
              have hc : (univ.filter fun p : F.P => p.1 = x).card = ln x := by
                rw [← card_fin (ln x)]
                refine card_nbij (fun p : F.P => if h : p.1 = x then (⟨p.2.1, h ▸ p.2.2⟩ : Fin (ln x)) else ⟨0, hpos x⟩)
                  (fun _ _ => mem_univ _) (fun p₁ h₁ p₂ h₂ heq => ?_) fun k _ => ?_
                · have e1 : p₁.1 = x := (mem_filter.1 (mem_coe.1 h₁)).2
                  have e2 : p₂.1 = x := (mem_filter.1 (mem_coe.1 h₂)).2
                  simp only [dif_pos e1, dif_pos e2] at heq
                  have hk : p₁.2.1 = p₂.2.1 := congrArg Fin.val heq
                  cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
                  dsimp only at e1 e2 hk; subst e1; subst e2
                  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
                · exact ⟨F.pk x k.1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl⟩), by
                    have h1 : (F.pk x k.1).1 = x := rfl
                    simp only [dif_pos h1]
                    exact Fin.ext (UF.pk_snd (F := F) k.2)⟩
              rw [hc]; exact (hln_lg ⟨x, (mem_filter.1 hx).2.1⟩).2
          _ = _ := by rw [sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hgbR : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .g).card : ℝ) ≤
        6 * m' + (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card +
        (univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card +
        8 * ((univ.filter fun w : {p : F.P // ¬ D.lg p.1} => D.base w.1.1 = none).card +
          4 * aN * Fintype.card A_ty + 96 * nB * rp.K_rows) := by
      have hgb' : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .g).card : ℝ) ≤ _ := Nat.cast_le.2 hgb
      push_cast at hgb'
      refine hgb'.trans_eq ?_
      congr 1
      · congr 1
        · congr 1; congr 1; convert rfl
        · congr 1; convert rfl
      · congr 1; congr 1; congr 1; congr 1; convert rfl
    have hsh_sub : (univ.filter fun w : {p : F.P // ¬ D.lg p.1} => D.base w.1.1 = none).card =
        (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card := by
      refine card_nbij Subtype.val (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2, w.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun p hp =>
          ⟨⟨p, (mem_filter.1 hp).2.2⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩), rfl⟩
    have haN_bd : 32 * (aN : ℝ) * Fintype.card A_ty ≤ 0.09 * β * rp.H := by
      rw [hAty_card]
      have h1 : (32 * aN : ℝ) ≤ 3 * T_u + 7 := by
        unfold aN; have hT : (10^12 : ℝ) ≤ T_u := by exact_mod_cast hTu_12
        norm_num; linarith only [hT]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card)
      have heq : 32 * (aN : ℝ) * (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card =
          (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card * (32 * aN) := by ring
      have hnr : ((univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card : ℝ) * (3 * T_u + 7) ≤ 0.09 * β * rp.H := by
        convert rp.h_nonrow_lg_pkts
      calc 32 * (aN : ℝ) * (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card
          = (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card * (32 * aN) := heq
        _ ≤ (univ.filter fun x : rp.X => lg x ∧ rp.base x = none).card * (3 * T_u + 7) := h2
        _ ≤ 0.09 * β * rp.H := hnr
    have hnB_bd : 768 * (nB : ℝ) * rp.K_rows ≤ 0.001 * β * rp.H := by
      have hK_hi : (rp.K_rows : ℝ) ≤ 2 * rp.H / v₀ := by
        have : (rp.K_rows : ℝ) ≤ rp.K_tot := by exact_mod_cast (by have := rp.hK_split; omega : rp.K_rows ≤ rp.K_tot)
        exact this.trans rp.h_Ktot_hi
      have hv_pos : (0 : ℝ) < v₀ := by exact_mod_cast (show 0 < v₀ by omega)
      have h1 := hv0_5
      have h2 : 768 * (nB : ℝ) * (2 * rp.H / v₀) ≤ 0.001 * β * rp.H := by
        rw [show 768 * (nB : ℝ) * (2 * rp.H / v₀) = (1536 * nB * rp.H) / v₀ by ring, div_le_iff₀ hv_pos]
        have hc := mul_le_mul_of_nonneg_right h1 hHR_pos.le
        have hnn : (0 : ℝ) ≤ (nB : ℝ) * rp.H := mul_nonneg (Nat.cast_nonneg _) hHR_pos.le
        have h1536 : (1536 : ℝ) ≤ 0.001 * 10^10 := by norm_num
        calc 1536 * (nB : ℝ) * rp.H = 1536 * ((nB : ℝ) * rp.H) := by ring
          _ ≤ (0.001 * 10^10) * ((nB : ℝ) * rp.H) := mul_le_mul_of_nonneg_right h1536 hnn
          _ = 0.001 * (10^10 * (nB : ℝ) * rp.H) := by ring
          _ ≤ 0.001 * ((v₀ : ℝ) * β * rp.H) := mul_le_mul_of_nonneg_left hc (by norm_num)
          _ = 0.001 * β * rp.H * v₀ := by ring
      exact (mul_le_mul_of_nonneg_left hK_hi (mul_nonneg (by norm_num) (Nat.cast_nonneg _))).trans h2
    have hsh_R : ((univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card : ℝ) ≤ 0.0004 * β * rp.H := by
      have hnr : ((univ.filter fun x : rp.X => ¬ lg x ∧ rp.base x = none).card : ℝ) ≤ 0.0002 * β * rp.H := by
        convert rp.h_nonrow_sh_units using 2
      linarith only [hsh_pkts, hnr]
    have hlg_R : ((univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card : ℝ) ≤ 0.09 * β * rp.H :=
      hlg_pkts.trans (by convert rp.h_nonrow_lg_pkts)
    have hsh_subR : ((univ.filter fun w : {p : F.P // ¬ D.lg p.1} => D.base w.1.1 = none).card : ℝ) =
        ((univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card : ℝ) := by
      exact_mod_cast hsh_sub
    have hgbR' : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .g).card : ℝ) ≤
        6 * m' + (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card +
        (univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card +
        8 * (univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card +
        32 * (aN : ℝ) * Fintype.card A_ty + 768 * (nB : ℝ) * rp.K_rows := by
      have hgbR_exp : 8 * (((univ.filter fun w : {p : F.P // ¬ D.lg p.1} => D.base w.1.1 = none).card : ℝ) +
          4 * (aN : ℝ) * Fintype.card A_ty + 96 * (nB : ℝ) * rp.K_rows) =
          8 * (univ.filter fun w : {p : F.P // ¬ D.lg p.1} => D.base w.1.1 = none).card +
          32 * (aN : ℝ) * Fintype.card A_ty + 768 * (nB : ℝ) * rp.K_rows := by ring
      linarith only [hgbR, hsh_subR, hgbR_exp]
    have h1_g : 6 * (m' : ℝ) ≤ 6 * (β / 4 * rp.H) := mul_le_mul_of_nonneg_left hm'_hi (by norm_num)
    have s1 : ((univ.filter fun p : F.P => D.base p.1 = none ∧ ¬ D.lg p.1).card : ℝ) ≤ 0.0004 * β * rp.H := by
      convert hsh_R
    have s2 : ((univ.filter fun p : F.P => D.base p.1 = none ∧ D.lg p.1).card : ℝ) ≤ 0.09 * β * rp.H := by
      convert hlg_R
    refine hgbR'.trans (le_trans ?_ (by linarith only [mul_nonneg hβ.le hHR_pos.le] :
      6 * (β / 4 * rp.H) + 0.0004 * β * rp.H + 0.09 * β * rp.H + 8 * (0.0004 * β * rp.H) +
        0.09 * β * rp.H + 0.001 * β * rp.H ≤ 2 * β * rp.H))
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1_g (by convert s1)) (by convert s2))
      (mul_le_mul_of_nonneg_left (by convert s1) (by norm_num))) haN_bd) hnB_bd
  have hfz_card_le : Fintype.card {p : F.P // D.fz p.1} ≤ 2 * rp.X_cut.card := by
    calc Fintype.card {p : F.P // D.fz p.1}
        = (univ.filter fun p : F.P => D.fz p.1).card := Fintype.card_subtype _
      _ ≤ (rp.X_cut ×ˢ (univ : Finset Bool)).card :=
          card_le_card_of_injOn (fun p : F.P => (p.1, decide (p.2.1 = 1)))
            (fun p hp => mem_product.2 ⟨(mem_filter.1 hp).2.2.1, mem_univ _⟩)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              obtain ⟨hx, hb⟩ := Prod.mk.inj heq
              have l1 : p₁.2.1 < 2 := p₁.2.2.trans_le (ok.ls p₁.1 (mem_filter.1 (mem_coe.1 hp₁)).2.1)
              have l2 : p₂.2.1 < 2 := p₂.2.2.trans_le (ok.ls p₂.1 (mem_filter.1 (mem_coe.1 hp₂)).2.1)
              have hk : p₁.2.1 = p₂.2.1 := by
                by_cases a : p₁.2.1 = 1 <;> by_cases b : p₂.2.1 = 1 <;> simp [a, b] at hb ⊢; omega
              cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
              dsimp only at hx hk; subst hx; exact congrArg (Sigma.mk x₁) (Fin.ext hk))
      _ = rp.X_cut.card * 2 := by rw [card_product, card_univ, Fintype.card_bool]
      _ = 2 * rp.X_cut.card := mul_comm _ _
  have h_y2_le : ((5 * Fintype.card {p : F.P // D.fz p.1} : ℕ) : ℝ) ≤ η * rp.b' := by
    have h1 : ((5 * Fintype.card {p : F.P // D.fz p.1} : ℕ) : ℝ) ≤ 10 * rp.X_cut.card := by
      exact_mod_cast (by omega : 5 * Fintype.card {p : F.P // D.fz p.1} ≤ 10 * rp.X_cut.card)
    linarith [hXcut_η]
  have h_fz_card : 2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 8 * Fintype.card {p : F.P // D.fz p.1} + 100 ≤ rp.b' := by
    have h9 : (8 * Fintype.card {p : F.P // D.fz p.1} : ℝ) ≤ 0.1 * rp.b' := by
      have hf : (Fintype.card {p : F.P // D.fz p.1} : ℝ) ≤ 2 * rp.X_cut.card := by exact_mod_cast hfz_card_le
      have hρb : ρ₂ * (rp.b' : ℝ) / 10^10 ≤ (rp.b' : ℝ) / 10^10 :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ₂_le1) (by norm_num)
      linarith only [hf, hXcut_ρ, hρb, Nat.cast_nonneg (α := ℝ) rp.b']
    exact_mod_cast (show ((2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 8 * Fintype.card {p : F.P // D.fz p.1} + 100 : ℕ) : ℝ) ≤ rp.b' by
      push_cast; linarith only [rp.sz2, h9, Nat.cast_nonneg (α := ℝ) rp.b'])
  have h_S0_le : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z).card : ℝ) ≤ β / 10 * rp.H := by
    let Z1 : Finset F.P := {F.pk F.x₀ 0}
    let Z2 : Finset F.P := (Icc 8 (8 + U₁ + 2)).biUnion fun k => if hk : k < F.len F.x₀ then {F.pk F.x₀ k} else ∅
    let Z3 : Finset F.P := (univ : Finset (Fin U₁)).biUnion fun i =>
      let v := F.pk (rp.su i) 0
      if hv : ¬ lg v.1 then {v, D.sd K (.inl ⟨v, hv⟩) false, D.sd K (.inl ⟨v, hv⟩) true} else ∅
    let Z4 : Finset F.P := (univ : Finset {p : F.P // D.fz p.1}).biUnion fun p =>
      if hv : ¬ lg p.1.1 then {p.1, D.sd K (.inl ⟨p.1, hv⟩) false, D.sd K (.inl ⟨p.1, hv⟩) true} else ∅
    have hcov : (univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z) ⊆ Z1 ∪ (Z2 ∪ (Z3 ∪ Z4)) := fun p hp => by
      have hz := ok.st_z.1 (mem_filter.1 hp).2
      rcases hz with (rfl | ⟨hx, h1, h2⟩ | ⟨γ, hsk, hγ⟩) | ⟨γ, hfz, hγ⟩
      · exact mem_union_left _ (mem_singleton_self _)
      · refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨p.2.1, mem_Icc.2 ⟨h1, h2⟩, ?_⟩))
        rw [dif_pos (hx ▸ p.2.2), mem_singleton, ← hx, UF.pk_self]
      · rcases γ with v | l
        · obtain ⟨i, hf, he⟩ := (hsk_iff v.1.1).1 hsk
          have hsu_len1 : F.len (rp.su ⟨i, hf.1⟩) = 1 := by
            have := (ok.su1 i hf.1).2.2.1; rw [show D.su i = rp.su ⟨i, hf.1⟩ from dif_pos hf.1] at this; exact this
          have hv1 : v.1 = F.pk (rp.su ⟨i, hf.1⟩) 0 := Dsg.pk_one hsu_len1 he
          refine mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨⟨i, hf.1⟩, mem_univ _, ?_⟩)))
          have hnl : ¬ lg (F.pk (rp.su ⟨i, hf.1⟩) 0).1 := by
            have : (F.pk (rp.su ⟨i, hf.1⟩) 0).1 = rp.su ⟨i, hf.1⟩ := rfl
            rw [this]; intro hlg; dsimp only [lg] at hlg; rw [rp.hsu_len] at hlg; have := hge_2Tu; omega
          rw [dif_pos hnl]
          have hve : v = ⟨F.pk (rp.su ⟨i, hf.1⟩) 0, hnl⟩ := Subtype.ext hv1
          rw [hve] at hγ
          rcases hγ with rfl | ⟨σ, rfl⟩
          · exact mem_insert_self _ _
          · cases σ <;> simp only [mem_insert, mem_singleton, true_or, or_true]
        · exact absurd (ok.ce1 l).1 (ok.sk_n (.inl hsk)).1
      · rcases γ with v | l
        · refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨⟨v.1, hfz⟩, mem_univ _, ?_⟩)))
          rw [dif_pos v.2]
          rcases hγ with rfl | ⟨σ, rfl⟩
          · exact mem_insert_self _ _
          · cases σ <;> simp only [mem_insert, mem_singleton, true_or, or_true]
        · exact absurd (ok.ce1 l).1 hfz.1
    have h1 : Z1.card ≤ 1 := by simp [Z1]
    have h2 : Z2.card ≤ U₁ + 3 :=
      card_biUnion_le.trans ((sum_le_sum fun k _ => by
        by_cases hk : k < F.len F.x₀
        · simp only [dif_pos hk, card_singleton]; exact le_rfl
        · simp only [dif_neg hk, card_empty]; exact Nat.zero_le _).trans (by rw [sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega))
    have h3 : Z3.card ≤ 3 * U₁ :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => by
        by_cases hv : ¬ lg (F.pk (rp.su i) 0).1
        · simp only [dif_pos hv]
          exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_singleton _).le 1)) 1)
        · simp only [dif_neg hv, card_empty]; exact Nat.zero_le _).trans (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]))
    have h4 : Z4.card ≤ 3 * Fintype.card {p : F.P // D.fz p.1} :=
      card_biUnion_le.trans ((sum_le_sum fun p _ => by
        by_cases hv : ¬ lg p.1.1
        · simp only [dif_pos hv]
          exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_singleton _).le 1)) 1)
        · simp only [dif_neg hv, card_empty]; exact Nat.zero_le _).trans (by rw [sum_const, card_univ, smul_eq_mul, mul_comm]))
    have hnat : (univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z).card ≤
        4 * U₁ + 4 + 3 * Fintype.card {p : F.P // D.fz p.1} := by
      have u0 := card_union_le Z1 (Z2 ∪ (Z3 ∪ Z4))
      have u1 := card_union_le Z2 (Z3 ∪ Z4)
      have u2 := card_union_le Z3 Z4
      have htot := (card_le_card hcov).trans (u0.trans (Nat.add_le_add h1 (u1.trans (Nat.add_le_add h2 (u2.trans (Nat.add_le_add h3 h4))))))
      exact htot.trans (by omega)
    have hR : ((univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z).card : ℝ) ≤
        4 * U₁ + 4 + 6 * rp.X_cut.card := by
      have htot : (univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z).card ≤ 4 * U₁ + 4 + 6 * rp.X_cut.card := by
        have a1 := h1; have a2 := h2; have a3 := h3; have a4 := h4; have a5 := hnat; have a6 := hfz_card_le
        omega
      exact_mod_cast htot
    have hU := rp.sz3
    linarith only [hR, hU, hXcut_le, mul_nonneg hβ.le hHR_pos.le]
  have h_rest_hi : (2 * m' + (univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .g).card +
      (univ.filter fun p : F.P => (D.lay K U₁ rp.c₀ m').st p = .z).card +
      (univ.filter fun p : F.P => ∃ r i σ, (D.lay K U₁ rp.c₀ m').st p = .b r i σ).card : ℝ) ≤ 4 * β * rp.H := by
    have hB : ((univ.filter fun p : F.P => ∃ r i σ, (D.lay K U₁ rp.c₀ m').st p = .b r i σ).card : ℝ) ≤
        rp.K_bun * (528 + K.n) := by
      have h1 := card_b_le D ok
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hC _))
    have hB_bd : (rp.K_bun : ℝ) * (528 + K.n) ≤ 0.01 * β * rp.H := by
      have hKn : (528 + K.n : ℝ) ≤ T_u := by exact_mod_cast (show 528 + K.n ≤ T_u by omega)
      have h2 : ρ₂ * T_u ≤ 0.01 * β := by
        have h5 : ρ₂ ≤ β / (10^72 * T_u) :=
          calc ρ₂ ≤ β * s / 10^66 := hρ_sq_le
            _ = (β / 10^66) * s := by ring
            _ ≤ (β / 10^66) * (1 / (10^6 * T_u)) := mul_le_mul_of_nonneg_left hs_bd (div_nonneg hβ.le (by norm_num))
            _ = β / (10^72 * T_u) := by ring
        have h6 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10^72) hTu_pos)).1 h5
        have h7 : ρ₂ * T_u * 10^72 = ρ₂ * (10^72 * T_u) := by ring
        linarith only [h6, h7, hβ]
      calc _ ≤ (ρ₂ * rp.H) * T_u := mul_le_mul hKbun_le hKn (add_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg hρ₂.le hHR_pos.le)
        _ = (ρ₂ * T_u) * rp.H := by ring
        _ ≤ 0.01 * β * rp.H := mul_le_mul_of_nonneg_right h2 hHR_pos.le
    linarith only [hm'_hi, h_G0_le, h_S0_le, hB, hB_bd, mul_nonneg hβ.le hHR_pos.le]
  have h_V1_le : (((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * Zb : ℕ) : ℝ) ≤ 2 / 10^4 * (20 * u * rp.b') := by
    have htot := U.total rp.S_st
    have h2e : 2 * e ≤ (W : ℤ) := by linarith only [hsh.he', hsh.he]
    have hcnt : (univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * (T_u * (2 * W + 1)) ≤ ∑ x : rp.X, (U.C x).length := by
      calc _ = ∑ _x ∈ univ.filter (fun x : rp.X => D.lg x ∧ D.base x ≠ none), (T_u * (2 * W + 1)) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ univ.filter (fun x : rp.X => D.lg x ∧ D.base x ≠ none), (U.C x).length := sum_le_sum fun x hx => (mem_filter.1 hx).2.1
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have hcntZ : ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card : ℤ) * (T_u * (2 * W + 1)) ≤ (rp.H + 1) * (2 * W + 1) := by
      have h1 : ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * (T_u * (2 * W + 1)) : ℤ) ≤ ∑ x : rp.X, ((U.C x).length : ℤ) := by
        exact_mod_cast hcnt
      linarith only [h1, htot, h2e, hsh.he, hsh.hW]
    have hD_pos : (0 : ℝ) < 2 * W + 1 := by exact_mod_cast (show 0 < 2 * W + 1 by omega)
    have hcntR : ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card : ℝ) * T_u ≤ rp.H + 1 := by
      have h1 : ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card : ℝ) * T_u * (2 * W + 1) ≤ (rp.H + 1 : ℝ) * (2 * W + 1) := by
        have h1' : ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card : ℝ) * (T_u * (2 * W + 1)) ≤ (rp.H + 1 : ℝ) * (2 * W + 1) := by exact_mod_cast hcntZ
        linarith only [h1']
      exact le_of_mul_le_mul_right h1 hD_pos
    have hZb_Tu : 10^5 * (Zb : ℝ) ≤ T_u := by exact_mod_cast (show 10^5 * Zb ≤ T_u by omega)
    have hH1 : (rp.H : ℝ) + 1 ≤ 2 * (20 * u * rp.b') := by
      have h1_le : (1 : ℝ) ≤ 0.5 * (20 * (u : ℝ) * rp.b') := by
        have h1' : (1 : ℝ) ≤ (u : ℝ) * T_u * v₀ :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) (by exact_mod_cast (show 1 ≤ T_u by omega))) (by exact_mod_cast (show 1 ≤ v₀ by omega))
        have h2' : (rp.H : ℝ) * (β * ρ₂) ≤ rp.H * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hβ1 hρ₂.le hρ₂_le1) hHR_pos.le
        linarith only [h1', hQ5_H_mul, h2', hM_ge_half]
      have h15 : (1 + β / 10) * (20 * (u : ℝ) * rp.b') ≤ 1.5 * (20 * (u : ℝ) * rp.b') :=
        mul_le_mul_of_nonneg_right (by linarith only [hβ1]) hM_nn
      linarith only [hM_hi_H, h1_le, h15]
    have hZb_mul := mul_le_mul_of_nonneg_left hZb_Tu (Nat.cast_nonneg (α := ℝ) (univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card)
    have hcard_Zb_nn : (0 : ℝ) ≤ (univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * (Zb : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    push_cast
    calc ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card : ℝ) * Zb
        = (1 / 10^5 : ℝ) * ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * (10^5 * Zb)) := by ring
      _ ≤ (1 / 10^5 : ℝ) * ((univ.filter fun x : rp.X => D.lg x ∧ D.base x ≠ none).card * T_u) := mul_le_mul_of_nonneg_left hZb_mul (by norm_num)
      _ ≤ (1 / 10^5 : ℝ) * (rp.H + 1) := mul_le_mul_of_nonneg_left hcntR (by norm_num)
      _ ≤ (1 / 10^5 : ℝ) * (2 * (20 * u * rp.b')) := mul_le_mul_of_nonneg_left hH1 (by norm_num)
      _ ≤ 2 / 10^4 * (20 * u * rp.b') := by linarith only [hM_nn]
  have h_e_W : 2 * e < 2 * (W : ℤ) + 1 ∧ 100 * (((W / 200 : ℕ) : ℤ) + 8 * (4 * (e + 12 + 2 * b) + 8)) ≤ W := by
    have hW1 : (10^11 : ℤ) ≤ W := by exact_mod_cast hW_11
    refine ⟨by omega, ?_⟩
    have hcap : ((W / 200 : ℕ) : ℤ) * 200 ≤ W := by exact_mod_cast Nat.div_mul_le_self W 200
    have he_b : e ≤ 2 * 10^6 := by linarith
    have hb_b : (40000 : ℤ) * b ≤ 2 * W := hb_le
    omega
  have h_net_cap : 2 * (7 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) + (2 * e + 8 * (3 * (T_u : ℤ) + 7))) + (2 * ((W / 200 : ℕ) : ℤ)) * 2 ≤ (2 * ((W / 200 : ℕ) : ℤ)) * lamN ∧
      (3 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) * sq + 4 * (v₀ : ℤ) * (2 * e + 8 * (3 * (T_u : ℤ) + 7))) ≤ (2 * ((W / 200 : ℕ) : ℤ)) * nB ∧
      (7 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) + (2 * e + 8 * (3 * (T_u : ℤ) + 7))) ≤ (2 * ((W / 200 : ℕ) : ℤ)) * aN := by
    have hW1 : (10^11 : ℤ) ≤ W := by exact_mod_cast hW_11
    have hWvT : (10^9 : ℤ) * v₀ * T_u ≤ W := by exact_mod_cast hW_vT
    let qW : ℤ := ((W / 200 : ℕ) : ℤ)
    have hcap_hi : qW * 200 ≤ W := by show ((W / 200 : ℕ) : ℤ) * 200 ≤ (W : ℤ); exact_mod_cast Nat.div_mul_le_self W 200
    have hcap_lo : (W : ℤ) - 200 ≤ qW * 200 := by
      have h1 : W ≤ (W / 200) * 200 + 200 := by have := Nat.div_add_mod W 200; have := Nat.mod_lt W (show 0 < 200 by omega); omega
      have h2 : (W : ℤ) ≤ qW * 200 + 200 := by show (W : ℤ) ≤ ((W / 200 : ℕ) : ℤ) * 200 + 200; exact_mod_cast h1
      linarith only [h2]
    have hTu12 : (10^12 : ℤ) ≤ T_u := by exact_mod_cast hTu_12
    have he_b : e ≤ 2 * 10^6 := by linarith
    have hv0_1' : (1000000 : ℤ) ≤ v₀ := by exact_mod_cast hv0_1
    have he_Tu : e ≤ T_u := by linarith only [he_b, hTu12]
    have hvT_le : (v₀ : ℤ) * T_u ≤ W := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 10^9 by norm_num) (Int.mul_nonneg (by linarith only [hv0_1']) (by linarith only [hTu12]))
      linarith only [this, hWvT]
    have hvT_108 : 108 * ((v₀ : ℤ) * T_u) ≤ W := by
      have := Int.mul_le_mul_of_nonneg_right (show (108 : ℤ) ≤ 10^9 by norm_num) (Int.mul_nonneg (by linarith only [hv0_1']) (by linarith only [hTu12]))
      linarith only [this, hWvT]
    have hT_le_vT : (T_u : ℤ) ≤ (v₀ : ℤ) * T_u := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ v₀ by linarith only [hv0_1']) (show (0 : ℤ) ≤ T_u by linarith only [hTu12])
      linarith only [this]
    have hlam : lamN = 10000 := rfl
    have haN' : aN = 10000 := rfl
    have hsq' : (1 : ℤ) ≤ sq := by exact_mod_cast hsq
    rw [hlam, haN', hnB]; push_cast
    change 2 * (7 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) + (2 * e + 8 * (3 * (T_u : ℤ) + 7))) + 2 * qW * 2 ≤ 2 * qW * 10000 ∧
      3 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) * sq + 4 * (v₀ : ℤ) * (2 * e + 8 * (3 * (T_u : ℤ) + 7)) ≤ 2 * qW * (10000 * sq) ∧
      7 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) + (2 * e + 8 * (3 * (T_u : ℤ) + 7)) ≤ 2 * qW * 10000
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hT_le_vT, hvT_108, hW1, hcap_lo, hcap_hi, he_Tu, hTu12, hb_le]
    · have hmid := Int.mul_le_mul_of_nonneg_left (show 2 * e + 8 * (3 * (T_u : ℤ) + 7) ≤ 27 * (T_u : ℤ) by linarith only [he_Tu, hTu12]) (show (0 : ℤ) ≤ 4 * (v₀ : ℤ) by linarith only [hv0_1'])
      have k1 : 3 * (2 * (W : ℤ) + 1) + 18 * ((W : ℤ) + 2 * b) + 4 * (v₀ : ℤ) * (2 * e + 8 * (3 * (T_u : ℤ) + 7)) ≤ 2 * qW * 10000 := by linarith only [hmid, hvT_108, hW1, hcap_lo, hcap_hi, hb_le]
      have k2 : 18 * ((W : ℤ) + 2 * b) ≤ 2 * qW * 10000 := by linarith only [hW1, hcap_lo, hcap_hi, hb_le]
      have k3 := Int.mul_le_mul_of_nonneg_right k2 (show (0 : ℤ) ≤ (sq : ℤ) - 1 by linarith only [hsq'])
      linarith only [k1, k3]
    · linarith only [hT_le_vT, hvT_108, hW1, hcap_lo, hcap_hi, he_Tu, hTu12, hb_le]
  -- `hneed_j` and `hneed_c` via `sum_extra_long`
  have hga : Gads D.ctr (D.sd K) := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  let hp_tot : {v : F.P // ¬ D.lg v.1} → {j : rp.X // lg j} := fun v => hp v.1.1 v.2 (toSp v).2
  have hhp_eq : ∀ (γ : D.G) (h : ¬ D.lg (D.ctr γ).1), (D.sd K γ false).1 = (hp_tot ⟨D.ctr γ, h⟩).1 := fun γ h => by
    rcases γ with v | l
    · by_cases hd : D.hd (.inl v)
      · rw [Dsg.sd_h hd]; rfl
      · obtain ⟨r, c, hrc⟩ := not_not.1 hd
        have hsd := ok.sd_b (γ := .inl v) hrc false
        have h1 : (D.sd K (.inl v) false).1 = pu r := by rw [hsd]; rfl
        have hnsu : ¬ isSu v.1.1 := fun ⟨i, hi⟩ => rp.hcu_not_cut r c (by change v.1.1 = rp.cu r c at hrc; rw [← hrc, hi]; exact rp.hsu_cut i)
        have hcu : isCu v.1.1 := ⟨r, c, hrc⟩
        have hsr : srow (toSp v) = none := by
          have hb : rp.base v.1.1 = none := by change v.1.1 = rp.cu r c at hrc; rw [hrc]; exact hcu_base r c
          simp [srow, toSp, hb]
        have hre : hcu.choose = r := by obtain ⟨c', hc'⟩ := hcu.choose_spec; exact (rp.hcu_inj _ _ _ _ (hc'.symm.trans hrc)).1
        rw [h1]
        show pu r = (hspos (toSp v)).1
        rw [hspos_cu (toSp v) hsr hnsu hcu, hre]
    · exact absurd (ok.ce1 l).1 h
  have hsp_bij : ∀ j : {x : rp.X // lg x},
      ∑ p ∈ univ.filter (fun p : {v : F.P // ¬ D.lg v.1} => (hp_tot p).1 = j.1), 2 * ((W : ℤ) - shD (U.C p.1.1).length) =
      ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length) := fun j =>
    sum_bij (fun p _ => toSp p)
      (fun p hp' => mem_filter.2 ⟨mem_univ _, Subtype.ext (mem_filter.1 hp').2⟩)
      (fun _ _ _ _ h => toSp_inj h)
      (fun ⟨⟨x, hx⟩, k⟩ h =>
        have hk' : k.1 < ln x := by rw [hln_sh x hx]; exact k.2
        have hfk : (toSp ⟨F.pk x k.1, hx⟩).2 = k := Fin.ext (UF.pk_snd (F := F) hk')
        ⟨⟨F.pk x k.1, hx⟩, mem_filter.2 ⟨mem_univ _, by
          show (hp x hx (toSp ⟨F.pk x k.1, hx⟩).2).1 = j.1
          rw [hfk]
          exact congrArg (fun z : {x : rp.X // lg x} => z.1) (mem_filter.1 h).2⟩,
          Sigma.ext (Subtype.ext rfl) (heq_of_eq hfk)⟩)
      (fun _ _ => rfl)
  have hneed_eq : ∀ j : {x : rp.X // D.lg x},
      need W (fun p : F.P => p.1) (fun x => ((U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K) j.1 =
      (((U.C j.1).length : ℤ) -
        ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
      (ln j.1 : ℤ) * (2 * (W : ℤ) + 1) := fun j => by
    unfold need
    have hcard : (univ.filter fun p : F.P => p.1 = j.1).card = ln j.1 := by
      rw [← card_fin (ln j.1)]
      refine card_nbij (fun p : F.P => if h : p.1 = j.1 then (⟨p.2.1, h ▸ p.2.2⟩ : Fin (ln j.1)) else ⟨0, hpos j.1⟩)
        (fun _ _ => mem_univ _) (fun p₁ h₁ p₂ h₂ heq => ?_) fun k _ => ?_
      · have e1 : p₁.1 = j.1 := (mem_filter.1 (mem_coe.1 h₁)).2
        have e2 : p₂.1 = j.1 := (mem_filter.1 (mem_coe.1 h₂)).2
        simp only [dif_pos e1, dif_pos e2] at heq
        have hk : p₁.2.1 = p₂.2.1 := congrArg Fin.val heq
        cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
        dsimp only at e1 e2 hk; subst e1; subst e2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
      · exact ⟨F.pk j.1 k.1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl⟩), by
          have h1 : (F.pk j.1 k.1).1 = j.1 := rfl
          simp only [dif_pos h1]
          exact Fin.ext (UF.pk_snd (F := F) k.2)⟩
    have hex := sum_extra_long F (lg := D.lg) (d := fun x => shD (U.C x).length) (W := W)
      (fun γ _ => by
        by_cases hd : D.hd γ
        · rw [Dsg.sd_h hd, Dsg.sd_h hd]; rfl
        · obtain ⟨r, c, hr⟩ := not_not.1 hd; rw [ok.sd_b hr, ok.sd_b hr]; rfl)
      (fun v hv => ⟨.inl ⟨v, hv⟩, rfl⟩)
      hga hp_tot hhp_eq j.1
    rw [sum_add_distrib]
    calc ((U.C j.1).length : ℤ) -
          (∑ v ∈ univ.filter (fun v : F.P => v.1 = j.1), (2 * (W : ℤ) + 1) +
            ∑ v ∈ univ.filter (fun v : F.P => v.1 = j.1), extra (W : ℤ) (fun p : F.P => p.1) (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K) v)
        = ((U.C j.1).length : ℤ) -
          ((ln j.1 : ℤ) * (2 * (W : ℤ) + 1) +
            ∑ p ∈ univ.filter (fun p : {v : F.P // ¬ D.lg v.1} => (hp_tot p).1 = j.1), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) := by
          rw [sum_const, nsmul_eq_mul, hcard, hex]; convert rfl
      _ = ((U.C j.1).length : ℤ) -
          ((ln j.1 : ℤ) * (2 * (W : ℤ) + 1) +
            ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) := by
          congr 2; convert hsp_bij j
      _ = (((U.C j.1).length : ℤ) -
            ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
          (ln j.1 : ℤ) * (2 * (W : ℤ) + 1) := by ring
  let P : UnitLay rp L n₁ Zb kB W_row kt κ s ρ :=
    { ln := ln, hpos := hpos, hln_sum := hln_sum, A_ty := A_ty, fA := inferInstance,
      Ix_n := Ix_n, m' := m', g_row := g_row, sq := sq, nB := nB, hnB := by omega,
      σ := σ, τ := τ, φ := φ, ps := ps, ru := ru, hh := hh, cr := cr, hhIx := hhIx,
      D := D, ok := ok, net := net,
      hZb := rfl, hn₁ := rfl, hσ := hσ, hτ := hτ, hφ := hφ, hp_inj := hp_inj,
      hhIx_inj := hhIx_inj, hhh_eq := fun _ => ⟨rfl, rfl⟩, hhh_ok := hhh_ok,
      hmn := hmn, hDlg := fun _ => Iff.rfl, hDbase := rfl, hDhf := rfl, hDcu := rfl,
      hDsu := fun i hi => dif_pos hi,
      hDtl := fun x hx => by
        obtain ⟨c, β', k, h⟩ := hx
        subst h; exact ⟨(htl_spec c β' k).1, by rw [(htl_spec c β' k).2.1]; simp⟩,
      hDfz := fun x => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => not_congr (hsk_iff x).symm,
      hx₁ := by
        have hnl : ¬ lg rp.x₁ := by intro hlg; dsimp only [lg] at hlg; rw [show (U.C rp.x₁).length = 1 from hx₁_len] at hlg; have := hge_2Tu; omega
        refine ⟨hnl, ?_, ⟨hx₁_b, .inr ⟨fun hf => hx₁_nC hf.2.1, fun hs => ?_, fun r c he => hx₁_nF ((rp.hF_def _).2 ⟨r, c, he⟩)⟩⟩,
          U.uf_inr.2 ⟨fun he => hx₁_nC (by rw [he]; exact rp.hx₀_cut), hx₁_up⟩, fun y h => hx₁_nk y (U.uf_inr.1 h).2⟩
        · change ln rp.x₁ = 1; rw [hln_sh _ hnl, show (U.C rp.x₁).length = 1 from hx₁_len]; decide
        · obtain ⟨i, hf, he⟩ := (hsk_iff rp.x₁).1 hs; exact hx₁_nC (by rw [he]; exact rp.hsu_cut ⟨i, hf.1⟩)
      htl_card := fun β' => by
        have h1 : (univ.filter fun x : rp.X => D.tl x ∧ D.hf x = β') =
            (univ : Finset (Fin rp.K_rows)).biUnion fun c => univ.image (tl_f c β') := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image, D, tl]
          constructor
          · rintro ⟨⟨c, β'', k, rfl⟩, hhf⟩
            have := (htl_spec c β'' k).2.2; rw [hhf] at this; subst this
            exact ⟨c, k, rfl⟩
          · rintro ⟨c, k, rfl⟩; exact ⟨⟨c, β', k, rfl⟩, (htl_spec c β' k).2.2⟩
        have h2 : ((univ : Finset (Fin rp.K_rows)).biUnion fun c => univ.image (tl_f c β')).card = rp.K_rows * (kt * g_row) := by
          rw [card_biUnion]
          · rw [sum_congr rfl fun c _ => by rw [card_image_of_injective _ (htl_inj c β'), card_univ, Fintype.card_fin],
              sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          · intro c _ c' _ hne; refine disjoint_left.2 fun x hx hx' => hne ?_
            obtain ⟨k, -, rfl⟩ := mem_image.1 hx; obtain ⟨k', -, he⟩ := mem_image.1 hx'
            exact Option.some.inj ((htl_spec c β' k).2.1.symm.trans (by rw [← he]; exact (htl_spec c' β' k').2.1))
        convert (congrArg card h1).trans h2
      htq_card := fun β' => by
        let g_tq : Fin rp.K_rows × Fin g_row → rp.X := fun p => (e_ru p.1 β' ⟨p.2.1, p.2.2.trans_le hg_row_v⟩).1
        have h1 : (univ.filter fun x : rp.X => D.tq x ∧ D.hf x = β') = univ.image g_tq := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists, D, tq, g_tq]
          constructor
          · rintro ⟨⟨c, β'', k, rfl⟩, hhf⟩
            have hbr := (e_ru c β'' ⟨k.1, k.2.trans_le hg_row_v⟩).2.2.2
            change rp.hf (e_ru c β'' ⟨k.1, k.2.trans_le hg_row_v⟩).1 = β' at hhf
            rw [hhf] at hbr; subst hbr
            exact ⟨c, k, rfl⟩
          · rintro ⟨c, k, rfl⟩
            exact ⟨⟨c, β', k, rfl⟩, (e_ru c β' ⟨k.1, k.2.trans_le hg_row_v⟩).2.2.2⟩
        have hg_inj : Function.Injective g_tq := fun ⟨c, k⟩ ⟨c', k'⟩ h => by
          have hb1 := (e_ru c β' ⟨k.1, k.2.trans_le hg_row_v⟩).2.2.1
          have hb2 := (e_ru c' β' ⟨k'.1, k'.2.trans_le hg_row_v⟩).2.2.1
          change (e_ru c β' _).1 = (e_ru c' β' _).1 at h
          rw [h] at hb1
          have hc : c = c' := Option.some.inj (hb1.symm.trans hb2)
          subst hc
          exact Prod.ext rfl (Fin.ext (congrArg (fun z : Fin rp.v => z.1) ((e_ru c β').injective (Subtype.ext h))))
        convert (congrArg card h1).trans
          (by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
      hbase_card := fun c => by
        have hP_eq : ∀ x : rp.X, (univ.filter fun p : F.P => p.1 = x).card = ln x := fun x => by
          rw [← card_fin (ln x)]
          refine card_nbij (fun p : F.P => if h : p.1 = x then (⟨p.2.1, h ▸ p.2.2⟩ : Fin (ln x)) else ⟨0, hpos x⟩)
            (fun _ _ => mem_univ _) (fun p₁ h₁ p₂ h₂ heq => ?_) fun k _ => ?_
          · have e1 : p₁.1 = x := (mem_filter.1 (mem_coe.1 h₁)).2
            have e2 : p₂.1 = x := (mem_filter.1 (mem_coe.1 h₂)).2
            simp only [dif_pos e1, dif_pos e2] at heq
            have hk : p₁.2.1 = p₂.2.1 := congrArg Fin.val heq
            cases p₁ with | mk x₁ k₁ => cases p₂ with | mk x₂ k₂ =>
            dsimp only at e1 e2 hk; subst e1; subst e2
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
          · exact ⟨F.pk x k.1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl⟩), by
              have h1 : (F.pk x k.1).1 = x := rfl
              simp only [dif_pos h1]
              exact Fin.ext (UF.pk_snd (F := F) k.2)⟩
        have hsub : (univ.filter fun p : F.P => D.base p.1 = some c) ⊆
            (univ.filter fun x : rp.X => rp.base x = some c).biUnion fun x => univ.filter fun p : F.P => p.1 = x :=
          fun p hp => mem_biUnion.2 ⟨p.1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        have hsum_le : (univ.filter fun p : F.P => D.base p.1 = some c).card ≤
            ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c), ln x :=
          (card_le_card hsub).trans (card_biUnion_le.trans_eq (sum_congr rfl fun x _ => hP_eq x))
        have hsplit : ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c), ln x =
            ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ lg x), ln x +
            ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x), ln x := by
          rw [← sum_filter_add_sum_filter_not (univ.filter fun x : rp.X => rp.base x = some c) lg]
          congr 1 <;> (refine sum_congr ?_ fun _ _ => rfl; ext x; simp only [mem_filter, mem_univ, true_and])
        have hlg_card : (univ.filter fun x : rp.X => rp.base x = some c ∧ lg x).card = 2 * rp.v := by
          have hd := filter_card_add_filter_neg_card_eq_card (s := univ.filter fun x : rp.X => rp.base x = some c ∧ lg x) (fun x => rp.hf x = true)
          have ht : ((univ.filter fun x : rp.X => rp.base x = some c ∧ lg x).filter fun x => rp.hf x = true).card = rp.v := by
            rw [← hRuLg_card c true, Fintype.card_subtype]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨b, a, d⟩, fun ⟨b, a, d⟩ => ⟨⟨a, b⟩, d⟩⟩
          have hf : ((univ.filter fun x : rp.X => rp.base x = some c ∧ lg x).filter fun x => ¬ rp.hf x = true).card = rp.v := by
            rw [← hRuLg_card c false, Fintype.card_subtype]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; cases rp.hf x <;> simp
            exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
          omega
        have hlg_sum : ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ lg x), ln x ≤ 2 * rp.v * (3 * T_u + 7) := by
          calc _ ≤ ∑ _x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ lg x), (3 * T_u + 7) :=
                sum_le_sum fun x hx => (hln_lg ⟨x, (mem_filter.1 hx).2.2⟩).2
            _ = _ := by rw [sum_const, smul_eq_mul, hlg_card]
        have hsh_sum : ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x), ln x ≤ 2 * rp.v := by
          have hhf_s : ∀ β' : Bool, ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x ∧ rp.hf x = β'), ln x ≤ rp.v := fun β' => by
            have h1 := rp.hV_sum 1 ⟨c.1, by have := rp.hK_split; omega⟩ β'
            have h2 := rp.hV_sum 2 ⟨c.1, by have := rp.hK_split; omega⟩ β'
            have hsub' : univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x ∧ rp.hf x = β') ⊆
                univ.filter (fun x : rp.X => rp.base_all x = some ⟨c.1, by have := rp.hK_split; omega⟩ ∧ rp.hf x = β') :=
              fun x hx => let ⟨hb, _, hh⟩ := (mem_filter.1 hx).2; mem_filter.2 ⟨mem_univ _, (hbase_of_ba x c).1 hb, hh⟩
            have hle : ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x ∧ rp.hf x = β'), ln x ≤
                rp.V 1 + 2 * rp.V 2 := by
              rw [← h1, ← h2, mul_sum, ← sum_add_distrib]
              refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset hsub')
              have hnl' : ¬ T_u * (2 * W + 1) ≤ (rp.U.C x).length := (mem_filter.1 hx).2.2.1
              rw [hln_sh x hnl']; unfold shLen
              by_cases hl : (U.C x).length = 1
              · dsimp only; rw [if_pos hl, if_pos hl]; exact Nat.le_add_right _ _
              · dsimp only; rw [if_neg hl, if_neg hl]
                have h2c : (if ¬ T_u * (2 * W + 1) ≤ (rp.U.C x).length ∧ (rp.U.C x).length ≠ 1 then (1 : ℕ) else 0) = 1 :=
                  if_pos ⟨hnl', hl⟩
                rw [h2c]; decide
            have := rp.h_row_sh_fit; rw [← rp.hV0_eq] at this; exact hle.trans this
          have hsp := sum_filter_add_sum_filter_not (univ.filter fun x : rp.X => rp.base x = some c ∧ ¬ lg x) (fun x => rp.hf x = true) ln
          have e1 : (univ.filter fun x : rp.X => rp.base x = some c ∧ ¬ lg x).filter (fun x => rp.hf x = true) =
              univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x ∧ rp.hf x = true) := by
            ext x; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩⟩
          have e2 : (univ.filter fun x : rp.X => rp.base x = some c ∧ ¬ lg x).filter (fun x => ¬ rp.hf x = true) =
              univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x ∧ rp.hf x = false) := by ext x; simp only [mem_filter, mem_univ, true_and]; cases rp.hf x <;> simp
          rw [e1, e2] at hsp
          have ht := hhf_s true; have hf := hhf_s false; omega
        rw [hWrow]
        have htot_sum : ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c), ln x ≤ 2 * rp.v * (3 * T_u + 8) := by
          rw [hsplit]
          calc ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ lg x), ln x +
                ∑ x ∈ univ.filter (fun x : rp.X => rp.base x = some c ∧ ¬ lg x), ln x
              ≤ 2 * rp.v * (3 * T_u + 7) + 2 * rp.v := Nat.add_le_add hlg_sum hsh_sum
            _ = 2 * rp.v * (3 * T_u + 8) := by ring
        exact (hsum_le.trans htot_sum).trans
          (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 rp.h_v_lt.le)) (le_max_right _ _))
      hsh_spec := fun x hx => by
        rw [hln_sh x hx]
        rcases sh_eq (hshort_U x hx) with ⟨_, hd, hl, hs⟩ | ⟨h1, h2, h3, hl, hs⟩
        · exact .inl ⟨hd, hl, hs⟩
        · rw [Int.toNat_of_nonneg (by linarith [hsh.hW])] at h2
          exact .inr ⟨h1, h2, h3, hl, hs⟩
      hlg_spec := fun x hx => by
        obtain ⟨h1, h2⟩ := hln_lg ⟨x, hx⟩
        have hTlo_ge : 2 ≤ Tlo := by dsimp only [Tlo]; omega
        have hev : (((U.C x).length : ℤ) - (ln x : ℤ)) % 2 = 0 := by
          obtain ⟨k, hk⟩ := hln_ev ⟨x, hx⟩
          have h2k : ((U.C x).length : ℤ) - (ln x : ℤ) = 2 * k := by linarith only [hk]
          rw [h2k]; exact Int.mul_emod_right 2 k
        exact ⟨Nat.le_trans hTlo_ge h1, hev, h2⟩
      hneed_j := fun j => by
        have h1 : need W (fun p : F.P => p.1) (fun x => ((U.C x).length : ℤ))
            (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K) j.1 =
          (((U.C j.1).length : ℤ) -
            ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = ⟨j.1, j.2⟩), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
          (ln j.1 : ℤ) * (2 * (W : ℤ) + 1) := by convert hneed_eq j
        have h2 : |(((U.C j.1).length : ℤ) -
            ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = ⟨j.1, j.2⟩), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
          (ln j.1 : ℤ) * (2 * (W : ℤ) + 1)| < 7 * (2 * (W : ℤ) + 1) := by convert hln_bd ⟨j.1, j.2⟩
        refine lt_of_eq_of_lt ?_ h2
        apply congrArg abs
        refine Eq.trans ?_ h1
        unfold need extra
        apply congr_arg₂ (fun a b => a - b) rfl
        apply Finset.sum_congr (by ext p; simp only [mem_filter, mem_univ, true_and])
        intro p _
        apply congrArg (fun t => 2 * (W : ℤ) + 1 + t)
        apply Finset.sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and])
        intro x _
        rfl
      hneed_c := fun c => by
        rw [filter_true_of_mem fun _ _ => trivial]
        have hsum_cl : ∀ (f : rp.X → ℤ),
            ∑ x : Fin rp.v × Bool, f (ru (.inl (c, x))) +
            ∑ y ∈ univ.filter (fun y : A_ty => (φ y).1 = c), f (ru (.inr y)) =
            ∑ j ∈ univ.filter (fun j : {x : rp.X // lg x} => cl j = c), f j.1 := fun f => by
          let S1 := (univ : Finset (Fin rp.v × Bool)).image fun x => (⟨ru (.inl (c, x)), (e_ru c x.2 x.1).2.1⟩ : {x : rp.X // lg x})
          let S2 := (univ.filter fun y : A_ty => (φ y).1 = c).image fun y => (⟨ru (.inr y), y.2.1⟩ : {x : rp.X // lg x})
          have hd : Disjoint S1 S2 := disjoint_left.2 fun j h1 h2 => by
            obtain ⟨x, -, hx⟩ := mem_image.1 h1; obtain ⟨y, -, hy⟩ := mem_image.1 h2
            have heq : ru (.inl (c, x)) = ru (.inr y) := congrArg (fun z : {x : rp.X // lg x} => z.1) (hx.trans hy.symm)
            have hsum : (Sum.inl (c, x) : Ru rp.K_rows rp.v ⊕ A_ty) = Sum.inr y := hru_inj heq
            cases hsum
          have hcl_some : ∀ (j : {x : rp.X // lg x}) (c' : Fin rp.K_rows), rp.base j.1 = some c' → cl j = c' := fun j c' hb => by
            dsimp only [cl]; split
            · rename_i c'' hc''; exact Option.some.inj (hc''.symm.trans hb)
            · rename_i hc''; exact absurd (hc''.symm.trans hb) (by simp)
          have hcl_none : ∀ (j : {x : rp.X // lg x}) (hb : rp.base j.1 = none), cl j = (φ ⟨j.1, j.2, hb⟩).1 := fun j hb => by
            dsimp only [cl]; split
            · rename_i c'' hc''; exact absurd (hc''.symm.trans hb) (by simp)
            · rfl
          have hu : S1 ∪ S2 = univ.filter fun j : {x : rp.X // lg x} => cl j = c := by
            ext j; simp only [S1, S2, mem_union, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro (⟨x, rfl⟩ | ⟨y, hy, rfl⟩)
              · exact hcl_some _ c (hru_br c x.1 x.2).1
              · rw [hcl_none _ (hru_ba y)]; exact hy
            · intro hcl
              rcases hb : rp.base j.1 with _ | c'
              · rw [hcl_none j hb] at hcl
                exact .inr ⟨⟨j.1, j.2, hb⟩, hcl, Subtype.ext rfl⟩
              · rw [hcl_some j c' hb] at hcl; subst hcl
                obtain ⟨w, hw⟩ := (hru_lg j.1).1 j.2
                rcases w with ⟨c'', i, β'⟩ | y
                · have hbr := hru_br c'' i β'; rw [hw, hb] at hbr
                  obtain rfl := Option.some.inj hbr.1
                  exact .inl ⟨(i, β'), Subtype.ext hw⟩
                · rw [← hw, hru_ba y] at hb; cases hb
          have h_u := sum_union (f := fun j : {x : rp.X // lg x} => f j.1) hd
          have h_i1 := sum_image (f := fun j : {x : rp.X // lg x} => f j.1) (s := (univ : Finset (Fin rp.v × Bool)))
            (g := fun x => (⟨ru (.inl (c, x)), (e_ru c x.2 x.1).2.1⟩ : {x : rp.X // lg x}))
            (fun x _ x' _ h => (Prod.mk.inj (Sum.inl.inj (hru_inj (congrArg (fun z : {x : rp.X // lg x} => z.1) h)))).2)
          have h_i2 := sum_image (f := fun j : {x : rp.X // lg x} => f j.1) (s := univ.filter fun y : A_ty => (φ y).1 = c)
            (g := fun y => (⟨ru (.inr y), y.2.1⟩ : {x : rp.X // lg x}))
            (fun y _ y' _ h => Subtype.ext (congrArg (fun z : {x : rp.X // lg x} => z.1) h))
          rw [← hu, h_u, h_i1, h_i2]
        have h1 := hsum_cl (need W (fun p : F.P => p.1) (fun x => ((U.C x).length : ℤ))
              (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K))
        have h2 := sum_congr (s₁ := univ.filter fun j : {x : rp.X // lg x} => cl j = c) rfl fun j _ => hneed_eq j
        have h3 : (∑ x : Fin rp.v × Bool,
            need W (fun p : F.P => p.1) (fun x => ((U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K) (ru (.inl (c, x))) +
          ∑ y ∈ univ.filter (fun y : A_ty => (φ y).1 = c),
            need W (fun p : F.P => p.1) (fun x => ((U.C x).length : ℤ)) (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd K) (ru (.inr y))) =
          ∑ j ∈ univ.filter (fun j : {x : rp.X // lg x} => cl j = c),
            ((((U.C j.1).length : ℤ) -
              ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
            (ln j.1 : ℤ) * (2 * (W : ℤ) + 1)) := h1.trans h2
        have h4 : |∑ j ∈ univ.filter (fun j : {x : rp.X // lg x} => cl j = c),
            ((((U.C j.1).length : ℤ) -
              ∑ p ∈ univ.filter (fun p : Sp => hp p.1.1 p.1.2 p.2 = j), 2 * ((W : ℤ) - shD (U.C p.1.1).length)) -
            (ln j.1 : ℤ) * (2 * (W : ℤ) + 1))| < 3 * (2 * (W : ℤ) + 1) := by convert hln_cl c
        refine lt_of_eq_of_lt ?_ h4
        apply congrArg abs
        refine Eq.trans ?_ h3
        apply congr_arg₂ (fun a b => a + b)
        · apply Finset.sum_congr rfl; intro x _
          unfold need extra
          apply congr_arg₂ (fun a b => a - b) rfl
          apply Finset.sum_congr (by ext p; simp only [mem_filter, mem_univ, true_and])
          intro p _
          apply congrArg (fun t => 2 * (W : ℤ) + 1 + t)
          apply Finset.sum_congr (by ext z; simp only [mem_filter, mem_univ, true_and])
          intro z _; rfl
        · apply Finset.sum_congr rfl; intro y _
          unfold need extra
          apply congr_arg₂ (fun a b => a - b) rfl
          apply Finset.sum_congr (by ext p; simp only [mem_filter, mem_univ, true_and])
          intro p _
          apply congrArg (fun t => 2 * (W : ℤ) + 1 + t)
          apply Finset.sum_congr (by ext z; simp only [mem_filter, mem_univ, true_and])
          intro z _; rfl
      h_x0_len := by have := (hln_lg ⟨rp.x₀, rp.hx₀_lg⟩).1; dsimp only [Tlo] at this; omega,
      h_G0_le := h_G0_le, h_m_lo := hm'_lo, h_m_hi := hm'_hi,
      h_Ix_eq := rfl, h_Ix_lo := hIx_lo_H, h_Ix_hi := hIx_hi_H,
      h_An_lo := hAn_lo, h_An_hi := hAn_hi,
      h_g_big := h_g_big, h_g_row_def := ⟨θ' / κ, by rw [hθκ]; exact hθ1, by rw [hθκ]; exact hθ2, hθe⟩,
      h_rest_hi := h_rest_hi, h_fz_card := by convert h_fz_card, h_y2_le := by convert h_y2_le,
      h_S0_le := h_S0_le, h_V1_le := by convert h_V1_le,
      h_e_W := h_e_W, h_net_cap := h_net_cap }
  -- the units with reserved packets are spread over the rows
  have hin : ∀ y : A_ty, P.Sy Ct y → y ∈ Sr := fun y hy => by
    rcases hy with ⟨r, h⟩ | ⟨v, hv, h⟩
    · exact mem_union_left _ (mem_image.2 ⟨r, mem_univ _, Subtype.ext h⟩)
    · obtain ⟨h1, h2, h3⟩ := hCt_ty (toSp v) hv
      have h4 : ru (.inr (shA (toSp v))) = ru (.inr y) := (hshA _ h1 h2 h3).symm.trans h
      exact mem_union_right _ (mem_image.2 ⟨toSp v, mem_filter.2 ⟨mem_univ _, hv⟩, Sum.inr.inj (hru_inj h4)⟩)
  refine ⟨P, fun S c h => (card_le_card fun y hy => mem_filter.2 ⟨hin y (h y hy).1, (h y hy).2⟩).trans (hφS c), fun x => ?_⟩
  refine (card_le_card_of_injOn (t := (univ : Finset Bool)) (fun v => if h : toSp v ∈ Sgl then (shG ⟨toSp v, h⟩).2 else false) (fun _ _ => mem_univ _) fun v₁ hv₁ v₂ hv₂ e => ?_).trans_eq (by rw [card_univ, Fintype.card_bool])
  obtain ⟨a1, a2⟩ := (mem_filter.1 (mem_coe.1 hv₁)).2
  obtain ⟨b1, b2⟩ := (mem_filter.1 (mem_coe.1 hv₂)).2
  obtain ⟨p1, p2, p3⟩ := hCt_ty (toSp v₁) a1
  obtain ⟨q1, q2, q3⟩ := hCt_ty (toSp v₂) b1
  have m1 : toSp v₁ ∈ Sgl := mem_filter.2 ⟨mem_univ _, p1, p2, p3⟩
  have m2 : toSp v₂ ∈ Sgl := mem_filter.2 ⟨mem_univ _, q1, q2, q3⟩
  have h5 : shA (toSp v₁) = shA (toSp v₂) := Sum.inr.inj (hru_inj ((hshA _ p1 p2 p3).symm.trans ((show (hspos (toSp v₁)).1 = (hspos (toSp v₂)).1 from a2.trans b2.symm).trans (hshA _ q1 q2 q3))))
  dsimp only [shA] at h5 e
  rw [dif_pos m1, dif_pos m2] at h5 e
  exact toSp_inj (congrArg Subtype.val (hshG_inj (Prod.ext h5 e)))

end LargeTrees.LongChains

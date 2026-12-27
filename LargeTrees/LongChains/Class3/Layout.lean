import LargeTrees.LongChains.Class3.RowPack
import LargeTrees.LongChains.Layout.FromRows

/-!
# Class 3: single-tree layout construction (`Class3Pack` and `class3_layout`)

Given a tree `G` and the constants fixed in `LongChains/Class3`, calls `build_row_pack` (Part A), hands the rows over to the shared `unit_lay` (Part B),
and adds the bounds that need small degrees everywhere: links between rows and frozen units (`h_nL_bd`, `h_bad_le`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- Complete single-tree data ready to feed into `class3_finish`. -/
structure Class3Pack {n : ℕ} (G : SimpleGraph (Fin n)) (U₁ T_u L n₁ Zb kB v₀ W_row : ℕ)
    (u : ℕ) (s ρ β ρ₂ X₀ X₁ η : ℝ) (j₀ B_lay : ℕ) (c_row zt : ℝ) (N₁ Δ_sp : ℕ) where
  H : ℕ
  I : ℕ
  mJ : ℕ
  N : ℕ
  b' : ℕ
  T' : ℕ
  q_tip : ℕ
  W : ℕ
  e : ℤ
  b : ℤ
  l : ℤ
  A : Finset (Fin n)
  g_st : Fin n → ℤ
  EA : Multiset (Fin n × Fin n)
  a₀ : Fin n
  S_st : StartT G H N q_tip W e b l A g_st EA a₀
  hs : Shifts W e b
  he_le : e ≤ 18 + 16 * (2 * (20000 + 40000) + 1)
  hb_le : (40000 : ℤ) * b ≤ 2 * W
  X : Type
  fX : Fintype X
  U : USplit G A X
  ln : X → ℕ
  hpos : ∀ x, 0 < ln x
  x₀ : X
  ct_u : X → ℤ
  hx₀ : U.up x₀ = .inl a₀
  hct_u : ∀ x v, x ≠ x₀ → U.up x = .inl v → g_st v = l + ((2 * W + 1) * ct_u x + e + W / 2 + b)
  hcon : ∀ x c, (U.uf ln hpos x₀ ct_u).up x = some (.inl c) → (c < 0 ∨ (H : ℤ) ≤ c) ∧ -(N : ℤ) ≤ c ∧ c ≤ H + N
  hln_sum : ∑ x, ln x = H
  K_rows : ℕ
  v : ℕ
  K_bun : ℕ
  A_ty : Type
  fA : Fintype A_ty
  Ix_n : ℕ
  m' : ℕ
  g_row : ℕ
  c₀ : ℕ
  x_sp : ℕ → ℕ
  ct_sp : ℕ → ℤ
  σ : Fin 24 → Equiv.Perm (Fin v)
  τ : Fin 24 → Equiv.Perm (Fin K_rows)
  φ : A_ty → Ru K_rows v
  nB : ℕ
  hnB : 1 ≤ nB
  ps : Fin nB × Fin 24 → Fin v
  ru : Ru K_rows v ⊕ A_ty → X
  hh : Fin Ix_n → X
  cr : Fin Ix_n → Fin K_rows
  hhIx : Fin Ix_n → Ru K_rows v
  x₁ : X
  y₁ : X
  D : Dsg (U.uf ln hpos x₀ ct_u) (Fin K_rows) (Nk K_rows v lamN aN nB A_ty × Bool) (Fin Ix_n) (Fin K_bun) FkC
  ok : D.Ok (fkb 1000) U₁ c₀ m' ct_sp kB
  net : D.Net σ τ φ ps ru
  hZb : D.Zb = Zb
  hn₁ : D.n₁ = n₁
  hσ : ∀ T : Finset (Fin v × Bool), min T.card Tᶜ.card ≤ 4 *
    ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card +
     (univ.filter fun p : Fin (24 + 0) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card)
  hτ : ∀ S : Finset (Fin K_rows), 2 * S.card ≤ K_rows →
    S.card ≤ (univ.filter fun p : Fin 24 × Fin K_rows => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card
  hφ : Function.Injective φ
  hp_inj : Function.Injective ps
  hhIx_inj : Function.Injective hhIx
  hhh_eq : ∀ i, hh i = ru (.inl (hhIx i)) ∧ cr i = (hhIx i).1
  hhh_ok : ∀ i, D.base (hh i) = some (cr i) ∧ D.zk (hh i) = some i
  hmn : ∀ e k, ¬ D.mn (e, k) →
    (∃ y : A_ty, ∃ j : Fin aN, e = .inr (.inr (.inl (y, j)))) ∨
    (∃ t : Fin nB × Fin 24, ∃ c : Fin K_rows, e = .inr (.inr (.inr (t, c))))
  hKbun_eq : K_bun = ∑ j : Fin mJ, bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j.1
  hx₁ : ¬ D.lg x₁ ∧ (U.uf ln hpos x₀ ct_u).len x₁ = 1 ∧ D.gk U₁ c₀ x₁ ∧
    (U.uf ln hpos x₀ ct_u).up x₁ = some (.inr y₁) ∧ ∀ y, (U.uf ln hpos x₀ ct_u).up y ≠ some (.inr x₁)
  htl_card : ∀ β : Bool, (univ.filter fun x => D.tl x ∧ D.hf x = β).card = K_rows * g_row
  htq_card : ∀ β : Bool, (univ.filter fun x => D.tq x ∧ D.hf x = β).card = K_rows * g_row
  hbase_card : ∀ c, (univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => D.base p.1 = some c).card ≤ W_row
  hsh_spec : ∀ x, ¬ D.lg x →
    (shD (U.C x).length = 0 ∧ ln x = 1 ∧ ((U.C x).length : ℤ) = 1) ∨
    (12 ≤ shD (U.C x).length ∧ 64 * shD (U.C x).length ≤ W ∧ shD (U.C x).length % 8 = 4 ∧
      ln x = 2 ∧ ((U.C x).length : ℤ) = 2 * (2 * shD (U.C x).length + 1))
  hlg_spec : ∀ x, D.lg x → 2 ≤ ln x ∧ (((U.C x).length : ℤ) - ln x) % 2 = 0 ∧ ln x ≤ 3 * T_u + 7
  hneed_j : ∀ j : {x : X // D.lg x},
    |need W (fun p : (U.uf ln hpos x₀ ct_u).P => p.1) (fun x => ((U.C x).length : ℤ))
      (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd (fkb 1000)) j.1| < 7 * (2 * W + 1)
  hneed_c : ∀ c : Fin K_rows,
    |∑ x ∈ univ.filter (fun _ : Fin v × Bool => True),
        need W (fun p : (U.uf ln hpos x₀ ct_u).P => p.1) (fun x => ((U.C x).length : ℤ))
          (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd (fkb 1000)) (ru (.inl (c, x))) +
      ∑ y ∈ univ.filter (fun y : A_ty => (φ y).1 = c),
        need W (fun p : (U.uf ln hpos x₀ ct_u).P => p.1) (fun x => ((U.C x).length : ℤ))
          (fun x => ¬ D.lg x) (fun x => shD (U.C x).length) D.ctr (D.sd (fkb 1000)) (ru (.inr y))| < 3 * (2 * W + 1)
  h_v_lt : v < v₀
  h_v_ge : 1 ≤ v
  h_Krows_ge : 1 ≤ K_rows
  h_Krows_le : (K_rows : ℝ) ≤ (u : ℝ) * b'
  h_mJ_ok : I + 2 * U₁ = H ∧ 1 ≤ mJ ∧ I ≤ 2^(mJ - 1) * (2 * U₁) ∧ 2^mJ * (2 * U₁) ≤ 4 * H
  h_even_ok : B_lay ≤ b' ∧ 2 * b' ≤ T' ∧ T' ≤ 3 * b' ∧ 20 * u * b' + 2 * T' = H
  h_q_ok : 1 ≤ q_tip ∧ 2 * q_tip ≤ H ∧ 20 * (N₁ + 2 * U₁ + 2) ≤ H ∧ 2 * (N₁ + 2 * U₁ + 2) < H
  h_N_le : N ≤ N₁
  h_sp_ok : (1 ≤ c₀ ∧ c₀ + 1 ≤ U₁) ∧
    (∀ i < U₁, (ct_sp i - x_sp i).natAbs + (2 * i + 2) = H) ∧
    (∀ i < U₁, (10^60 * (3 * U₁ + 1) + U₁ + 10) ≤ x_sp i ∧ x_sp i + (10^60 * (3 * U₁ + 1) + U₁ + 10) + 1 ≤ H) ∧
    (∀ i < U₁, ∀ j < U₁, i < j → x_sp i + 2 ≤ x_sp j ∨ x_sp j + 2 ≤ x_sp i) ∧
    ((∀ i < U₁, 2 * x_sp i + 2 ≤ H) ∨ ∀ i < U₁, H + 2 ≤ 2 * x_sp i) ∧
    (U₁ < H - q_tip ∧ (H - q_tip) + U₁ < H) ∧
    (∀ i, fok U₁ c₀ (.g i none) → H - q_tip ≠ x_sp i ∧ H - q_tip ≠ H - x_sp i ∧ H - q_tip ≠ H - 1 - x_sp i) ∧
    (∀ i < U₁, x_sp i ≤ N₁ + 2 * U₁ + 2 ∨ (H ≤ x_sp i + (N₁ + 2 * U₁ + 2) ∧ x_sp i ≤ H))
  h_x0_len : 1 < ln x₀
  h_G0_le : ((univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => (D.lay (fkb 1000) U₁ c₀ m').st p = .g).card : ℝ) ≤ 2 * β * H
  h_m_lo : β / 5 * H ≤ m'
  h_m_hi : (m' : ℝ) ≤ β / 4 * H
  h_Ix_eq : Ix_n = ⌊(1 / 10^28 * s - ρ₂) * (20 * u * b')⌋₊
  h_Ix_lo : 1 / 10^28 * s * H ≤ Ix_n + ρ * H / 24
  h_Ix_hi : (Ix_n : ℝ) ≤ 1 / 10^28 * s * H + ρ * H / 48
  h_An_lo : (2 / 10^28 * s - β / 100) * (20 * u * b') ≤ (2 * Ix_n : ℕ)
  h_An_hi : ((2 * Ix_n : ℕ) : ℝ) + ρ₂ * (20 * u * b') ≤ 2 / 10^28 * s * (20 * u * b')
  h_g_big : 2 * (K_rows : ℝ) ≤ 28 * (L : ℝ) * (2 * Ix_n : ℕ) * 10^14
  h_g_row_def : ∃ θ : ℝ, 1 / (2 * 10^14) ≤ θ ∧ θ ≤ 1 / 10^14 ∧
    ((2 * (K_rows * g_row) : ℕ) : ℝ) * θ = 28 * (L : ℝ) * (2 * Ix_n : ℕ)
  h_rest_hi : (2 * m' + (univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => (D.lay (fkb 1000) U₁ c₀ m').st p = .g).card +
      (univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => (D.lay (fkb 1000) U₁ c₀ m').st p = .z).card +
      (univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => ∃ r i σ, (D.lay (fkb 1000) U₁ c₀ m').st p = .b r i σ).card : ℝ) ≤ 4 * β * H
  h_fz_card : 2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 8 * Fintype.card {p : (U.uf ln hpos x₀ ct_u).P // D.fz p.1} + 100 ≤ b'
  h_y2_le : ((5 * Fintype.card {p : (U.uf ln hpos x₀ ct_u).P // D.fz p.1} : ℕ) : ℝ) ≤ η * b'
  h_S0_le : ((univ.filter fun p : (U.uf ln hpos x₀ ct_u).P => (D.lay (fkb 1000) U₁ c₀ m').st p = .z).card : ℝ) ≤ β / 10 * H
  h_nL_bd : ∃ nL dm : ℕ,
    (∀ Q : Finset (U.uf ln hpos x₀ ct_u).P,
      (∀ p ∈ Q, (∃ c, (D.lay (fkb 1000) U₁ c₀ m').st p = .m c) ∧
        ∃ i : {p : (U.uf ln hpos x₀ ct_u).P // D.fz p.1}, (U.uf ln hpos x₀ ct_u).Nbr i.1 p) → Q.card ≤ nL) ∧
    (∀ i : {p : (U.uf ln hpos x₀ ct_u).P // D.fz p.1},
      (univ.filter fun p => (∃ c, (D.lay (fkb 1000) U₁ c₀ m').st p = .m c) ∧
        (U.uf ln hpos x₀ ct_u).Nbr i.1 p).card ≤ dm) ∧
    2 * (nL : ℝ) ≤ (ρ₂ / 10^9) * b' ∧ 4 * c_row^2 * dm ≤ zt * b'
  h_bad_le : ((univ.filter fun x : X => D.base x ≠ none ∧ ∃ y, (U.uf ln hpos x₀ ct_u).up x = some (.inr y) ∧ D.base y = none).card : ℝ) ≤ 0.01 * β * H
  h_V1_le : (((univ.filter fun x : X => D.lg x ∧ D.base x ≠ none).card * Zb : ℕ) : ℝ) ≤ 2 / 10^4 * (20 * u * b')
  h_e_W : 2 * e < 2 * W + 1 ∧ 100 * (((W / 200 : ℕ) : ℤ) + 8 * (4 * (e + 12 + 2 * b) + 8)) ≤ W
  h_net_cap : 2 * (7 * (2 * W + 1) + (2 * e + 8 * (3 * T_u + 7))) + (2 * (W / 200 : ℕ) : ℤ) * 2 ≤ (2 * (W / 200 : ℕ) : ℤ) * lamN ∧
    (3 * (2 * W + 1) + 4 * (v₀ : ℤ) * (2 * e + 8 * (3 * T_u + 7))) ≤ (2 * (W / 200 : ℕ) : ℤ) * nB ∧
    (7 * (2 * W + 1) + (2 * e + 8 * (3 * T_u + 7))) ≤ (2 * (W / 200 : ℕ) : ℤ) * aN

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Construct `Class3Pack` for a single tree from the constants chosen in `LongChains/Class3`. -/
theorem class3_layout {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {U₁ T_u L n₁ Zb C₀ W₀ Δ_sp R_fk N₁ kB u J M_cut v₀ W_row j₀ B_lay B_dm : ℕ}
    {c_sp ε s ρ β ρ₂ X₀ X₁ η δ_J β_cut η_st c_row zt δ_dm : ℝ}
    {f_st W Q : ℕ} {E e b : ℤ} {Y_sp : Finset (Fin n)}
    (hU₁ : 2 ≤ U₁) (hL : L = 108000 * 1022) (hn₁ : n₁ = 500 + 14 + 14 * L) (hZb : Zb = ZbC U₁)
    (hTu : T_u = 10^5 * Zb + 2 * n₁ + 10^12 + (fkb 1000).n + 2 * U₁ + 2000)
    (hunits : ∀ W' ≥ W₀, ∀ {z : Fin n} (R : Prune.Rooted G z) {A : Finset (Fin n)} (Φ : Finset (Fin n)), z ∈ A →
      ∃ (X : Type) (_ : Fintype X) (U : USplit G A X),
        (∀ x, (U.C x).length = 1 ∨ (∃ d, 12 ≤ d ∧ 64 * d ≤ W' ∧ d % 8 = 4 ∧ (U.C x).length = 2 * (2 * d + 1)) ∨
          (T_u * (2 * W' + 1) ≤ (U.C x).length ∧ (U.C x).length ≤ 3 * (T_u * (2 * W' + 1)))) ∧
        (∀ x, (U.C x).length ≠ 1 → ∃ y, U.up y = .inr x ∧ ∀ y', U.up y' = .inr x → y' = y) ∧
        (∀ v ∈ Φ, v ∉ A → ∃ x, U.C x = [v]) ∧
        (univ.filter fun x => (U.C x).length < T_u * (2 * W' + 1)).card ≤ C₀ * (brk R A Φ).card ∧
        (∀ x u, u ∈ U.C x → u ≠ U.e x false → u ≠ U.e x true → ∀ w ∉ A, G.Adj u w → w ∈ U.C x) ∧
        ∀ w : ℕ → Fin n, w 0 ∉ A → R.p (w 0) ∈ A →
          (∀ k ≤ T_u * (2 * W' + 1), w (k + 1) ∉ A ∧ w (k + 1) ∉ brk R A Φ ∧ R.p (w (k + 1)) = w k) →
          ∃ x, U.up x = .inl (R.p (w 0)) ∧ U.e x false = w 0 ∧ T_u * (2 * W' + 1) ≤ (U.C x).length)
    (hΔ_sp : 2 ≤ Δ_sp) (hR_fk : 140 ≤ R_fk) (hc_sp : 0 < c_sp)
    (hY_card : c_sp * m G ≤ (Y_sp.card : ℝ))
    (hY_deg : ∀ v ∈ Y_sp, G.degree v ≠ 2)
    (hY_sep : ∀ v ∈ Y_sp, ∀ w ∈ Y_sp, w ≠ v → w ∉ ball G R_fk {v})
    (hY_fk : ∀ v ∈ Y_sp, ∃ fk : ForkAt G v,
      (∀ x, G.degree (fk.fn x) ≤ Δ_sp) ∧ ∀ x w, G.Adj (fk.fn x) w → G.degree w ≤ Δ_sp)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_bd : ε ≤ 1 / (10^6 * (max C₀ (200 * T_u) : ℝ) * T_u))
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hs_εc : s ≤ ε * c_sp) (hs_ε : s ≤ ε) (hs_c : s ≤ c_sp)
    (hs_bd : s ≤ 1 / (10^6 * (Δ_sp : ℝ)^2 * (max C₀ (200 * T_u) : ℝ) * T_u))
    (hkB : kB = max 1 Δ_sp)
    (hu : 0 < u) (hρ : 0 < ρ) (hβ : 0 < β) (hρ₂ : 0 < ρ₂) (hη : 0 < η)
    (hsβ : β ≤ s / 10^30) (hρ₂β : ρ₂ ≤ β / 1000) (hbu : 3 ≤ β * u)
    (hρ₂_sq : ρ₂ ≤ (β * s)^2 / 10^66) (hβρ : β ≤ ρ / 1000) (hρ₂1 : ρ₂ ≤ 1 / 10^66)
    (hX0 : 0 < X₀) (hX1 : X₀ < X₁) (hu1 : 2 * X₁ + 3 ≤ ρ₂ / 48 * (20 * u))
    (hJ2 : 2 ≤ J)
    (hδJ0 : 0 < δ_J) (hδJ_bd : δ_J ≤ min (ε / 1000) (min (β / (10^10 * (Δ_sp : ℝ)^2 * (max C₀ (200 * T_u) : ℝ) * T_u))
      (min (min η 1 / (10^6 * u)) (ρ₂ / (10^14 * u)))))
    (htail : (tailMass G ∅ J : ℝ) ≤ δ_J * m G)
    (hβcut0 : 0 < β_cut) (hβcut_bd : β_cut ≤ min (ε / (1000 * (J + 1 : ℝ)))
      (min (β / (10^10 * (Δ_sp : ℝ)^2 * (max C₀ (200 * T_u) : ℝ) * T_u * (J + 1 : ℝ)))
        (min (min η 1 / (10^6 * u * (J + 1 : ℝ))) (ρ₂ / (10^14 * u * (J + 1 : ℝ))))))
    (hcut : ∀ {ι : Type} [Fintype ι] (par : ι → Option ι) (rk : ι → ℕ),
      (∀ i j, par i = some j → rk j < rk i) → ∀ X₀ : Finset ι,
      ∃ X, X₀ ⊆ X ∧ (X.card : ℝ) ≤ 2 * X₀.card + β_cut * Fintype.card ι + 1 ∧
        (∀ i ∉ X, ∀ j ∈ X, ∀ j' ∈ X, (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j') ∧
        ∃ pc : ι → Option ι, (∀ i ∉ X, ∀ j ∉ X, par i = some j → pc i = pc j) ∧
          ∀ p, (univ.filter fun i => i ∉ X ∧ pc i = p).card ≤ M_cut)
    (hηst : η_st = β_cut)
    (hv0_1 : 1000000 ≤ v₀)
    (hv0_2 : 10^20 / s ≤ (v₀ : ℝ))
    (hv0_3 : 10 * M_cut * (M_cut + 1)^4 + 10 ≤ v₀)
    (hv0_4 : 10^4 * (M_cut * (M_cut + 1)^4 + 1 : ℝ) / s ≤ (v₀ : ℝ))
    (hv0_5 : 10^10 * (T_u : ℝ) * (M_cut * 2 * (M_cut + 1)^4 + nBN) / β ≤ (v₀ : ℝ))
    (hWrow : W_row = max (3 * Fintype.card (fkb 1000).J) (2 * v₀ * (3 * T_u + 8)))
    (hδdm0 : 0 < δ_dm) (hδdm1 : δ_dm ≤ β_cut) (hδdm_zt : δ_dm ≤ zt / (1000 * (u : ℝ) * c_row^2))
    (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ max (B_dm : ℝ) (δ_dm * m G))
    (hc_pos : 0 < c_row) (hzt_pos : 0 < zt)
    (hSc : Scaled G f_st ε W Q E)
    (hsh : Shifts W e b)
    (he_le : e ≤ 18 + 16 * (2 * (20000 + 40000) + 1))
    (hb_le : (40000 : ℤ) * b ≤ 2 * W)
    (hSt : StartG G U₁ (10^60 * (3 * U₁ + 1) + U₁ + 10) N₁ ((T_u + 2) * (2 * W + 1)) Q ⌊η_st * m G⌋₊ W e b)
    (hn2 : 2 ≤ n)
    (hQ_big : max (4 * N₁ + 100) (max (2 * ((20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100)))
      (max (6 * (N₁ + 2 * U₁ + 2) + 2 * (10^60 * (3 * U₁ + 1) + U₁ + 10) + 101)
        (max (40 * (N₁ + 2 * U₁ + 2) + 100)
          (max ⌈10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂)⌉₊
            ⌈10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * (max C₀ (200 * T_u) : ℝ) * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
              (N₁ + U₁ + Δ_sp + B_dm + (max C₀ (200 * T_u)) + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm)⌉₊)))) ≤ Q)
    (hW_big : max W₀ (max (10^11) (10^9 * v₀ * T_u)) ≤ W) :
    Nonempty (Class3Pack G U₁ T_u L n₁ Zb kB v₀ W_row u s ρ β ρ₂ X₀ X₁ η j₀ B_lay c_row zt N₁ Δ_sp) := by
  let K := fkb 1000
  have hK : K.Ok 1200 := fkb_ok (by norm_num)
  let C₀' : ℕ := max C₀ (200 * T_u)
  have hC₀'_pos : (0 : ℝ) < C₀' := by exact_mod_cast (show 0 < C₀' by omega)
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  have hTu_12 : 10^12 ≤ T_u := by omega
  have hZb_ge : 4 ≤ Zb ∧ U₁ + 12 ≤ 8 * Zb ∧ 2 + 576 * lamN + 2 * aN + 6 < Zb ∧ U₁ + 2 + 2 * aN + U₁ + 2 < Zb :=
    hZb ▸ ZbC_ge U₁
  have hW_11 : 10^11 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW_big)
  have hW_vT : 10^9 * v₀ * T_u ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans hW_big)
  have hΔ1 : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
  have hC1 : (1 : ℝ) ≤ C₀' := by exact_mod_cast (show 1 ≤ C₀' by omega)
  have hε_bd' : ε ≤ 1 / (10^6 * (C₀' : ℝ) * T_u) := by
    simpa only [C₀', Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hε_bd
  have hs_bd' : s ≤ 1 / (10^6 * (Δ_sp : ℝ)^2 * (C₀' : ℝ) * T_u) := by
    simpa only [C₀', Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hs_bd
  have hβ1 : β ≤ 1 := by linarith
  have hρ₂_le1 : ρ₂ ≤ 1 := by linarith
  have hzt1_pos : 0 < min zt 1 := lt_min hzt_pos one_pos
  have hη1_pos : 0 < min η 1 := lt_min hη one_pos
  have hδdm_le1 : δ_dm ≤ 1 := by
    have h1 : β_cut ≤ ε / (1000 * (J + 1 : ℝ)) := hβcut_bd.trans (min_le_left _ _)
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) J; linarith only [this]
    have h2 : ε / (1000 * (J + 1 : ℝ)) ≤ 1 := (div_le_one (by linarith only [hJ1])).2 (by linarith only [hε1, hJ1])
    linarith only [hδdm1, h1, h2]
  have hQ1 : 4 * N₁ + 100 ≤ Q := (le_max_left _ _).trans hQ_big
  have hQ5 : 10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂) ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big))))))
  -- Steps 1-14: run `build_row_pack`
  obtain ⟨rp⟩ : Nonempty (RowPack G U₁ T_u L n₁ Zb kB v₀ u ε s ρ β ρ₂ X₀ X₁ η j₀ B_lay N₁ Δ_sp M_cut J β_cut c_row zt δ_J δ_dm W Q E e b) :=
    build_row_pack hG hU₁ hL hn₁ hTu hunits hΔ_sp hR_fk hc_sp hY_card hY_deg hY_sep hY_fk
      hε0 hε1 hε_bd hs0 hs1 hs_εc hs_ε hs_c hs_bd hu hβ hρ₂ hη hsβ hρ₂_sq hρ₂1
      hX0 hX1 hu1 hJ2 hδJ0 hδJ_bd htail hβcut0 hβcut_bd hcut hηst hv0_1 hv0_3 hv0_4 hv0_5
      hδdm0 hδdm1 hdeg hzt_pos hc_pos hSc hsh hSt hn2 hQ_big hW_big
  have hZb_eq : Zb = ZbC U₁ := hZb
  clear hZb
  letI : Fintype rp.X := rp.fX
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
  have hQ9H : (Q : ℝ) ≤ 9 * rp.H := by
    have hord : (n : ℝ) = (2 * W + 1) * Q + E := by exact_mod_cast hSc.order
    have herr := abs_le.1 (by exact_mod_cast hSc.err : |(E : ℝ)| ≤ 2 * W + 1)
    have hWpos : (0 : ℝ) < 2 * W + 1 := by
      have := Nat.cast_nonneg (α := ℝ) W; linarith only [this]
    have hml : meanLength G * m G = (n : ℝ) - 1 := by
      unfold meanLength
      by_cases hm0 : m G = 0
      · exfalso
        have hup := hSc.up
        simp [meanLength, hm0] at hup
        linarith only [hup, hWpos]
      · have hmR : (m G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0
        field_simp
    have h1 := mul_le_mul_of_nonneg_right hSc.lo (Nat.cast_nonneg (α := ℝ) (m G))
    rw [mul_assoc, hml] at h1
    have hQ100 : (100 : ℝ) ≤ Q := by exact_mod_cast (show 100 ≤ Q by omega)
    have h2 : (2 * W + 1 : ℝ) * (0.9 * Q) ≤ (n : ℝ) - 1 := by
      have ha : (2 * W + 1 : ℝ) * (0.9 * Q) ≤ (2 * W + 1 : ℝ) * (Q - 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hQ100]) hWpos.le
      linarith only [ha, hord, herr.1, hWpos]
    have h3 : ε * (0.9 * Q) ≤ 2 * (m G : ℝ) := by
      have h4 : (2 * W + 1 : ℝ) * (ε * (0.9 * Q)) ≤ (2 * W + 1 : ℝ) * (2 * m G) := by
        have hm := mul_le_mul_of_nonneg_left h2 hε0.le
        linarith only [h1, hm]
      exact le_of_mul_le_mul_left h4 hWpos
    have h5 : 0.9 * ε * Q ≤ 8 * ε * rp.H := by linarith only [h3, rp.h_m_bd.2]
    have h6 : 0.9 * (Q : ℝ) ≤ 8 * rp.H := by
      have h5' : ε * (0.9 * Q) ≤ ε * (8 * rp.H) := by linarith only [h5]
      exact le_of_mul_le_mul_left h5' hε0
    linarith only [h6, hHR_pos]
  have hQ_small_C : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 ≤
      (1 / 10^11 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H := by
    have hQ6_nat : ⌈10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
        (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm)⌉₊ ≤ Q := by
      have hraw := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big))))
      simpa only [C₀', Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hraw
    have hQ6 : 10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
        (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) ≤ Q :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hQ6_nat)
    have hden_pos : (0 : ℝ) < ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hε0 hβ) hρ₂) hs0) hη1_pos) hzt1_pos) hδdm0
    have hQ6' := (div_le_iff₀ hden_pos).1 hQ6
    have h3 : (10^14 : ℝ) * ((u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') *
        ((M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ)) ≤
        9 * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) * rp.H := by
      have hQmul := mul_le_mul_of_nonneg_left hQ9H hden_pos.le
      linarith only [hQ6', hQmul]
    have hD_pos : (0 : ℝ) < (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' := by
      have huP : (0 : ℝ) < u := by exact_mod_cast hu
      have hTP : (0 : ℝ) < T_u := hTu_pos
      have hvP : (0 : ℝ) < v₀ := by exact_mod_cast (show 0 < v₀ by omega)
      have hΔP : (0 : ℝ) < Δ_sp := by exact_mod_cast (show 0 < Δ_sp by omega)
      exact mul_pos (mul_pos (mul_pos huP (add_pos_of_pos_of_nonneg (mul_pos hTP hvP) (sq_nonneg c_row))) (pow_pos hΔP 2)) hC₀'_pos
    have h4 : (9 : ℝ) / 10^14 ≤ 1 / 10^11 := by norm_num
    calc _ ≤ 9 * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) * rp.H / (10^14 * (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) := by
          rw [le_div_iff₀ (mul_pos (by norm_num) hD_pos)]
          linarith only [h3]
      _ = (9 / 10^14) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (1 / 10^11) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (div_nonneg hden_pos.le hD_pos.le) hHR_pos.le)
      _ = (1 / 10^11) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hQ5_H : 10^9 * (u : ℝ) * T_u * v₀ / (β * ρ₂) ≤ rp.H := by
    have hbr_pos : 0 < β * ρ₂ := mul_pos hβ hρ₂
    have h5 := (div_le_iff₀ hbr_pos).1 hQ5
    rw [div_le_iff₀ hbr_pos]
    have hQmul := mul_le_mul_of_nonneg_left hQ9H hbr_pos.le
    have hnn : (0 : ℝ) ≤ (u : ℝ) * T_u * v₀ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith only [h5, hQmul, hnn]
  have sz2 : (2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 100 : ℝ) ≤ 0.1 * rp.b' := by
    have h1 : (2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 100 : ℝ) ≤ 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := by
      have ha : (2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 100 : ℝ) ≤ 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
        have hsum_nn : (0 : ℝ) ≤ N₁ + Δ_sp + B_dm + C₀' :=
          add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        linarith only [hsum_nn]
      have h40_nn : (0 : ℝ) ≤ 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) :=
        mul_nonneg (by norm_num) (by
          have h0 : (0 : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 :=
            add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
          exact h0)
      have hJ1_ge : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) J]
      have hM1_ge : (1 : ℝ) ≤ (M_cut : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hb : 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) ≤ 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) :=
        le_mul_of_one_le_right h40_nn hJ1_ge
      have hc : 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) ≤
          40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) * ((M_cut : ℝ) + 1)^5 :=
        le_mul_of_one_le_right (mul_nonneg h40_nn (by linarith only [hJ1_ge])) (one_le_pow₀ hM1_ge (n := 5))
      exact (ha.trans hb).trans hc
    have h2 : 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 ≤ 0.1 * rp.b' := by
      have h3 := mul_le_mul_of_nonneg_left hQ_small_C (by norm_num : (0 : ℝ) ≤ 40)
      have h4 : ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hε1 hβ.le hβ1) hρ₂.le hρ₂_le1) hs0.le hs1) hη1_pos.le (min_le_right _ _)) hzt1_pos.le (min_le_right _ _)) hδdm0.le hδdm_le1
      have h5 : (1 : ℝ) ≤ (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ T_u by omega) : (1 : ℝ) ≤ T_u) (by exact_mod_cast (show 1 ≤ v₀ by omega) : (1 : ℝ) ≤ v₀); linarith only [this, sq_nonneg c_row])
          (one_le_pow₀ hΔ1 (n := 2))) hC1
      have h6 : (rp.H : ℝ) ≤ 26 * u * rp.b' := by exact_mod_cast hHb'_hi
      have h7 : (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') ≤ 1 / u := by
        have hden : (u : ℝ) ≤ (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' := by
          have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) u) h5
          exact this.trans_eq (by ring)
        exact div_le_div₀ one_pos.le h4 (by exact_mod_cast hu) hden
      have h8 : (40 / 10^11 : ℝ) * (1 / u) * rp.H ≤ 0.1 * rp.b' := by
        have huR : (0 : ℝ) < u := by exact_mod_cast hu
        have hHu : (1 / u : ℝ) * rp.H ≤ 26 * rp.b' := by
          rw [one_div_mul_eq_div, div_le_iff₀ huR]; linarith only [h6]
        have hmul := mul_le_mul_of_nonneg_left hHu (by norm_num : (0 : ℝ) ≤ 40 / 10^11)
        calc (40 / 10^11 : ℝ) * (1 / u) * rp.H = (40 / 10^11 : ℝ) * ((1 / u) * rp.H) := by ring
          _ ≤ (40 / 10^11 : ℝ) * (26 * rp.b') := hmul
          _ ≤ 0.1 * rp.b' := by linarith only [Nat.cast_nonneg (α := ℝ) rp.b']
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 40 / 10^11)) hHR_pos.le
      calc 40 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5
          = 40 * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5) := by ring
        _ ≤ 40 * ((1 / 10^11 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H) := h3
        _ = (40 / 10^11 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * rp.H := by ring
        _ ≤ (40 / 10^11 : ℝ) * (1 / u) * rp.H := h3'
        _ ≤ 0.1 * rp.b' := h8
    exact h1.trans h2
  have sz3 : (4 * U₁ + 4 : ℝ) ≤ 0.001 * β * rp.H := by
      have ha : (4 * U₁ + 4 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := by
        have hsum_nn : (0 : ℝ) ≤ N₁ + Δ_sp + B_dm + C₀' :=
          add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        have h1 : (4 * U₁ + 4 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
          linarith only [hsum_nn]
        have h4_nn : (0 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) :=
          mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num))
        have hJ1_ge : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) J]
        have hM1_ge : (1 : ℝ) ≤ (M_cut : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        have h2 : 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) :=
          le_mul_of_one_le_right h4_nn hJ1_ge
        have h3 : 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) ≤
            4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * ((J : ℝ) + 1) * ((M_cut : ℝ) + 1)^5 :=
          le_mul_of_one_le_right (mul_nonneg h4_nn (by linarith only [hJ1_ge])) (one_le_pow₀ hM1_ge (n := 5))
        exact (h1.trans h2).trans h3
      have hb : ε * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hε1 hρ₂.le hρ₂_le1) hs0.le hs1) hη1_pos.le (min_le_right _ _)) hzt1_pos.le (min_le_right _ _)) hδdm0.le hδdm_le1
      have hc : (1 : ℝ) ≤ (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu)
          (by have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ T_u by omega) : (1 : ℝ) ≤ T_u) (by exact_mod_cast (show 1 ≤ v₀ by omega) : (1 : ℝ) ≤ v₀); linarith only [this, sq_nonneg c_row]))
          (one_le_pow₀ hΔ1 (n := 2))) hC1
      have hd : (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') ≤ β := by
        have hnum : ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ β := by
          have := mul_le_mul_of_nonneg_left hb hβ.le
          linarith only [this]
        exact (div_le_self hβ.le hc).trans' (div_le_div_of_nonneg_right hnum (by linarith only [hc]))
      have h4 := mul_le_mul_of_nonneg_left hQ_small_C (by norm_num : (0 : ℝ) ≤ 4)
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4 / 10^11)) hHR_pos.le
      calc (4 * U₁ + 4 : ℝ)
          ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := ha
        _ = 4 * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5) := by ring
        _ ≤ 4 * ((1 / 10^11 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H) := h4
        _ = (4 / 10^11 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * rp.H := by ring
        _ ≤ (4 / 10^11 : ℝ) * β * rp.H := h5
        _ ≤ 0.001 * β * rp.H := by linarith only [mul_nonneg hβ.le hHR_pos.le]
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
  have hx₁_ex : ∃ x₁ y₁ : rp.X, (U.C x₁).length = 1 ∧ (∀ y, U.up y ≠ .inr x₁) ∧
      U.up x₁ = .inr y₁ ∧ y₁ ∉ rp.X_excl ∧ x₁ ∉ rp.X_excl ∧ rp.base x₁ = none := by
    have hsum := rp.hV_sum 3 ⟨rp.K_rows, by have := rp.hK_split; have := rp.h_Kgr_ge; omega⟩ false
    have hV3_pos : 0 < rp.V 3 := by
      have h1 := rp.h_V3_ge
      have hKt : (0 : ℝ) < rp.K_tot := by exact_mod_cast (show 0 < rp.K_tot by have := rp.hK_split; have := rp.h_Krows_ge; omega)
      exact_mod_cast (div_pos (mul_pos (div_pos hε0 (by norm_num)) hHR_pos) hKt).trans_le h1
    have hne : (univ.filter fun x : rp.X => rp.base_all x = some ⟨rp.K_rows, by have := rp.hK_split; have := rp.h_Kgr_ge; omega⟩ ∧ rp.hf x = false ∧
        (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ rp.X_excl)).Nonempty := by
      refine card_pos.1 ?_
      have heq : (univ.filter fun x : rp.X => rp.base_all x = some ⟨rp.K_rows, by have := rp.hK_split; have := rp.h_Kgr_ge; omega⟩ ∧ rp.hf x = false ∧
          (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ rp.X_excl)).card = rp.V 3 := by
        rw [← hsum]
        have h1 : (univ.filter fun x : rp.X => rp.base_all x = some ⟨rp.K_rows, by have := rp.hK_split; have := rp.h_Kgr_ge; omega⟩ ∧ rp.hf x = false ∧
            (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ rp.X_excl)) =
            (univ.filter fun x : rp.X => rp.base_all x = some ⟨rp.K_rows, by have := rp.hK_split; have := rp.h_Kgr_ge; omega⟩ ∧ rp.hf x = false).filter
              (fun x => (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ rp.X_excl)) := by
          ext x; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
        rw [h1, sum_boole, Nat.cast_id]
      omega
    obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨hba, -, hlen, hnoki, y₁, hup, hy₁E⟩ := (mem_filter.1 hx₁).2
    have hx₁E : x₁ ∉ rp.X_excl := fun h => by have := rp.hbase_all_excl x₁ h; rw [hba] at this; cases this
    exact ⟨x₁, y₁, hlen, hnoki, hup, hy₁E, hx₁E, by rw [rp.hbase_def, hba]; simp⟩
  obtain ⟨x₁, y₁, hx₁_len, hx₁_nk, hx₁_up, hy₁_nE, hx₁_nE, hx₁_b⟩ := hx₁_ex
  have hXcut_le_sum : (rp.X_cut.card : ℝ) ≤ (J + 1 : ℝ) * rp.X_cut.card + 2 * tailMass G ∅ J := by
    have h1 := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) rp.X_cut.card) (by exact_mod_cast (show 1 ≤ J + 1 by omega) : (1 : ℝ) ≤ J + 1)
    linarith only [h1, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (α := ℝ) (tailMass G ∅ J))]

  have hXcut_bd := rp.h_Xcut_bd
  let ru : UnitRows G (fkb 1000) (k3 j₀ ρ₂) U₁ T_u u v₀ Δ_sp ε β ρ₂ X₀ X₁ η B_lay N₁ W e b :=
    { H := rp.H, I := rp.I, mJ := rp.mJ, N := rp.N, b' := rp.b', T' := rp.T', q_tip := rp.q_tip, l := rp.l, A := rp.A,
      g_st := rp.g_st, EA := rp.EA, a₀ := rp.a₀, S_st := rp.S_st, X := rp.X, fX := rp.fX, U := rp.U, x₀ := rp.x₀, ct_u := rp.ct_u,
      hx₀ := rp.hx₀, hx₀_lg := rp.hx₀_lg, hct_u := rp.hct_u, hct_bd := rp.hct_bd, h_len_cls := rp.h_len_cls, h_one_kid := rp.h_one_kid,
      c₀ := rp.c₀, x_sp := rp.x_sp, ct_sp := rp.ct_sp, su := rp.su, hsu_len := rp.hsu_len, hsu_inj := rp.hsu_inj, hsu_up := rp.hsu_up,
      hsu_ct := rp.hsu_ct, hsu_ne_x₀ := rp.hsu_ne_x₀, X_cut := rp.X_cut, hx₀_cut := rp.hx₀_cut, hsu_cut := rp.hsu_cut,
      hcon_cut := fun x a h h1 => absurd (rp.hcon_cut x a h) h1, hsm_cut := rp.hsm_cut, htight_cut := rp.htight_cut,
      K_bun := rp.K_bun, hKbun_eq := rp.hKbun_eq, cu := rp.cu, F_all := rp.F_all, N_all := rp.N_all, X_excl := rp.X_excl,
      hF_def := rp.hF_def, hN_F := fun y hy => ((rp.hN_def y).1 hy).1, hN_nb := fun y h1 x h2 h3 => (rp.hN_def y).2 ⟨h1, x, h2, h3⟩,
      hXexcl_def := rp.hXexcl_def, hcu_len := rp.hcu_len, hcu_inj := rp.hcu_inj, hcu_not_cut := rp.hcu_not_cut, hcu_not_inl := rp.hcu_not_inl,
      hN_not_cut := rp.hN_not_cut, hN_deg := fun y hy h1 => (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩).trans ((rp.U.parent_deg y).trans (rp.hN_deg y hy h1)), hcu_be := rp.hcu_be, hcu_bu := rp.hcu_bu,
      K_tot := rp.K_tot, K_gr := rp.K_gr, K_rows := rp.K_rows, v := rp.v, V := rp.V, base_all := rp.base_all, hf := rp.hf, base := rp.base,
      hK_split := rp.hK_split, hKgr_hi := rp.hKgr_hi, hbase_all_excl := rp.hbase_all_excl, hbase_all_eq := rp.hbase_all_eq,
      hbase_def := rp.hbase_def, hV0_eq := rp.hV0_eq,
      Tc := fun x => (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ rp.X_excl),
      hTc := fun x h => ⟨h.1, fun y hy => absurd hy (h.2.1 y)⟩, hV_sum := fun j c β' => by convert rp.hV_sum j c β',
      x₁ := x₁, y₁ := y₁, hx₁ := ⟨hx₁_len, hx₁_nk, hx₁_up, fun h => hx₁_nE (by rw [rp.hXexcl_def]; exact mem_union_left _ h),
        fun h => hx₁_nE (by rw [rp.hXexcl_def]; exact mem_union_right _ (mem_union_left _ h)), hx₁_b⟩,
      h_v_lt := rp.h_v_lt, h_v_ge := rp.h_v_ge, h_Krows_ge := rp.h_Krows_ge, h_Krows_le := rp.h_Krows_le, h_Ktot_hi := rp.h_Ktot_hi,
      h_mJ_ok := rp.h_mJ_ok, h_even_ok := rp.h_even_ok, h_q_ok := rp.h_q_ok, h_sp_ok := rp.h_sp_ok, h_row_sh_fit := rp.h_row_sh_fit,
      h_gl_sh_fit := by convert rp.h_gl_sh_fit, h_Aty_fit := rp.h_Aty_fit, h_Kbun_fit := rp.h_Kbun_fit, h_V3_ge := rp.h_V3_ge,
      h_nonrow_lg_pkts := rp.h_nonrow_lg_pkts, h_nonrow_sh_units := rp.h_nonrow_sh_units, h_row_lg_ge := rp.h_row_lg_ge,
      h_cut1 := hXcut_le_sum.trans (hXcut_bd.trans (min_le_left _ _)),
      h_cut2 := hXcut_le_sum.trans (hXcut_bd.trans ((min_le_right _ _).trans (min_le_left _ _))),
      h_cut3 := hXcut_le_sum.trans (hXcut_bd.trans ((min_le_right _ _).trans (min_le_right _ _))),
      h_Kbun_le := rp.h_Kbun_le, h_N_le := rp.h_N_le, sz1 := hQ5_H, sz2 := sz2, sz3 := sz3 }
  have h1T : (1 : ℝ) ≤ 10^6 * (C₀' : ℝ) := by linarith only [hC1]
  have hΔC : (1 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ1 (n := 2)) hC1
  obtain ⟨P, -⟩ := unit_lay ru (L := L) (n₁ := n₁) (Zb := Zb) (kB := kB) (W_row := W_row) (kt := 1) (κ := 1) (s := s) (ρ := ρ) (fkb_ok (by norm_num))
    (by simp only [FkC, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; norm_num)
    hU₁ hL hn₁ hZb_eq hTu hε0
    (hε_bd'.trans (div_le_div_of_nonneg_left one_pos.le hTu_pos (by have := mul_le_mul_of_nonneg_right h1T hTu_pos.le; linarith only [this])))
    le_rfl (by norm_num) le_rfl (by rw [Nat.cast_one, one_mul]; exact hs_ε) hs0 hs1
    (hs_bd'.trans (div_le_div_of_nonneg_left one_pos.le (mul_pos (by norm_num) hTu_pos) (by
      have := mul_le_mul_of_nonneg_right hΔC (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10^6) hTu_pos.le); linarith only [this])))
    (by rw [hkB]; exact le_max_left _ _) (by rw [hkB]; exact le_max_right _ _) hu hρ hβ hρ₂ hsβ hρ₂β hbu hρ₂_sq hβρ hρ₂1 hv0_1 hv0_2
    (by
      have h5 := (div_le_iff₀ hβ).1 hv0_5
      have hT1 : (10 : ℝ)^12 ≤ T_u := by exact_mod_cast (show 10^12 ≤ T_u by omega)
      have hle_n : (nBN : ℝ) ≤ (M_cut * 2 * (M_cut + 1)^4 + nBN : ℝ) :=
        le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 4))
      have ha := mul_le_mul_of_nonneg_left hle_n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10^10) hTu_pos.le)
      have hn : (nBN : ℝ) = 10000 := by norm_num [nBN]
      rw [hn] at ha h5
      linarith only [h5, ha, hT1])
    hWrow hsh he_le hb_le hW_11 hW_vT (Ct := ∅) (empty_subset _) (fun x h => absurd h (not_mem_empty x)) (by rw [card_empty, Nat.cast_zero]; exact mul_nonneg hρ₂.le (Nat.cast_nonneg _))
  let F := U.uf P.ln P.hpos rp.x₀ rp.ct_u
  have hDb : P.D.base = rp.base := P.hDbase
  have hbR_nn : (0 : ℝ) ≤ rp.b' := Nat.cast_nonneg _
  have hcut_base : ∀ x ∈ rp.X_cut, rp.base x = none := fun x hx => by
    rw [rp.hbase_def, rp.hbase_all_excl x (by rw [rp.hXexcl_def]; exact mem_union_left _ hx)]
  have hfzC : ∀ x, P.D.fz x → x ∈ rp.X_cut := fun x h => ((P.hDfz x).1 h).2.1
  have hKbun_le := rp.h_Kbun_le
  have hF_card : rp.F_all.card ≤ 528 * rp.K_bun := by
    have hsub : rp.F_all ⊆ univ.image fun p : Fin rp.K_bun × FkC => rp.cu p.1 p.2 := fun x hx => by
      obtain ⟨r, c, rfl⟩ := (rp.hF_def x).1 hx; exact mem_image.2 ⟨(r, c), mem_univ _, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [FkC, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, mul_comm]))
  have hXcut_le : (rp.X_cut.card : ℝ) ≤ 0.001 * β * rp.H :=
    hXcut_le_sum.trans (hXcut_bd.trans (min_le_left _ _))
  have hXcut_η : (rp.X_cut.card : ℝ) ≤ η * rp.b' / 40 :=
    hXcut_le_sum.trans (hXcut_bd.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hXcut_ρ : (rp.X_cut.card : ℝ) ≤ ρ₂ * rp.b' / 10^10 :=
    hXcut_le_sum.trans (hXcut_bd.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hNall_bd : (rp.N_all.card : ℝ) ≤ 0.001 * β * rp.H := by
    have h1 : rp.N_all.card ≤ Δ_sp * rp.N_all.card := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.cast_le.2 h1).trans rp.h_Nall_kids
  have hρ_sq_le : ρ₂ ≤ β * s / 10^66 := by
    have hβs0 : 0 ≤ β * s := mul_nonneg hβ.le hs0.le
    have hβs1 : β * s ≤ 1 := mul_le_one₀ hβ1 hs0.le hs1
    have hsq : (β * s)^2 ≤ β * s := by
      have := mul_le_mul_of_nonneg_left hβs1 hβs0
      linarith only [this]
    linarith only [hρ₂_sq, div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 10^66)]
  have hFall_bd : (rp.F_all.card : ℝ) ≤ 0.001 * β * rp.H := by
    have h1 : (rp.F_all.card : ℝ) ≤ 528 * rp.K_bun := by exact_mod_cast hF_card
    have h2 : 528 * ρ₂ ≤ 0.001 * β := by
      have ha : ρ₂ ≤ β / 10^66 :=
        hρ_sq_le.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hβ.le hs1) (by norm_num))
      have := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 528)
      linarith only [this, hβ]
    calc _ ≤ 528 * (ρ₂ * rp.H) := h1.trans (mul_le_mul_of_nonneg_left hKbun_le (by norm_num))
      _ = (528 * ρ₂) * rp.H := by ring
      _ ≤ 0.001 * β * rp.H := mul_le_mul_of_nonneg_right h2 hHR_pos.le
  have h_bad_le : ((univ.filter fun x : rp.X => P.D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ P.D.base y = none).card : ℝ) ≤ 0.01 * β * rp.H := by
    have hsub : (univ.filter fun x : rp.X => P.D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ P.D.base y = none) ⊆
        (univ.filter fun x : rp.X => ∃ y ∈ rp.X_cut, U.up x = .inr y) ∪
        ((univ.filter fun x : rp.X => ∃ y ∈ rp.F_all, U.up x = .inr y) ∪
         univ.filter fun x : rp.X => ∃ y ∈ rp.N_all, U.up x = .inr y) := fun x hx => by
      obtain ⟨hbx, y, hup, hby⟩ := (mem_filter.1 hx).2
      have hup' := (U.uf_inr.1 hup).2
      rw [hDb] at hbx
      have hxE : x ∉ rp.X_excl := fun h => hbx (by rw [rp.hbase_def, rp.hbase_all_excl x h])
      have hyE : y ∈ rp.X_excl := Classical.byContradiction fun hnot => by
        have hba := (rp.hbase_all_eq x hxE y hnot hup').1
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hbx
        rw [hDb] at hby
        have hcy := (hbase_of_ba y c).2 (hba.symm.trans ((hbase_of_ba x c).1 hc))
        rw [hcy] at hby; cases hby
      rw [rp.hXexcl_def] at hyE
      rcases mem_union.1 hyE with h1 | h2
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, y, h1, hup'⟩)
      · rcases mem_union.1 h2 with h2 | h3
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, y, h2, hup'⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, h3, hup'⟩))
    have kX := sum_kids_subset U rp.X_cut hJ2
    have kF : (univ.filter fun x : rp.X => ∃ y ∈ rp.F_all, U.up x = .inr y).card ≤ rp.F_all.card + rp.N_all.card := by
      calc _ ≤ (rp.F_all ∪ rp.N_all).card := card_le_card fun x hx => by
            by_cases hxF : x ∈ rp.F_all
            · exact mem_union_left _ hxF
            · obtain ⟨y, hyF, hup'⟩ := (mem_filter.1 hx).2
              exact mem_union_right _ ((rp.hN_def x).2 ⟨hxF, y, hyF, .inr hup'⟩)
        _ ≤ _ := card_union_le _ _
    have kN : (univ.filter fun x : rp.X => ∃ y ∈ rp.N_all, U.up x = .inr y).card ≤ Δ_sp * rp.N_all.card := by
      have hsub' : (univ.filter fun x : rp.X => ∃ y ∈ rp.N_all, U.up x = .inr y) ⊆
          rp.N_all.biUnion fun y => univ.filter fun x => U.up x = .inr y := fun x hx => by
        obtain ⟨y, hy, hup'⟩ := (mem_filter.1 hx).2
        exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hup'⟩⟩
      calc _ ≤ ∑ y ∈ rp.N_all, (univ.filter fun x => U.up x = .inr y).card := (card_le_card hsub').trans card_biUnion_le
        _ ≤ ∑ _y ∈ rp.N_all, Δ_sp := sum_le_sum fun y hy => by
            by_cases h1 : (U.C y).length = 1
            · exact (U.parent_deg y).trans (rp.hN_deg y hy h1)
            · obtain ⟨z, _, hz⟩ := rp.h_one_kid y h1
              exact (card_le_one.2 fun a ha b hb => (hz a (mem_filter.1 ha).2).trans (hz b (mem_filter.1 hb).2).symm).trans (Nat.le_trans (by decide : 1 ≤ 2) hΔ_sp)
        _ = Δ_sp * rp.N_all.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hnat : (univ.filter fun x : rp.X => P.D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ P.D.base y = none).card ≤
        ((J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J) + (rp.F_all.card + rp.N_all.card + Δ_sp * rp.N_all.card) := by
      have u0 := card_union_le (univ.filter fun x : rp.X => ∃ y ∈ rp.X_cut, U.up x = .inr y)
        ((univ.filter fun x : rp.X => ∃ y ∈ rp.F_all, U.up x = .inr y) ∪
         (univ.filter fun x : rp.X => ∃ y ∈ rp.N_all, U.up x = .inr y))
      have u1 := card_union_le (univ.filter fun x : rp.X => ∃ y ∈ rp.F_all, U.up x = .inr y)
        (univ.filter fun x : rp.X => ∃ y ∈ rp.N_all, U.up x = .inr y)
      exact (card_le_card hsub).trans (u0.trans (Nat.add_le_add kX (u1.trans (Nat.add_le_add kF kN))))
    have hR : ((univ.filter fun x : rp.X => P.D.base x ≠ none ∧ ∃ y, F.up x = some (.inr y) ∧ P.D.base y = none).card : ℝ) ≤
        ((J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J : ℝ) + (rp.F_all.card + rp.N_all.card + (Δ_sp * rp.N_all.card : ℕ)) := by
      exact_mod_cast hnat
    linarith [hXcut_bd.trans (min_le_left _ _), hFall_bd, hNall_bd, rp.h_Nall_kids]
  have h_nL_bd : ∃ nL dm : ℕ,
      (∀ Q : Finset F.P,
        (∀ p ∈ Q, (∃ c, (P.D.lay (fkb 1000) U₁ rp.c₀ P.m').st p = .m c) ∧
          ∃ i : {p : F.P // P.D.fz p.1}, F.Nbr i.1 p) → Q.card ≤ nL) ∧
      (∀ i : {p : F.P // P.D.fz p.1},
        (univ.filter fun p => (∃ c, (P.D.lay (fkb 1000) U₁ rp.c₀ P.m').st p = .m c) ∧ F.Nbr i.1 p).card ≤ dm) ∧
      2 * (nL : ℝ) ≤ (ρ₂ / 10^9) * rp.b' ∧ 4 * c_row^2 * dm ≤ zt * rp.b' := by
    let nL : ℕ := 2 * ((J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J)
    let dm : ℕ := ⌊δ_dm * m G⌋₊ + 1
    refine ⟨nL, dm, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      let Q1 := Q.filter fun p => ∃ i : {p : F.P // P.D.fz p.1}, F.Par i.1 p
      let Q2 := Q.filter fun p => ¬ ∃ i : {p : F.P // P.D.fz p.1}, F.Par i.1 p
      have h1 : Q1.card ≤ (J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J := by
        have hinfo : ∀ p ∈ Q1, (∃ y ∈ rp.X_cut, U.up p.1 = .inr y) ∧ p.2.1 = 0 := fun p hp => by
          obtain ⟨⟨c, hm'⟩, -⟩ := hQ p (mem_filter.1 hp).1
          obtain ⟨i, hpar⟩ := (mem_filter.1 hp).2
          rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
          · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h2] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
            have hx : i.1.1 = x := congrArg Sigma.fst h1
            have := hcut_base x (hx ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
          · exact ⟨⟨i.1.1, hfzC _ i.2, (U.uf_inr.1 (by
              rwa [show x = i.1.1 from (congrArg Sigma.fst h1).symm,
                   show y = p.1 from (congrArg Sigma.fst h2).symm] at hup)).2⟩,
              by rw [h2]; exact UF.pk_snd (P.hpos y)⟩
        refine (card_le_card_of_injOn (fun p : F.P => p.1)
          (fun p hp => mem_filter.2 ⟨mem_univ _, (hinfo p hp).1⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            dsimp only at heq
            rw [← UF.pk_self p₁, ← UF.pk_self p₂, (hinfo p₁ (mem_coe.1 hp₁)).2, (hinfo p₂ (mem_coe.1 hp₂)).2, heq])).trans
          (sum_kids_subset U rp.X_cut hJ2)
      have h2 : Q2.card ≤ rp.X_cut.card := by
        have hex : ∀ p ∈ Q2, ∃ y ∈ rp.X_cut, U.up y = .inr p.1 ∧ p = F.lst p.1 := fun p hp => by
          obtain ⟨⟨c, hm'⟩, i, hnb⟩ := hQ p (mem_filter.1 hp).1
          have hno := (mem_filter.1 hp).2
          rcases hnb with hpar | hpar
          · exact absurd ⟨i, hpar⟩ hno
          · rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
            · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h1] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
              have hx : i.1.1 = x := congrArg Sigma.fst h2
              have := hcut_base x (hx ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
            · exact ⟨i.1.1, hfzC _ i.2, (U.uf_inr.1 (by
                have hy : y = i.1.1 := (congrArg Sigma.fst h2).symm
                have hx : x = p.1 := (congrArg Sigma.fst h1).symm
                rwa [hx, hy] at hup)).2, by
                have hx : x = p.1 := (congrArg Sigma.fst h1).symm
                rwa [hx] at h1⟩
        refine card_le_card_of_injOn (fun p => if hp : p ∈ Q2 then (hex p hp).choose else rp.x₀)
          (fun p hp => by dsimp only; rw [dif_pos hp]; exact (hex p hp).choose_spec.1)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            dsimp only at heq; rw [dif_pos (mem_coe.1 hp₁), dif_pos (mem_coe.1 hp₂)] at heq
            have a1 := (hex p₁ (mem_coe.1 hp₁)).choose_spec.2.1
            have a2 := (hex p₂ (mem_coe.1 hp₂)).choose_spec.2.1
            rw [heq] at a1
            have hpe : p₁.1 = p₂.1 := Sum.inr.inj (a1.symm.trans a2)
            rw [(hex p₁ (mem_coe.1 hp₁)).choose_spec.2.2, (hex p₂ (mem_coe.1 hp₂)).choose_spec.2.2, hpe])
      have hsp := filter_card_add_filter_neg_card_eq_card (s := Q) (fun p => ∃ i : {p : F.P // P.D.fz p.1}, F.Par i.1 p)
      change Q1.card + Q2.card = Q.card at hsp
      have hXC : rp.X_cut.card ≤ (J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J :=
        (Nat.le_mul_of_pos_left _ (by omega : 0 < J + 1)).trans (Nat.le_add_right _ _)
      dsimp only [nL]; omega
    · intro i
      let S := univ.filter fun p : F.P => (∃ c, (P.D.lay (fkb 1000) U₁ rp.c₀ P.m').st p = .m c) ∧ F.Nbr i.1 p
      let S1 := S.filter fun p => U.up p.1 = .inr i.1.1
      let S2 := S.filter fun p => U.up p.1 ≠ .inr i.1.1
      have c1 : S1.card ≤ G.degree (U.e i.1.1 true) := by
        refine (card_le_card_of_injOn (fun p : F.P => p.1)
          (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            have h0 : ∀ p ∈ S1, p.2.1 = 0 := fun p hp => by
              obtain ⟨⟨c, hm'⟩, hnb⟩ := (mem_filter.1 (mem_filter.1 hp).1).2
              have hup' := (mem_filter.1 hp).2
              rcases hnb with hpar | hpar
              · rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
                · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h2] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
                  have := hcut_base x ((show i.1.1 = x from congrArg Sigma.fst h1) ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
                · rw [h2]; exact UF.pk_snd (P.hpos y)
              · rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
                · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h1] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
                  have := hcut_base x ((show i.1.1 = x from congrArg Sigma.fst h2) ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
                · exfalso
                  have ha := (U.uf_inr.1 hup).2
                  rw [show x = p.1 from (congrArg Sigma.fst h1).symm, show y = i.1.1 from (congrArg Sigma.fst h2).symm] at ha
                  have := U.dec _ _ ha; have := U.dec _ _ hup'; omega
            dsimp only at heq
            rw [← UF.pk_self p₁, ← UF.pk_self p₂, h0 p₁ (mem_coe.1 hp₁), h0 p₂ (mem_coe.1 hp₂), heq])).trans (U.parent_deg i.1.1)
      have c2 : S2.card ≤ 1 := card_le_one.2 fun p₁ hp₁ p₂ hp₂ => by
        have hinfo : ∀ p ∈ S2, U.up i.1.1 = .inr p.1 ∧ p = F.lst p.1 := fun p hp => by
          obtain ⟨⟨c, hm'⟩, hnb⟩ := (mem_filter.1 (mem_filter.1 hp).1).2
          have hne := (mem_filter.1 hp).2
          rcases hnb with hpar | hpar
          · rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
            · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h2] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
              have := hcut_base x ((show i.1.1 = x from congrArg Sigma.fst h1) ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
            · exact absurd (by have := (U.uf_inr.1 hup).2; rwa [show x = i.1.1 from (congrArg Sigma.fst h1).symm, show y = p.1 from (congrArg Sigma.fst h2).symm] at this) hne
          · rcases hpar with ⟨x, k, hk, h1, h2⟩ | ⟨x, y, hup, h1, h2⟩
            · exfalso; have hbm : P.D.base p.1 = some c := P.ok.lok.base_m hm'; rw [h1] at hbm; rw [hDb] at hbm; change rp.base x = some c at hbm
              have := hcut_base x ((show i.1.1 = x from congrArg Sigma.fst h2) ▸ hfzC _ i.2); rw [this] at hbm; cases hbm
            · exact ⟨by
                have hy : y = i.1.1 := (congrArg Sigma.fst h2).symm
                have hx : x = p.1 := (congrArg Sigma.fst h1).symm
                exact (U.uf_inr.1 (by rwa [hx, hy] at hup)).2, by
                have hx : x = p.1 := (congrArg Sigma.fst h1).symm
                rwa [hx] at h1⟩
        have a1 := hinfo p₁ hp₁; have a2 := hinfo p₂ hp₂
        have hpe : p₁.1 = p₂.1 := Sum.inr.inj (a1.1.symm.trans a2.1)
        rw [a1.2, a2.2, hpe]
      have hsp := filter_card_add_filter_neg_card_eq_card (s := S) (fun p => U.up p.1 = .inr i.1.1)
      change S1.card + S2.card = S.card at hsp
      have hdg : G.degree (U.e i.1.1 true) ≤ ⌊δ_dm * m G⌋₊ := Nat.le_floor (rp.h_max_deg _)
      dsimp only [dm]
      exact hsp.symm.trans_le (Nat.add_le_add (c1.trans hdg) c2)
    · have h1 : (nL : ℝ) = 2 * ((J + 1) * rp.X_cut.card + 2 * tailMass G ∅ J : ℝ) := by dsimp only [nL]; push_cast; ring
      have h2 := hXcut_bd.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc 2 * (nL : ℝ) = 4 * ((J + 1 : ℝ) * rp.X_cut.card + 2 * tailMass G ∅ J) := by rw [h1]; ring
        _ ≤ 4 * (ρ₂ * rp.b' / 10^10) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ (ρ₂ / 10^9) * rp.b' := by linarith only [mul_nonneg hρ₂.le hbR_nn]
    · have hdmR : (dm : ℝ) ≤ δ_dm * m G + 1 := by
        dsimp only [dm]; push_cast; linarith only [Nat.floor_le (mul_nonneg hδdm0.le (Nat.cast_nonneg (α := ℝ) (m G)))]
      have hm_hi : (m G : ℝ) ≤ 4 * rp.H := by
        have h1 := rp.h_m_bd.2
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε1 (by norm_num : (0 : ℝ) ≤ 4)) hHR_pos.le
        linarith only [h1, h2]
      have hHb : (rp.H : ℝ) ≤ 26 * u * rp.b' := by exact_mod_cast hHb'_hi
      have h1 : 4 * c_row^2 * (δ_dm * m G) ≤ 0.5 * zt * rp.b' := by
        have hdz := mul_le_mul_of_nonneg_left hδdm_zt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg c_row))
        have hcne : c_row^2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
        have hune : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hu.ne'
        have heq : 4 * c_row^2 * (zt / (1000 * u * c_row^2)) = 4 * zt / (1000 * u) := by field_simp; ring
        rw [heq] at hdz
        have h2 := mul_le_mul hdz (hm_hi.trans (by linarith only [hHb] : 4 * (rp.H : ℝ) ≤ 104 * u * rp.b'))
          (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hzt_pos.le) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        have heq2 : 4 * zt / (1000 * u) * (104 * u * rp.b') = 0.416 * zt * rp.b' := by field_simp; ring
        rw [heq2] at h2
        linarith only [h2, mul_nonneg hzt_pos.le hbR_nn]
      have h2 : 4 * c_row^2 ≤ 0.5 * zt * rp.b' := by
        have ha : (1 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (by linarith only [show (0 : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' from
              add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)])
            (by exact_mod_cast (show 1 ≤ J + 1 by omega) : (1 : ℝ) ≤ J + 1))
            (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M_cut] : (1 : ℝ) ≤ M_cut + 1) (n := 5))
        have hb : ε * β * ρ₂ * s * min η 1 * δ_dm ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hε1 hβ.le hβ1) hρ₂.le hρ₂_le1) hs0.le hs1) hη1_pos.le (min_le_right _ _)) hδdm0.le hδdm_le1
        have hc : c_row^2 ≤ (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' := by
          have hΔC : (1 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ1 (n := 2)) hC1
          have hTv_nn : (0 : ℝ) ≤ T_u * v₀ := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h1 := le_mul_of_one_le_right (add_nonneg hTv_nn (sq_nonneg c_row)) hΔC
          linarith only [h1, hTv_nn]
        have hd : (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') ≤ zt / (u * c_row^2) := by
          have hnum : ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ zt := by
            calc ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm
                = (ε * β * ρ₂ * s * min η 1 * δ_dm) * min zt 1 := by ring
              _ ≤ 1 * min zt 1 := mul_le_mul_of_nonneg_right hb hzt1_pos.le
              _ ≤ zt := by linarith only [min_le_left zt 1]
          have hden : (u : ℝ) * c_row^2 ≤ (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' := by
            have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) u)
            linarith only [this]
          exact div_le_div₀ hzt_pos.le hnum (mul_pos (by exact_mod_cast hu) (pow_pos hc_pos 2)) hden
        have h4c_nn : (0 : ℝ) ≤ 4 * c_row^2 := mul_nonneg (by norm_num) (sq_nonneg c_row)
        have he := mul_le_mul_of_nonneg_left (ha.trans hQ_small_C) h4c_nn
        have hcne : c_row^2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
        have hune : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hu.ne'
        have hf : 4 * c_row^2 * ((1 / 10^11 : ℝ) * (zt / (u * c_row^2)) * rp.H) ≤ 0.5 * zt * rp.b' := by
          have heq : 4 * c_row^2 * ((1 / 10^11 : ℝ) * (zt / (u * c_row^2)) * rp.H) =
              (4 / 10^11 : ℝ) * zt * (rp.H / u) := by field_simp; ring
          rw [heq]
          have hHu : (rp.H : ℝ) / u ≤ 26 * rp.b' := (div_le_iff₀ (by exact_mod_cast hu)).2 (by linarith only [hHb])
          have hmul := mul_le_mul_of_nonneg_left hHu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 10^11) hzt_pos.le)
          linarith only [hmul, mul_nonneg hzt_pos.le hbR_nn]
        have hg : (1 / 10^11 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * rp.H ≤
            (1 / 10^11 : ℝ) * (zt / (u * c_row^2)) * rp.H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hHR_pos.le
        have hg' := mul_le_mul_of_nonneg_left hg h4c_nn
        calc 4 * c_row^2 = 4 * c_row^2 * 1 := by ring
          _ ≤ 4 * c_row^2 * ((1 / 10^11 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * rp.H) := he
          _ = 4 * c_row^2 * ((1 / 10^11 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * rp.H) := by ring
          _ ≤ 4 * c_row^2 * ((1 / 10^11 : ℝ) * (zt / (u * c_row^2)) * rp.H) := hg'
          _ ≤ 0.5 * zt * rp.b' := hf
      have h0 := mul_le_mul_of_nonneg_left hdmR (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg c_row))
      linarith only [h0, h1, h2]
  obtain ⟨θ, hθ1, hθ2, hθe⟩ := P.h_g_row_def
  rw [Nat.cast_one, one_mul] at hθ1 hθ2
  have ok3 : P.D.Ok (fkb 1000) U₁ rp.c₀ P.m' rp.ct_sp kB :=
    { P.ok with
      con3 := fun x c hup => by
        obtain ⟨-, -, a, hup'⟩ := U.uf_inl.1 hup
        have hxC := rp.hcon_cut x a hup'
        refine ⟨by rw [hDb]; exact hcut_base x hxC, ?_⟩
        by_cases hlg : P.D.lg x
        · exact .inl hlg
        by_cases hsk : P.D.sk U₁ rp.c₀ x
        · exact .inr (.inr hsk)
        exact .inr (.inl ((P.hDfz x).2 ⟨hlg, hxC, fun r c' he => rp.hcu_not_inl r c' a ((show x = rp.cu r c' from he) ▸ hup'), hsk⟩))
      tl3 := fun x hx => by
        obtain ⟨⟨hlen, hnoki, y, hup', hyE⟩, hbx⟩ := P.hDtl x hx
        have hxne : x ≠ rp.x₀ := fun e => hbx (by rw [e]; exact hcut_base _ rp.hx₀_cut)
        have hxE : x ∉ rp.X_excl := fun h => hbx (by change rp.base x = none; rw [rp.hbase_def, rp.hbase_all_excl _ h])
        refine ⟨(P.ok.tl1 x hx).1, (P.ok.tl1 x hx).2.1, ⟨y, U.uf_inr.2 ⟨hxne, hup'⟩, ?_⟩, fun y' h => hnoki y' (U.uf_inr.1 h).2⟩
        rw [hDb]
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hbx
        have hc : rp.base x = some c := hc
        rw [(hbase_of_ba y c).2 ((rp.hbase_all_eq x hxE y hyE hup').1.symm.trans ((hbase_of_ba x c).1 hc))]; simp }
  exact ⟨
    { H := rp.H, I := rp.I, mJ := rp.mJ, N := rp.N, b' := rp.b', T' := rp.T', q_tip := rp.q_tip,
      W := W, e := e, b := b, l := rp.l, A := rp.A, g_st := rp.g_st, EA := rp.EA, a₀ := rp.a₀,
      S_st := rp.S_st, hs := hsh, he_le := he_le, hb_le := hb_le,
      X := rp.X, fX := rp.fX, U := U, ln := P.ln, hpos := P.hpos, x₀ := rp.x₀, ct_u := rp.ct_u,
      hx₀ := rp.hx₀, hct_u := rp.hct_u, hcon := rp.hct_bd P.ln P.hpos,
      hln_sum := P.hln_sum,
      K_rows := rp.K_rows, v := rp.v, K_bun := rp.K_bun, A_ty := P.A_ty, fA := P.fA,
      Ix_n := P.Ix_n, m' := P.m', g_row := P.g_row, c₀ := rp.c₀, x_sp := rp.x_sp, ct_sp := rp.ct_sp,
      σ := P.σ, τ := P.τ, φ := P.φ, nB := P.nB, hnB := P.hnB, ps := P.ps, ru := P.ru, hh := P.hh, cr := P.cr, hhIx := P.hhIx,
      x₁ := x₁, y₁ := y₁, D := P.D, ok := ok3, net := P.net,
      hZb := P.hZb, hn₁ := P.hn₁, hσ := P.hσ, hτ := P.hτ, hφ := P.hφ, hp_inj := P.hp_inj,
      hhIx_inj := P.hhIx_inj, hhh_eq := P.hhh_eq, hhh_ok := P.hhh_ok,
      hmn := P.hmn, hKbun_eq := rp.hKbun_eq, hx₁ := P.hx₁,
      htl_card := fun β' => (P.htl_card β').trans (by rw [one_mul]), htq_card := P.htq_card, hbase_card := P.hbase_card,
      hsh_spec := P.hsh_spec, hlg_spec := P.hlg_spec, hneed_j := P.hneed_j, hneed_c := P.hneed_c,
      h_v_lt := rp.h_v_lt, h_v_ge := by have := rp.h_v_ge; omega,
      h_Krows_ge := rp.h_Krows_ge, h_Krows_le := rp.h_Krows_le,
      h_mJ_ok := rp.h_mJ_ok, h_even_ok := rp.h_even_ok, h_q_ok := rp.h_q_ok, h_N_le := rp.h_N_le, h_sp_ok := rp.h_sp_ok,
      h_x0_len := P.h_x0_len, h_G0_le := P.h_G0_le, h_m_lo := P.h_m_lo, h_m_hi := P.h_m_hi,
      h_Ix_eq := P.h_Ix_eq, h_Ix_lo := P.h_Ix_lo, h_Ix_hi := P.h_Ix_hi,
      h_An_lo := P.h_An_lo, h_An_hi := P.h_An_hi,
      h_g_big := P.h_g_big, h_g_row_def := ⟨θ, hθ1, hθ2, by rw [one_mul] at hθe; exact hθe⟩,
      h_rest_hi := P.h_rest_hi, h_fz_card := P.h_fz_card, h_y2_le := P.h_y2_le,
      h_S0_le := P.h_S0_le, h_nL_bd := h_nL_bd, h_bad_le := h_bad_le, h_V1_le := P.h_V1_le,
      h_e_W := P.h_e_W, h_net_cap := by
        have q0 : (0 : ℤ) ≤ 18 * ((W : ℤ) + 2 * b) := mul_nonneg (by norm_num) (add_nonneg (Int.ofNat_nonneg _) (mul_nonneg (by norm_num) hsh.hb))
        have q1 := mul_nonneg q0 (Int.ofNat_nonneg P.sq)
        obtain ⟨c1, c2, c3⟩ := P.h_net_cap
        exact ⟨by linarith only [c1, q0], by linarith only [c2, q1], by linarith only [c3, q0]⟩ }⟩

end LargeTrees.LongChains

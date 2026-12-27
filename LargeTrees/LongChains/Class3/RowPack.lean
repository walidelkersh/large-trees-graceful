import LargeTrees.LongChains.Class3.TreeSetup
import LargeTrees.LongChains.Layout.BlockAllocation
import LargeTrees.LongChains.Tree.DealUnits

/-!
# Class 3: layout construction, Part A (units, clean forks, cut, row dealing)

Builds `U`, `x₀`, `su`, `X_cut`, `cu`, `F_all`, `N_all`, `X_excl`, `deal_rows`, `base`,
and all elementary cardinality bounds needed by `LongChains/Class3/Layout.lean` (Part B).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

/-- Intermediate bundle produced after `exists_units`, `cut_close`, `fork_units_spec`, and `deal_rows`. -/
structure RowPack {n : ℕ} (G : SimpleGraph (Fin n)) (U₁ T_u L n₁ Zb kB v₀ : ℕ)
    (u : ℕ) (ε s ρ β ρ₂ X₀ X₁ η : ℝ) (j₀ B_lay N₁ Δ_sp M_cut J : ℕ)
    (β_cut c_row zt δ_J δ_dm : ℝ) (W Q : ℕ) (E e b : ℤ) where
  H : ℕ
  I : ℕ
  mJ : ℕ
  N : ℕ
  b' : ℕ
  T' : ℕ
  q_tip : ℕ
  l : ℤ
  A : Finset (Fin n)
  g_st : Fin n → ℤ
  EA : Multiset (Fin n × Fin n)
  a₀ : Fin n
  S_st : StartT G H N q_tip W e b l A g_st EA a₀
  X : Type
  fX : Fintype X
  U : USplit G A X
  x₀ : X
  ct_u : X → ℤ
  hx₀ : U.up x₀ = .inl a₀
  hx₀_lg : T_u * (2 * W + 1) ≤ (U.C x₀).length
  hx₀_uniq : ∀ x, U.up x = .inl a₀ → x = x₀
  hct_u : ∀ x v, x ≠ x₀ → U.up x = .inl v → g_st v = l + ((2 * W + 1) * ct_u x + e + W / 2 + b)
  hct_bd : ∀ ln h0 x c, (U.uf ln h0 x₀ ct_u).up x = some (.inl c) → (c < 0 ∨ (H : ℤ) ≤ c) ∧ -(N : ℤ) ≤ c ∧ c ≤ H + N
  h_len_cls : ∀ x, (U.C x).length = 1 ∨
    (∃ d, 12 ≤ d ∧ 64 * d ≤ W ∧ d % 8 = 4 ∧ (U.C x).length = 2 * (2 * d + 1)) ∨
    (T_u * (2 * W + 1) ≤ (U.C x).length ∧ (U.C x).length ≤ 3 * (T_u * (2 * W + 1)))
  h_one_kid : ∀ x, (U.C x).length ≠ 1 → ∃ y, U.up y = .inr x ∧ ∀ y', U.up y' = .inr x → y' = y
  c₀ : ℕ
  x_sp : ℕ → ℕ
  ct_sp : ℕ → ℤ
  su : Fin U₁ → X
  hsu_len : ∀ i, (U.C (su i)).length = 1
  hsu_inj : Function.Injective su
  hsu_up : ∀ i, ∃ a ∈ A, a ≠ a₀ ∧ U.up (su i) = .inl a
  hsu_ct : ∀ i, ct_u (su i) = ct_sp i.1
  hsu_ne_x₀ : ∀ i, su i ≠ x₀
  X_cut : Finset X
  hx₀_cut : x₀ ∈ X_cut
  hsu_cut : ∀ i, su i ∈ X_cut
  hcon_cut : ∀ x a, U.up x = .inl a → x ∈ X_cut
  hsm_cut : ∀ x i, U.up x = .inr (su i) → x ∈ X_cut
  htight_cut : ∀ x, x ∉ X_cut → ∀ y ∈ X_cut, ∀ y' ∈ X_cut,
    (U.up x = .inr y ∨ U.up y = .inr x) → (U.up x = .inr y' ∨ U.up y' = .inr x) → y = y'
  K_bun : ℕ
  hKbun_eq : K_bun = ∑ j : Fin mJ, bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j.1
  cu : Fin K_bun → FkC → X
  F_all : Finset X
  N_all : Finset X
  X_excl : Finset X
  hF_def : ∀ x, x ∈ F_all ↔ ∃ r c, x = cu r c
  hN_def : ∀ y, y ∈ N_all ↔ y ∉ F_all ∧ ∃ x ∈ F_all, U.up x = .inr y ∨ U.up y = .inr x
  hXexcl_def : X_excl = X_cut ∪ (F_all ∪ N_all)
  hcu_len : ∀ r c, (U.C (cu r c)).length = 1
  hcu_inj : ∀ r r' c c', cu r c = cu r' c' → r = r' ∧ c = c'
  hcu_not_cut : ∀ r c, cu r c ∉ X_cut
  hcu_not_inl : ∀ r c a, U.up (cu r c) ≠ .inl a
  hN_not_cut : ∀ y ∈ N_all, y ∉ X_cut
  hN_not_inl : ∀ y ∈ N_all, ∀ a, U.up y ≠ .inl a
  hN_deg : ∀ y ∈ N_all, (U.C y).length = 1 → G.degree (U.e y true) ≤ Δ_sp
  hcu_be : ∀ r e, U.up (cu r (fe1 e)) = .inr (cu r (fe2 e)) ∨ U.up (cu r (fe2 e)) = .inr (cu r (fe1 e))
  hcu_bu : ∀ r r' c c', U.up (cu r c) = .inr (cu r' c') →
    r = r' ∧ ∃ e, (fe1 e = c ∧ fe2 e = c') ∨ (fe1 e = c' ∧ fe2 e = c)
  K_tot : ℕ
  K_gr : ℕ
  K_rows : ℕ
  v : ℕ
  V : Fin 4 → ℕ
  base_all : X → Option (Fin K_tot)
  hf : X → Bool
  base : X → Option (Fin K_rows)
  hK_split : K_rows = K_tot - K_gr ∧ K_gr ≤ K_tot
  hKgr_hi : (K_gr : ℝ) ≤ β / 50 * K_tot
  hbase_all_excl : ∀ x ∈ X_excl, base_all x = none
  hbase_all_eq : ∀ x ∉ X_excl, ∀ y ∉ X_excl, U.up x = .inr y → base_all x = base_all y ∧ hf x = hf y
  hbase_def : ∀ x, base x = match base_all x with
    | some c => if h : c.1 < K_rows then some ⟨c.1, h⟩ else none
    | none => none
  hV0_eq : v = V 0
  hV_sum : ∀ (j : Fin 4) (c : Fin K_tot) (β' : Bool),
    ∑ x ∈ univ.filter (fun x => base_all x = some c ∧ hf x = β'),
      (match j with
       | 0 => if T_u * (2 * W + 1) ≤ (U.C x).length then 1 else 0
       | 1 => if (U.C x).length = 1 then 1 else 0
       | 2 => if ¬ (T_u * (2 * W + 1) ≤ (U.C x).length) ∧ (U.C x).length ≠ 1 then 1 else 0
       | 3 => if (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ X_excl) then 1 else 0) = V j
  h_v_lt : v < v₀
  h_v_ge : 240000 ≤ v
  h_Krows_ge : 1 ≤ K_rows
  h_Kgr_ge : 1 ≤ K_gr
  h_Krows_le : (K_rows : ℝ) ≤ (u : ℝ) * b'
  h_Ktot_hi : (K_tot : ℝ) ≤ 2 * (H : ℝ) / v₀
  h_mJ_ok : I + 2 * U₁ = H ∧ 1 ≤ mJ ∧ I ≤ 2^(mJ - 1) * (2 * U₁) ∧ 2^mJ * (2 * U₁) ≤ 4 * H
  h_even_ok : B_lay ≤ b' ∧ 2 * b' ≤ T' ∧ T' ≤ 3 * b' ∧ 20 * u * b' + 2 * T' = H
  h_q_ok : 1 ≤ q_tip ∧ 2 * q_tip ≤ H ∧ 20 * (N₁ + 2 * U₁ + 2) ≤ H ∧ 2 * (N₁ + 2 * U₁ + 2) < H
  h_sp_ok : (1 ≤ c₀ ∧ c₀ + 1 ≤ U₁) ∧
    (∀ i < U₁, (ct_sp i - x_sp i).natAbs + (2 * i + 2) = H) ∧
    (∀ i < U₁, (10^60 * (3 * U₁ + 1) + U₁ + 10) ≤ x_sp i ∧ x_sp i + (10^60 * (3 * U₁ + 1) + U₁ + 10) + 1 ≤ H) ∧
    (∀ i < U₁, ∀ j < U₁, i < j → x_sp i + 2 ≤ x_sp j ∨ x_sp j + 2 ≤ x_sp i) ∧
    ((∀ i < U₁, 2 * x_sp i + 2 ≤ H) ∨ ∀ i < U₁, H + 2 ≤ 2 * x_sp i) ∧
    (U₁ < H - q_tip ∧ (H - q_tip) + U₁ < H) ∧
    (∀ i, fok U₁ c₀ (.g i none) → H - q_tip ≠ x_sp i ∧ H - q_tip ≠ H - x_sp i ∧ H - q_tip ≠ H - 1 - x_sp i) ∧
    (∀ i < U₁, x_sp i ≤ N₁ + 2 * U₁ + 2 ∨ (H ≤ x_sp i + (N₁ + 2 * U₁ + 2) ∧ x_sp i ≤ H))
  h_row_sh_fit : V 1 + 2 * V 2 ≤ V 0
  h_gl_sh_fit : 2 * (univ.filter fun x : X => ¬ (T_u * (2 * W + 1) ≤ (U.C x).length) ∧ base x = none ∧
      (∀ r c, x ≠ cu r c) ∧ ∀ i, x ≠ su i).card ≤
    2 * ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length ∧ base x = none).card - 1)
  h_Aty_fit : (univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length ∧ base x = none).card ≤
    2 * v * K_rows
  h_Kbun_fit : K_bun + 1 ≤ (univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length ∧ base x = none).card
  h_V3_ge : (ε / 40) * (H : ℝ) / K_tot ≤ V 3
  h_nonrow_lg_pkts : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length ∧ base x = none).card : ℝ) * (3 * T_u + 7) ≤ 0.09 * β * H
  h_nonrow_sh_units : ((univ.filter fun x : X => ¬ (T_u * (2 * W + 1) ≤ (U.C x).length) ∧ base x = none).card : ℝ) ≤ 0.0002 * β * H
  h_row_lg_ge : (H : ℝ) / (4 * T_u) ≤ (2 * v * K_rows : ℕ)
  h_Xcut_bd : ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) ≤
    min (0.001 * β * H) (min (η * b' / 40) (ρ₂ * b' / 10^10))
  h_Nall_kids : ((Δ_sp * N_all.card : ℕ) : ℝ) ≤ 0.001 * β * H
  h_Kbun_le : (K_bun : ℝ) ≤ ρ₂ * H
  h_m_bd : ε / 4 * H ≤ m G ∧ (m G : ℝ) ≤ 4 * ε * H
  h_N_le : N ≤ N₁
  h_max_deg : ∀ v : Fin n, (G.degree v : ℝ) ≤ δ_dm * m G

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Construct `RowPack` from a single tree and the constants chosen in `LongChains/Class3`. -/
theorem build_row_pack {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {U₁ T_u L n₁ Zb C₀ W₀ Δ_sp R_fk N₁ kB u J M_cut v₀ j₀ B_lay B_dm : ℕ}
    {c_sp ε s ρ β ρ₂ X₀ X₁ η δ_J β_cut η_st c_row zt δ_dm : ℝ}
    {f_st W Q : ℕ} {E e b : ℤ} {Y_sp : Finset (Fin n)}
    (hU₁ : 2 ≤ U₁) (hL : L = 108000 * 1022) (hn₁ : n₁ = 500 + 14 + 14 * L)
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
    (hu : 0 < u) (hβ : 0 < β) (hρ₂ : 0 < ρ₂) (hη : 0 < η)
    (hsβ : β ≤ s / 10^30)
    (hρ₂_sq : ρ₂ ≤ (β * s)^2 / 10^66) (hρ₂1 : ρ₂ ≤ 1 / 10^66)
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
    (hv0_3 : 10 * M_cut * (M_cut + 1)^4 + 10 ≤ v₀)
    (hv0_4 : 10^4 * (M_cut * (M_cut + 1)^4 + 1 : ℝ) / s ≤ (v₀ : ℝ))
    (hv0_5 : 10^10 * (T_u : ℝ) * (M_cut * 2 * (M_cut + 1)^4 + nBN) / β ≤ (v₀ : ℝ))
    (hδdm0 : 0 < δ_dm) (hδdm1 : δ_dm ≤ β_cut)
    (hdeg : ∀ v : Fin n, (G.degree v : ℝ) ≤ max (B_dm : ℝ) (δ_dm * m G))
    (hzt_pos : 0 < zt) (hc_pos : 0 < c_row)
    (hSc : Scaled G f_st ε W Q E)
    (hsh : Shifts W e b)
    (hSt : StartG G U₁ (10^60 * (3 * U₁ + 1) + U₁ + 10) N₁ ((T_u + 2) * (2 * W + 1)) Q ⌊η_st * m G⌋₊ W e b)
    (hn2 : 2 ≤ n)
    (hQ_big : max (4 * N₁ + 100) (max (2 * ((20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100)))
      (max (6 * (N₁ + 2 * U₁ + 2) + 2 * (10^60 * (3 * U₁ + 1) + U₁ + 10) + 101)
        (max (40 * (N₁ + 2 * U₁ + 2) + 100)
          (max ⌈10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂)⌉₊
            ⌈10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * (max C₀ (200 * T_u) : ℝ) * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
              (N₁ + U₁ + Δ_sp + B_dm + (max C₀ (200 * T_u)) + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm)⌉₊)))) ≤ Q)
    (hW_big : max W₀ (max (10^11) (10^9 * v₀ * T_u)) ≤ W) :
    Nonempty (RowPack G U₁ T_u L n₁ Zb kB v₀ u ε s ρ β ρ₂ X₀ X₁ η j₀ B_lay N₁ Δ_sp M_cut J β_cut c_row zt δ_J δ_dm W Q E e b) := by
  let C₀' : ℕ := max C₀ (200 * T_u)
  have hC₀'_pos : (0 : ℝ) < C₀' := by exact_mod_cast (show 0 < C₀' by omega)
  have hTu_pos : (0 : ℝ) < T_u := by exact_mod_cast (show 0 < T_u by omega)
  have hΔ_pos : (0 : ℝ) < Δ_sp := by exact_mod_cast (show 0 < Δ_sp by omega)
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hη1 : 0 < min η 1 := lt_min hη one_pos
  have hW_ge0 : W₀ ≤ W := (le_max_left _ _).trans hW_big
  have hW_11 : 10^11 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans hW_big)
  have hD_pos : (0 : ℝ) < 2 * W + 1 := by exact_mod_cast (show 0 < 2 * W + 1 by omega)
  -- Unpack `StartG`
  obtain ⟨N, q_tip, l, A, g_st, EA, a₀, S_st, h2NQ, hNN1, hX_q, hq_N1,
    ⟨z, hzA, R, hcl⟩, hK_A,
    ⟨σ_sp, y_sp, sp, p_sp, hsp_inj, hsp_mono, hsp_all, ⟨xbig, hxbig⟩⟩,
    ⟨w', hw'0, hw'inj, hw'path⟩⟩ := hSt
  -- `H = Q - 2 * N` and bounds on `H` and `m G`
  let H : ℕ := Q - 2 * N
  have hQ1 : 4 * N₁ + 100 ≤ Q := (le_max_left _ _).trans hQ_big
  have hQ2 : 2 * ((20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100)) ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hQ_big)
  have hQ3 : 6 * (N₁ + 2 * U₁ + 2) + 2 * (10^60 * (3 * U₁ + 1) + U₁ + 10) + 101 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big))
  have hQ4 : 40 * (N₁ + 2 * U₁ + 2) + 100 ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big)))
  have hQ5 : 10^10 * (u : ℝ) * T_u * v₀ / (β * ρ₂) ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big))))))
  have hQ6 : 10^14 * (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' * (M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) *
      (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) / (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ_big))))))
  have hδdm_le1 : δ_dm ≤ 1 := by
    have h1 : β_cut ≤ ε / (1000 * (J + 1 : ℝ)) := hβcut_bd.trans (min_le_left _ _)
    have h2 : ε / (1000 * (J + 1 : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [hδdm1]
  have hQH : Q / 2 ≤ H ∧ H ≤ Q := by omega
  have hHR_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hH_ev : Even H := by
    have hpar := hSc.par
    exact ⟨Q / 2 - N, by omega⟩
  have hm_bd : ε / 4 * H ≤ m G ∧ (m G : ℝ) ≤ 4 * ε * H := by
    have hord : (n : ℝ) = (2 * W + 1) * Q + E := by exact_mod_cast hSc.order
    have herr := abs_le.1 (by exact_mod_cast hSc.err : |(E : ℝ)| ≤ 2 * W + 1)
    have hml : meanLength G * m G = (n : ℝ) - 1 := by
      unfold meanLength
      by_cases hm0 : m G = 0
      · exfalso
        have hup := hSc.up
        simp [meanLength, hm0] at hup
        linarith [Nat.cast_nonneg (α := ℝ) W]
      · have hmR : (m G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0
        field_simp
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hSc.lo (Nat.cast_nonneg (α := ℝ) (m G))
      rw [mul_assoc, hml] at h1
      have h2 : (2 * W + 1 : ℝ) * (Q / 2 : ℝ) ≤ (n : ℝ) - 1 := by
        have hQ4R : (4 : ℝ) ≤ Q := by exact_mod_cast (show 4 ≤ Q by omega)
        have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
        linarith only [hord, herr.1, hQ4R, hW0, mul_nonneg (show (0 : ℝ) ≤ 2 * W + 1 by linarith) (show (0 : ℝ) ≤ Q / 2 - 2 by linarith)]
      have h3 : (H : ℝ) ≤ Q := by exact_mod_cast hQH.2
      have hWpos : (0 : ℝ) < 2 * W + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
      have h4 : (2 * W + 1 : ℝ) * (ε / 4 * H) ≤ (2 * W + 1 : ℝ) * m G := by
        have hQ2 : ε * (Q / 2 : ℝ) ≤ 2 * m G := by
          have : (2 * W + 1 : ℝ) * (ε * (Q / 2 : ℝ)) ≤ (2 * W + 1 : ℝ) * (2 * m G) := by linarith only [h1, h2, mul_le_mul_of_nonneg_left h2 hε0.le]
          exact le_of_mul_le_mul_left this hWpos
        have : ε / 4 * H ≤ m G := by
          have := mul_le_mul_of_nonneg_left h3 hε0.le
          linarith only [hQ2, this]
        exact mul_le_mul_of_nonneg_left this hWpos.le
      exact le_of_mul_le_mul_left h4 hWpos
    · have h1 := mul_le_mul_of_nonneg_right hSc.up (Nat.cast_nonneg (α := ℝ) (m G))
      rw [mul_assoc, hml] at h1
      have h2 : (n : ℝ) - 1 ≤ (2 * W + 1 : ℝ) * (Q + 1) := by linarith only [hord, herr.2]
      have h3 : (Q : ℝ) + 1 ≤ 4 * H := by exact_mod_cast (show Q + 1 ≤ 4 * H by omega)
      have hWpos : (0 : ℝ) < 2 * W + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
      have h4 : (2 * W + 1 : ℝ) * m G ≤ (2 * W + 1 : ℝ) * (4 * ε * H) := by
        have := mul_le_mul_of_nonneg_left h2 hε0.le
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hε0.le) hWpos.le
        linarith only [h1, ‹ε * ((n : ℝ) - 1) ≤ ε * ((2 * W + 1 : ℝ) * (Q + 1))›, this]
      exact le_of_mul_le_mul_left h4 hWpos
  have hQ_small_C : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 ≤
      (1 / 10^13 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * H := by
    have hden_pos : (0 : ℝ) < ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm := by positivity
    have hQ6' := (div_le_iff₀ hden_pos).1 hQ6
    have hQ2H : (Q : ℝ) ≤ 2 * H := by exact_mod_cast (show Q ≤ 2 * H by omega)
    have h2 : (0 : ℝ) < (u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀' := by positivity
    have h3 : (10^14 : ℝ) * ((u : ℝ) * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') *
        ((M_cut + 1 : ℝ)^5 * (J + 1 : ℝ) * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ)) ≤
        2 * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) * H := by
      have hQ6'' : (Q : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) ≤
          2 * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) * H := by
        have := mul_le_mul_of_nonneg_right hQ2H hden_pos.le; linarith only [this]
      linarith only [hQ6', hQ6'']
    have h4 : (2 : ℝ) / 10^14 ≤ 1 / 10^13 := by norm_num
    calc _ ≤ 2 * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) * H / (10^14 * (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) := by
          rw [le_div_iff₀ (by positivity)]; linarith only [h3]
      _ = (2 / 10^14) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * H := by field_simp
      _ ≤ _ := by gcongr
  -- Elementary bound: all small scale parameters lie in `(0, 1]`
  have hβ1 : β ≤ 1 := by linarith only [hsβ, hs1]
  have hρ₂_le1 : ρ₂ ≤ 1 := by linarith only [hρ₂1]
  have hη1_le1 : min η 1 ≤ 1 := min_le_right _ _
  have hzt1_pos : 0 < min zt 1 := lt_min hzt_pos one_pos
  have hzt1_le1 : min zt 1 ≤ 1 := min_le_right _ _
  have hM5_ge1 : (1 : ℝ) ≤ (M_cut + 1 : ℝ)^5 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M_cut])
  have hJ1_ge1 : (1 : ℝ) ≤ (J + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hΔC_ge1 : (1 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀' := by
    have h1 : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
    have h2 : (1 : ℝ) ≤ C₀' := by exact_mod_cast (show 1 ≤ C₀' by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  have hC_sum_ge : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) ≤
      (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := by
    have h0 : (0 : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 := by positivity
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * ((J + 1 : ℝ) * (M_cut + 1 : ℝ)^5) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hJ1_ge1 hM5_ge1) h0
      _ = _ := by ring
  have hC_div_le : ∀ {p : ℝ}, 0 < p →
      ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ p * (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') →
      (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 ≤ (1 / 10^11 : ℝ) * p * H := by
    intro p _ hp
    have hd : (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') ≤ p :=
      (div_le_iff₀ (by positivity)).2 hp
    calc _ ≤ (1 / 10^13 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * H := hQ_small_C
      _ = (1 / 10^13 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * H := by ring
      _ ≤ (1 / 10^13 : ℝ) * p * H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hHR_pos.le
      _ ≤ (1 / 10^11 : ℝ) * p * H := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 10^13 ≤ 1 / 10^11) (mul_nonneg ‹0 < p›.le hHR_pos.le)
          linarith only [this]
  have hprod_le1 : β * ρ₂ * s * min η 1 * min zt 1 ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hβ1 hρ₂.le hρ₂_le1) hs0.le hs1) hη1.le hη1_le1) hzt1_pos.le hzt1_le1
  have huTv_ge1 : (1 : ℝ) ≤ (u : ℝ) * (T_u * v₀ + c_row^2) := by
    have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have h2 : (1 : ℝ) ≤ T_u * v₀ := by
      have ha : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
      have hb : (1 : ℝ) ≤ v₀ := by exact_mod_cast (show 1 ≤ v₀ by omega)
      exact one_le_mul_of_one_le_of_one_le ha hb
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith only [h2, sq_nonneg c_row])
  have hC_dm : (B_dm : ℝ) ≤ (1 / 10^11 : ℝ) * (ε * δ_dm) * H := by
    have h1 := hC_div_le (p := ε * δ_dm) (mul_pos hε0 hδdm0) (by
      have hfac := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le huTv_ge1 hΔC_ge1) (mul_nonneg hε0.le hδdm0.le)
      have hsm := mul_le_mul_of_nonneg_left hprod_le1 (mul_nonneg hε0.le hδdm0.le)
      linarith only [hfac, hsm])
    have hB0 : (B_dm : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 := by
      have := Nat.cast_nonneg (α := ℝ) N₁; have := Nat.cast_nonneg (α := ℝ) U₁
      have := Nat.cast_nonneg (α := ℝ) Δ_sp; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
    have hJ : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := hC_sum_ge
    linarith only [h1, hB0, hJ]
  have hC_s : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤ (1 / 10^11 : ℝ) * (ε * s) * H := by
    have h1 := hC_div_le (p := ε * s) (mul_pos hε0 hs0) (by
      have hp' : β * ρ₂ * min η 1 * min zt 1 * δ_dm ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hβ1 hρ₂.le hρ₂_le1) hη1.le hη1_le1) hzt1_pos.le hzt1_le1) hδdm0.le hδdm_le1
      have hsm := mul_le_mul_of_nonneg_left hp' (mul_nonneg hε0.le hs0.le)
      have hfac := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le huTv_ge1 hΔC_ge1) (mul_nonneg hε0.le hs0.le)
      linarith only [hsm, hfac])
    have hM := mul_le_mul_of_nonneg_left hM5_ge1 (show (0 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) by positivity)
    linarith only [h1, hM]
  have hC_β : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
      (1 / 10^11 : ℝ) * (β / (u * T_u * v₀)) * H := by
    have h1 := hC_div_le (p := β / (u * T_u * v₀)) (by positivity) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have a1 : ε * ρ₂ * s * min η 1 * min zt 1 * δ_dm ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hε1 hρ₂.le hρ₂_le1) hs0.le hs1) hη1.le hη1_le1) hzt1_pos.le hzt1_le1) hδdm0.le hδdm_le1
      have a2 : (u : ℝ) * T_u * v₀ ≤ (u : ℝ) * (T_u * v₀ + c_row^2) * ((Δ_sp : ℝ)^2 * C₀') := by
        calc _ ≤ (u : ℝ) * (T_u * v₀ + c_row^2) := by
              have := mul_le_mul_of_nonneg_left (sq_nonneg c_row) huR.le; linarith only [this]
          _ = _ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hΔC_ge1 (by positivity)
      have hL := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ β * ((u : ℝ) * T_u * v₀) by positivity)
      have hR := mul_le_mul_of_nonneg_left a2 hβ.le
      linarith only [hL, hR])
    have hM := mul_le_mul_of_nonneg_left hM5_ge1 (show (0 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) by positivity)
    linarith only [h1, hM]
  have hC_all : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
      (1 / 10^11 : ℝ) * (ε * β * ρ₂ * s * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H := by
    have h1 := hC_div_le (p := ε * β * ρ₂ * s * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) (by positivity) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have a1 : min zt 1 * δ_dm ≤ 1 := mul_le_one₀ hzt1_le1 hδdm0.le hδdm_le1
      have a2 : (u : ℝ) * T_u * v₀ ≤ (u : ℝ) * (T_u * v₀ + c_row^2) := by
        have := mul_le_mul_of_nonneg_left (sq_nonneg c_row) huR.le; linarith only [this]
      have hL := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ (ε * β * ρ₂ * s * min η 1) * ((u : ℝ) * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') by positivity)
      have hR := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀')) (show (0 : ℝ) ≤ ε * β * ρ₂ * s * min η 1 by positivity)
      linarith only [hL, hR])
    have hM := mul_le_mul_of_nonneg_left hM5_ge1 (show (0 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) by positivity)
    linarith only [h1, hM]
  have hC_ηρ_13 : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
      (1 / 10^13 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H := by
    have hp : β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') > 0 := by positivity
    have hd : (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') ≤
        β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : ε * s * min zt 1 * δ_dm ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hε1 hs0.le hs1) hzt1_pos.le hzt1_le1) hδdm0.le hδdm_le1
      have a2 : (u : ℝ) * T_u * v₀ ≤ (u : ℝ) * (T_u * v₀ + c_row^2) := by
        have := mul_le_mul_of_nonneg_left (sq_nonneg c_row) huR.le; linarith only [this]
      have hL := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ (β * ρ₂ * min η 1) * ((u : ℝ) * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') by positivity)
      have hR := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀')) (show (0 : ℝ) ≤ β * ρ₂ * min η 1 by positivity)
      linarith only [hL, hR]
    have hM := mul_le_mul_of_nonneg_left hM5_ge1 (show (0 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) by positivity)
    calc _ ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) * (M_cut + 1 : ℝ)^5 := by linarith only [hM]
      _ ≤ (1 / 10^13 : ℝ) * (ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀') * H := hQ_small_C
      _ = (1 / 10^13 : ℝ) * ((ε * β * ρ₂ * s * min η 1 * min zt 1 * δ_dm) / (u * (T_u * v₀ + c_row^2) * (Δ_sp : ℝ)^2 * C₀')) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hHR_pos.le
  have hC_ηρ : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
      (1 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H :=
    hC_ηρ_13.trans (by
      have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 10^13 ≤ 1 / 10^11) (show 0 ≤ (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H by positivity)
      linarith only [this])
  -- Split `H = 20 * u * b' + 2 * T'` and choose `mJ, I`
  have hH_big : (20 * u + 5) * (B_lay + 20 * u + 5) ≤ H := by
    have h1 : (20 * u + 5) * (B_lay + 20 * u + 5) ≤ (20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨b', T', hBb', hT2, hT3, hH_eq⟩ := even_split hH_ev hH_big
  have hH_b' : 20 * u * b' ≤ H ∧ H ≤ 26 * u * b' := by
    constructor
    · omega
    · have h1 : 2 * T' ≤ 6 * b' := by omega
      have h2 : 6 * b' ≤ 6 * u * b' := by
        calc 6 * b' = 6 * 1 * b' := by ring
          _ ≤ 6 * u * b' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega))
      have h3 : 20 * u * b' + 6 * u * b' = 26 * u * b' := by ring
      omega
  obtain ⟨mJ, I, hI, hmJ1, hI_top, hJ_hi⟩ := exists_clog_mJ (U₁ := U₁) (H := H) (by omega) (by
    have h1 : 4 * U₁ ≤ (20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100) := by
      calc 4 * U₁ = 1 * (4 * U₁) := by ring
        _ ≤ (20 * u + 5) * (B_lay + 20 * u + 5 + 4 * U₁ + 100) := Nat.mul_le_mul (by omega) (by omega)
    omega)
  have hp_lt_N : ∀ i : Fin U₁, p_sp i < N := fun i => by
    obtain ⟨hyA, hya₀, hspA, hadj, _, hg_y⟩ := hsp_all i
    obtain ⟨γ, hγ_eq, hγ_rg⟩ := S_st.contact (y_sp i) hyA hya₀ (sp i) hspA hadj
    have hmul : (2 * W + 1 : ℤ) * (γ - if σ_sp then (H : ℤ) + p_sp i else -1 - p_sp i) = 0 := by
      linarith
    have hγ' : γ = if σ_sp then (H : ℤ) + p_sp i else -1 - p_sp i := by
      rcases mul_eq_zero.1 hmul with h1 | h1
      · omega
      · omega
    rw [hγ'] at hγ_rg
    cases σ_sp <;> simp at hγ_rg <;> omega
  have hq_ok : 1 ≤ q_tip ∧ 2 * q_tip ≤ H ∧ 20 * (N₁ + 2 * U₁ + 2) ≤ H ∧ 2 * (N₁ + 2 * U₁ + 2) < H := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨c₀, x_sp, hsp1, hsp2, hsp3, hsp4, hsp5, hsp6, hsp7, hsp8⟩ :=
    spike_labels (X_st := 10^60 * (3 * U₁ + 1) + U₁ + 10) (N := N₁) (q := q_tip) hU₁ σ_sp p_sp hsp_mono
      (fun i => ⟨(hsp_all i).2.2.2.2.1, (hp_lt_N i).trans_le hNN1⟩)
      ⟨hX_q, hq_N1⟩
      (by omega)
      (by show 4 * (N₁ + 2 * U₁ + 2) + 2 * (10^60 * (3 * U₁ + 1) + U₁ + 10) + 100 < Q - 2 * N
          have h1 : 2 * N ≤ 2 * N₁ := Nat.mul_le_mul_left 2 hNN1
          omega)
  let ct_sp : ℕ → ℤ := fun i =>
    if hi : i < U₁ then if σ_sp then (H : ℤ) + p_sp ⟨i, hi⟩ else -1 - p_sp ⟨i, hi⟩ else 0
  have hsp2' : ∀ i (hi : i < U₁), (ct_sp i - x_sp i).natAbs + (2 * i + 2) = H := fun i hi => by
    simp only [ct_sp, dif_pos hi]; exact hsp2 i hi
  -- `max_deg_small`: `B_dm ≤ δ_dm * m G`
  have hmax_deg : ∀ v : Fin n, (G.degree v : ℝ) ≤ δ_dm * m G := fun v => by
    refine (hdeg v).trans (max_le ?_ le_rfl)
    calc (B_dm : ℝ) ≤ (1 / 10^11 : ℝ) * (ε * δ_dm) * H := hC_dm
      _ ≤ δ_dm * (ε / 4 * H) := by
          have h1 := mul_le_mul_of_nonneg_right (by norm_num : (1 / 10^11 : ℝ) ≤ 1 / 4) (show 0 ≤ ε * δ_dm * H by positivity)
          linarith only [h1]
      _ ≤ δ_dm * m G := mul_le_mul_of_nonneg_left hm_bd.1 hδdm0.le
  have hC₀_le : (C₀ : ℝ) ≤ C₀' := by exact_mod_cast le_max_left C₀ (200 * T_u)
  have hTu_C₀ : 200 * (T_u : ℝ) ≤ C₀' := by exact_mod_cast le_max_right C₀ (200 * T_u)
  have hsp_deg_sum : (∑ i : Fin U₁, G.degree (sp i) : ℝ) ≤ η_st * m G := by
    have h1 : ∑ i : Fin U₁, G.degree (sp i) ≤ ⌊η_st * m G⌋₊ := by omega
    have h1' : (∑ i : Fin U₁, G.degree (sp i) : ℝ) ≤ (⌊η_st * m G⌋₊ : ℝ) := by exact_mod_cast h1
    exact h1'.trans (Nat.floor_le (by rw [hηst]; positivity))
  have hφ_start_bd : (((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) ≤
      δ_dm * m G + η_st * m G + 2 * N₁ :=
    card_phi_start hK_A (by omega) (by rw [hηst]; positivity) (hmax_deg xbig)
  -- Clean forks `Y_sub` of size `M_Y`
  let M_Y : ℕ := ⌈(β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H⌉₊
  have hMY_lo : (β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H ≤ M_Y := Nat.le_ceil _
  have hMY_hi : (M_Y : ℝ) ≤ (β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hMY_fit : M_Y + N₁ ≤ Y_sp.card := by
    have h1 : (β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H + 1 + N₁ ≤ c_sp * (ε / 4 * H) := by
      have h2 : β ≤ ε * c_sp / 10^30 := by
        have := mul_le_mul_of_nonneg_right hs_εc (by norm_num : (0 : ℝ) ≤ 1 / 10^30)
        linarith only [hsβ, this]
      have h4 : β / (10^6 * (Δ_sp : ℝ)^2 * C₀') ≤ ε * c_sp / 10^36 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hL := mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 10^36)
        have hR := mul_le_mul_of_nonneg_left hΔC_ge1 (show (0 : ℝ) ≤ ε * c_sp * 10^6 by positivity)
        linarith only [hL, hR]
      have h5 : (1 + N₁ : ℝ) ≤ (1 / 10^11 : ℝ) * (ε * c_sp) * H := by
        have h6 : (1 + N₁ : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) := by
          have hN : (1 + N₁ : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 := by
            have := Nat.cast_nonneg (α := ℝ) U₁; have := Nat.cast_nonneg (α := ℝ) Δ_sp
            have := Nat.cast_nonneg (α := ℝ) B_dm; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
          calc _ ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * 1 := by linarith only [hN]
            _ ≤ _ := mul_le_mul_of_nonneg_left hJ1_ge1 (by positivity)
        have h7 : ε * s ≤ ε * c_sp := mul_le_mul_of_nonneg_left hs_c hε0.le
        have h8 : (1 / 10^11 : ℝ) * (ε * s) * H ≤ (1 / 10^11 : ℝ) * (ε * c_sp) * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by norm_num)) hHR_pos.le
        exact h6.trans (hC_s.trans h8)
      have h4H := mul_le_mul_of_nonneg_right h4 hHR_pos.le
      have hcomb := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 10^36 + 1 / 10^11 ≤ 1 / 4) (show (0 : ℝ) ≤ ε * c_sp * H by positivity)
      linarith only [h4H, h5, hcomb]
    have h2 : ((M_Y + N₁ : ℕ) : ℝ) ≤ Y_sp.card := by
      push_cast; linarith only [h1, hMY_hi, hY_card, mul_le_mul_of_nonneg_left hm_bd.1 hc_sp.le]
    exact_mod_cast h2
  obtain ⟨Y_sub, fk, hYsub_sp, hYsub_card, hYsub_deg, hYsub_sep, hfk_deg, hfk_ndeg, hfk_noA, hfk_noAn, hfarA, hfk_disj⟩ :=
    exists_clean_forks hR_fk hY_deg hY_sep hY_fk hK_A hMY_fit
  let fk_opt : Fin n → Fk1 → Fin n := fun v c => if hv : v ∈ Y_sub then (fk v hv).fn c else v
  let Φ_fk : Finset (Fin n) := Y_sub.biUnion fun v => univ.image (fk_opt v)
  have hΦfk_mem : ∀ v (hv : v ∈ Y_sub) c, (fk v hv).fn c ∈ Φ_fk := fun v hv c =>
    mem_biUnion.2 ⟨v, hv, mem_image.2 ⟨c, mem_univ _, by simp [fk_opt, hv]⟩⟩
  have hΦfk_card : Φ_fk.card ≤ 66 * M_Y := by
    calc Φ_fk.card ≤ ∑ v ∈ Y_sub, (univ.image (fk_opt v)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ Y_sub, 66 := sum_le_sum fun v _ => card_image_le.trans_eq (by
          rw [card_univ]; simp only [Fk1, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit])
      _ = 66 * M_Y := by rw [sum_const, hYsub_card, smul_eq_mul, mul_comm]
  have hΦfk_deg : ∀ v ∈ Φ_fk, G.degree v ≤ Δ_sp := fun w hw => by
    obtain ⟨v, hv, hw'⟩ := mem_biUnion.1 hw
    obtain ⟨c, -, rfl⟩ := mem_image.1 hw'
    dsimp only [fk_opt]
    rw [dif_pos hv]
    exact hfk_deg v hv c
  let Φ : Finset (Fin n) := Φ_fk ∪ univ.image sp
  -- Bound `(brk R A Φ).card` directly (splitting `Φ` into `Φ_fk` and `sp`).
  have hbrk_bd : ((brk R A Φ).card : ℝ) ≤
      (((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) +
      2 * m G + 2 + (Δ_sp + 1 : ℝ) * Φ_fk.card + U₁ + ∑ i : Fin U₁, (G.degree (sp i) : ℝ) := by
    have hsub : brk R A Φ ⊆ brk R A Φ_fk ∪ (univ.image sp ∪ (univ.image sp).biUnion fun v => G.neighborFinset v) := by
      intro v hv
      obtain ⟨-, hvA, h1 | h2 | h3 | h4⟩ := mem_filter.1 hv
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvA, .inl h1⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvA, .inr (.inl h2)⟩)
      · rcases mem_union.1 h3 with h3 | h3
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvA, .inr (.inr (.inl h3))⟩)
        · exact mem_union_right _ (mem_union_left _ h3)
      · rcases mem_union.1 h4 with h4 | h4
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvA, .inr (.inr (.inr h4))⟩)
        · refine mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨R.p v, h4, ?_⟩))
          exact (G.mem_neighborFinset _ _).2 (R.step v fun e => hvA (e ▸ hzA)).symm
    have h1 := card_brk_le hG R hzA hΦfk_deg
    have h2 : (univ.image sp).card ≤ U₁ := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have h3 : ((univ.image sp).biUnion fun v => G.neighborFinset v).card ≤ ∑ i : Fin U₁, G.degree (sp i) := by
      calc _ ≤ ∑ v ∈ univ.image sp, G.degree v := card_biUnion_le.trans (sum_le_sum fun v _ => by rw [G.card_neighborFinset_eq_degree])
        _ ≤ ∑ i : Fin U₁, G.degree (sp i) := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have hnat : (brk R A Φ).card ≤ ((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card +
        2 * m G + 2 + (Δ_sp + 1) * Φ_fk.card + U₁ + ∑ i : Fin U₁, G.degree (sp i) := by omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sum] using Nat.cast_le (α := ℝ).2 hnat
  -- Run `exists_units`
  obtain ⟨X, fX, U, h_len_cls, h_one_kid, h_sing_Φ, h_nonlg_bd, h_int, h_tail_unit⟩ :=
    hunits W hW_ge0 R Φ hzA
  letI : Fintype X := fX
  -- Bound on `non-long` units: `≤ (10 / 10^6) * H / T_u`
  have h_nonlg_le : ((univ.filter fun x : X => (U.C x).length < T_u * (2 * W + 1)).card : ℝ) ≤
      (10 / 10^6 : ℝ) * H / T_u := by
    have h1 : ((univ.filter fun x : X => (U.C x).length < T_u * (2 * W + 1)).card : ℝ) ≤
        C₀' * ((brk R A Φ).card : ℝ) := by
      have : ((univ.filter fun x : X => (U.C x).length < T_u * (2 * W + 1)).card : ℝ) ≤
          C₀ * ((brk R A Φ).card : ℝ) := by exact_mod_cast h_nonlg_bd
      exact this.trans (mul_le_mul_of_nonneg_right hC₀_le (Nat.cast_nonneg _))
    have hδ_ε : δ_dm ≤ ε / 1000 := hδdm1.trans (hβcut_bd.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_left hε0.le (by norm_num : (0 : ℝ) < 1000) (by linarith only [hJ1_ge1]))))
    have hη_ε : η_st ≤ ε / 1000 := hηst ▸ hβcut_bd.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_left hε0.le (by norm_num : (0 : ℝ) < 1000) (by linarith only [hJ1_ge1])))
    have hMY_term : (Δ_sp + 1 : ℝ) * (66 * M_Y) ≤
        200 * (β / (10^6 * (Δ_sp : ℝ) * C₀')) * H + 200 * Δ_sp := by
      have hΔ1 : (Δ_sp + 1 : ℝ) ≤ 2 * Δ_sp := by
        have : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
        linarith
      calc (Δ_sp + 1 : ℝ) * (66 * M_Y)
          ≤ (2 * Δ_sp) * (66 * ((β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H + 1)) := by
            exact mul_le_mul hΔ1 (mul_le_mul_of_nonneg_left hMY_hi (by norm_num : (0 : ℝ) ≤ 66)) (by positivity) (by positivity)
        _ = 132 * (β / (10^6 * (Δ_sp : ℝ) * C₀')) * H + 132 * Δ_sp := by field_simp; ring
        _ ≤ _ := by
            have : (0 : ℝ) ≤ β / (10^6 * (Δ_sp : ℝ) * C₀') * H := by positivity
            have : (0 : ℝ) ≤ Δ_sp := by positivity
            linarith
    have hC₀_MY : C₀' * ((Δ_sp + 1 : ℝ) * Φ_fk.card) ≤ (1 / 10^6 : ℝ) * H / T_u := by
      have hΦ' : (Φ_fk.card : ℝ) ≤ 66 * M_Y := by exact_mod_cast hΦfk_card
      have hstep := (mul_le_mul_of_nonneg_left hΦ' (by positivity : (0 : ℝ) ≤ Δ_sp + 1)).trans hMY_term
      have hC1 : C₀' * (200 * (β / (10^6 * (Δ_sp : ℝ) * C₀')) * H) = 200 * β / (10^6 * Δ_sp) * H := by
        field_simp; ring
      have hC2 : 200 * β / (10^6 * Δ_sp) ≤ (1 / 2 / 10^6 : ℝ) / T_u := by
        have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
        have hβs : β ≤ 1 / (10^36 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
          have hs_bd' : s ≤ 1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by rw [hC₀'_eq]; exact hs_bd
          have := mul_le_mul_of_nonneg_right hs_bd' (by norm_num : (0 : ℝ) ≤ 1 / 10^30)
          have heq : 1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u) * (1 / 10^30) = 1 / (10^36 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by ring
          linarith only [hsβ, this, heq]
        have hΔ1 : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
        have hC1' : (1 : ℝ) ≤ C₀' := by exact_mod_cast (show 1 ≤ C₀' by omega)
        rw [div_le_div_iff₀ (by positivity) hTu_pos]
        have h2' : 200 * β * T_u ≤ (200 / 10^36 : ℝ) := by
          have hge := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ1 (n := 2)) hC1'
          have hle1 : 1 / (10^36 * (Δ_sp : ℝ)^2 * C₀' * T_u) ≤ 1 / (10^36 * T_u) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
              have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 10^36 * T_u); linarith only [this])
          have h3 := mul_le_mul_of_nonneg_right (hβs.trans hle1) (by positivity : (0 : ℝ) ≤ 200 * T_u)
          have h4 : (1 : ℝ) / (10^36 * (T_u : ℝ)) * (200 * (T_u : ℝ)) = 200 / 10^36 := by
            have hne : (T_u : ℝ) ≠ 0 := hTu_pos.ne'
            have heq : (1 : ℝ) / (10^36 * (T_u : ℝ)) * (200 * (T_u : ℝ)) =
                (200 / 10^36) * ((T_u : ℝ)⁻¹ * (T_u : ℝ)) := by
              rw [one_div, mul_inv]; ring
            rw [heq, inv_mul_cancel₀ hne, mul_one]
          linarith only [h3, h4]
        have h3' := mul_le_mul_of_nonneg_right (by norm_num : (200 / 10^36 : ℝ) ≤ 1 / 2) hΔ_pos.le
        linarith only [h2', h3', hΔ1]
      have hC3 : C₀' * (200 * (Δ_sp : ℝ)) ≤ (1 / 2 / 10^6 : ℝ) * H / T_u := by
        have hΔs : (Δ_sp : ℝ) ≤ N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 := by
          have := Nat.cast_nonneg (α := ℝ) N₁; have := Nat.cast_nonneg (α := ℝ) U₁
          have := Nat.cast_nonneg (α := ℝ) B_dm; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
        have h1' : (Δ_sp : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) :=
          hΔs.trans (le_mul_of_one_le_right (by positivity) hJ1_ge1)
        have h2' := h1'.trans hC_ηρ
        have h3' : 200 * C₀' * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ)) ≤
            (200 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2)) * H := by
          have := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ 200 * C₀')
          have heq : 200 * C₀' * ((1 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H) =
              (200 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2)) * H := by
            simp only [div_eq_mul_inv, mul_inv, one_mul]
            calc 200 * (C₀' : ℝ) * ((10^11 : ℝ)⁻¹ * (β * ρ₂ * min η 1 * (((u : ℝ)⁻¹ * (T_u : ℝ)⁻¹ * (v₀ : ℝ)⁻¹ * ((Δ_sp : ℝ)^2)⁻¹) * (C₀' : ℝ)⁻¹)) * H)
                = (200 * (10^11 : ℝ)⁻¹ * (β * ρ₂ * min η 1 * ((u : ℝ)⁻¹ * (T_u : ℝ)⁻¹ * (v₀ : ℝ)⁻¹ * ((Δ_sp : ℝ)^2)⁻¹)) * H) * ((C₀' : ℝ) * (C₀' : ℝ)⁻¹) := by ring
              _ = _ := by rw [mul_inv_cancel₀ hC₀'_pos.ne', mul_one]
          exact (mul_le_mul_of_nonneg_left hC_ηρ (by positivity : (0 : ℝ) ≤ 200 * C₀')).trans_eq heq
        have h4' : (200 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2)) ≤ (1 / 2 / 10^6 : ℝ) / T_u := by
          have ha : β * ρ₂ * min η 1 ≤ 1 := mul_le_one₀ (mul_le_one₀ hβ1 hρ₂.le hρ₂_le1) hη1.le hη1_le1
          have hb : (1 : ℝ) ≤ (u : ℝ) * v₀ * (Δ_sp : ℝ)^2 := by
            have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
            have h2 : (1 : ℝ) ≤ v₀ := by exact_mod_cast (show 1 ≤ v₀ by omega)
            have h3 : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (one_le_pow₀ h3)
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hTu_pos]
          have hL := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 200 * T_u by positivity)
          have hR := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ (1 / 2 / 10^6 : ℝ) * 10^11 * T_u by positivity)
          linarith only [hL, hR]
        have h5' : 200 * C₀' * (Δ_sp : ℝ) ≤ 200 * C₀' * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
        have h4H := mul_le_mul_of_nonneg_right h4' hHR_pos.le
        have heqH : ((1 / 2 / 10^6 : ℝ) / T_u) * H = (1 / 2 / 10^6 : ℝ) * H / T_u := by ring
        linarith only [h3', h4H, h5', heqH]
      have hmul := mul_le_mul_of_nonneg_left hstep hC₀'_pos.le
      have hC2H := mul_le_mul_of_nonneg_right hC2 hHR_pos.le
      have heqH : ((1 / 2 / 10^6 : ℝ) / T_u) * H = (1 / 2 / 10^6 : ℝ) * H / T_u := by ring
      have heq1 : (1 / 2 / 10^6 : ℝ) * H / T_u + (1 / 2 / 10^6 : ℝ) * H / T_u = (1 / 10^6 : ℝ) * H / T_u := by ring
      linarith only [hmul, hC1, hC2H, hC3, heqH, heq1]
    have hC₀_rest : C₀' * ((((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) +
        2 * m G + 2 + U₁ + ∑ i : Fin U₁, (G.degree (sp i) : ℝ)) ≤ (9 / 10^6 : ℝ) * H / T_u := by
      have hm_part : (δ_dm + 2 * η_st + 2) * (m G : ℝ) ≤ 8.02 * ε * H := by
        have h1' : δ_dm + 2 * η_st + 2 ≤ 2.003 := by linarith only [hδ_ε, hη_ε, hε1]
        have h2' := mul_le_mul_of_nonneg_right (by norm_num : (2.003 : ℝ) * 4 ≤ 8.02) (show 0 ≤ ε * H by positivity)
        calc _ ≤ 2.003 * (m G : ℝ) := mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg _)
          _ ≤ 2.003 * (4 * ε * H) := mul_le_mul_of_nonneg_left hm_bd.2 (by norm_num)
          _ ≤ 8.02 * ε * H := by linarith only [h2']
      have hC₀_ε : C₀' * (8.02 * ε * H) ≤ (8.02 / 10^6 : ℝ) * H / T_u := by
        have h1' : C₀' * ε ≤ 1 / (10^6 * T_u) := by
          have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
          have hε_bd' : ε ≤ 1 / (10^6 * (C₀' : ℝ) * T_u) := by rw [hC₀'_eq]; exact hε_bd
          have := mul_le_mul_of_nonneg_left hε_bd' hC₀'_pos.le
          have heq : (C₀' : ℝ) * (1 / (10^6 * (C₀' : ℝ) * T_u)) = 1 / (10^6 * T_u) := by
            field_simp [hC₀'_pos.ne']; ring
          linarith only [this, heq]
        calc C₀' * (8.02 * ε * H) = 8.02 * (C₀' * ε) * H := by ring
          _ ≤ 8.02 * (1 / (10^6 * T_u)) * H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num)) hHR_pos.le
          _ = (8.02 / 10^6 : ℝ) * H / T_u := by ring
      have hC₀_const : C₀' * (2 * N₁ + 2 + U₁ : ℝ) ≤ (0.5 / 10^6 : ℝ) * H / T_u := by
        have hN : (2 * N₁ + 2 + U₁ : ℝ) ≤ 2 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
          have := Nat.cast_nonneg (α := ℝ) U₁; have := Nat.cast_nonneg (α := ℝ) Δ_sp
          have := Nat.cast_nonneg (α := ℝ) B_dm; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
        have h1' : (2 * N₁ + 2 + U₁ : ℝ) ≤ 2 * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ)) :=
          hN.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hJ1_ge1) (by norm_num))
        have h2' := mul_le_mul_of_nonneg_left (h1'.trans (mul_le_mul_of_nonneg_left hC_ηρ (by norm_num))) hC₀'_pos.le
        have heq : C₀' * (2 * ((1 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H)) =
            (2 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2)) * H := by
          field_simp [hC₀'_pos.ne']; ring
        have ha : β * ρ₂ * min η 1 ≤ 1 := mul_le_one₀ (mul_le_one₀ hβ1 hρ₂.le hρ₂_le1) hη1.le hη1_le1
        have hb : (1 : ℝ) ≤ (u : ℝ) * v₀ * (Δ_sp : ℝ)^2 := by
          have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
          have h2 : (1 : ℝ) ≤ v₀ := by exact_mod_cast (show 1 ≤ v₀ by omega)
          have h3 : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (one_le_pow₀ h3)
        have h3' : (2 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2)) ≤ (0.5 / 10^6 : ℝ) / T_u := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hTu_pos]
          have hL := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 2 * T_u by positivity)
          have hR := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ (0.5 / 10^6 : ℝ) * 10^11 * T_u by positivity)
          linarith only [hL, hR]
        have h3H := mul_le_mul_of_nonneg_right h3' hHR_pos.le
        have heqH : ((0.5 / 10^6 : ℝ) / T_u) * H = (0.5 / 10^6 : ℝ) * H / T_u := by ring
        linarith only [h2', heq, h3H, heqH]
      have hsum_le : (((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card : ℝ) +
          2 * m G + 2 + U₁ + ∑ i : Fin U₁, (G.degree (sp i) : ℝ) ≤
          8.02 * ε * H + (2 * N₁ + 2 + U₁ : ℝ) := by
        linarith only [hφ_start_bd, hsp_deg_sum, hm_part]
      have hmul := mul_le_mul_of_nonneg_left hsum_le hC₀'_pos.le
      have hsm := mul_le_mul_of_nonneg_right (by norm_num : (8.02 / 10^6 : ℝ) + 0.5 / 10^6 ≤ 9 / 10^6) (show (0 : ℝ) ≤ H / T_u by positivity)
      have heq_ε : (8.02 / 10^6 : ℝ) * H / T_u = (8.02 / 10^6) * (H / T_u) := by ring
      have heq_c : (0.5 / 10^6 : ℝ) * H / T_u = (0.5 / 10^6) * (H / T_u) := by ring
      have heq_9 : (9 / 10^6 : ℝ) * H / T_u = (9 / 10^6) * (H / T_u) := by ring
      linarith only [hmul, hC₀_ε, hC₀_const, hsm, heq_ε, heq_c, heq_9]
    have hmul := mul_le_mul_of_nonneg_left hbrk_bd hC₀'_pos.le
    have heq1 : (1 / 10^6 : ℝ) * H / T_u + (9 / 10^6 : ℝ) * H / T_u = (10 / 10^6 : ℝ) * H / T_u := by ring
    linarith only [h1, hmul, hC₀_MY, hC₀_rest, heq1]
  -- Construct `x₀` along the bare degree-2 path `w'`
  have ha₀_K : a₀ ∈ A.filter (fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u) := by
    have h0 := hw'path 0 (by exact Nat.mul_pos (by omega) (by omega))
    exact mem_filter.2 ⟨S_st.tipA, .inr ⟨w' 1, h0.2.1, hw'0 ▸ h0.1⟩⟩
  have hother : ∃ y ∈ A, y ≠ a₀ := by
    have h0 := hsp_all ⟨0, by omega⟩
    exact ⟨y_sp ⟨0, by omega⟩, h0.1, h0.2.1⟩
  have ha₀_deg : G.degree a₀ = 2 := by
    have h0 := hw'path 0 (by exact Nat.mul_pos (by omega) (by omega))
    rw [← hw'0]; exact h0.2.2.2
  have ⟨hRp_w1, ha₀_uniq⟩ := unique_a0_child R hzA hcl S_st.tipA ha₀_deg
    (hw'path 0 (by exact Nat.mul_pos (by omega) (by omega))).2.1 (hw'0 ▸ (hw'path 0 (by exact Nat.mul_pos (by omega) (by omega))).1) hother
  have hw'_Rp : ∀ k < (T_u + 2) * (2 * W + 1), R.p (w' (k + 1)) = w' k := fun k hk => by
    by_cases h0 : k = 0
    · subst h0; rw [hw'0]; exact hRp_w1
    · have hadj1 := (hw'path k hk).1
      have hadj0 := (hw'path (k - 1) (by omega)).1
      -- prove directly by induction from `hRp_w1`
      clear hadj1 hadj0 h0
      induction k with
      | zero => rw [hw'0]; exact hRp_w1
      | succ k ih =>
        have hprev := ih (by omega)
        refine (R.all (hw'path (k + 1) hk).1).resolve_left fun h => ?_
        have := hw'inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (hprev.symm.trans h)
        omega
  have hw'_not_sp : ∀ k, 1 ≤ k → k < (T_u + 2) * (2 * W + 1) → ∀ i : Fin U₁, w' k ≠ sp i := by
    intro k hk1 hk2 i heq
    obtain ⟨hyA, hya₀, _, hadj, _, _⟩ := hsp_all i
    rw [← heq] at hadj
    have hdegk : G.degree (w' k) = 2 := (hw'path k hk2).2.2.2
    have h1 : G.Adj (w' k) (w' (k - 1)) := by
      have := (hw'path (k - 1) (by omega)).1
      rw [show k - 1 + 1 = k by omega] at this; exact this.symm
    have h2 : G.Adj (w' k) (w' (k + 1)) := (hw'path k hk2).1
    have hne : w' (k - 1) ≠ w' (k + 1) := fun e => by
      have := hw'inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e; omega
    have hy_eq : y_sp i = w' (k - 1) ∨ y_sp i = w' (k + 1) := by
      refine Classical.byContradiction fun hc => ?_
      push_neg at hc
      have hsub : ({y_sp i, w' (k - 1), w' (k + 1)} : Finset (Fin n)) ⊆ G.neighborFinset (w' k) := by
        intro t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact (G.mem_neighborFinset _ _).2 hadj.symm
        rcases mem_insert.1 ht with rfl | ht
        · exact (G.mem_neighborFinset _ _).2 h1
        · rw [mem_singleton.1 ht]; exact (G.mem_neighborFinset _ _).2 h2
      have hc' := card_le_card hsub
      rw [card_insert_of_not_mem (by simp [hc.1, hc.2]), card_pair hne,
        card_neighborFinset_eq_degree, hdegk] at hc'
      omega
    rcases hy_eq with hy_eq | hy_eq
    · rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
      · exact hya₀ (hy_eq.trans hw'0)
      · have := (hw'path (k - 2) (by omega)).2.1
        rw [show k - 2 + 1 = k - 1 by omega] at this
        exact this (hy_eq ▸ hyA)
    · exact (hw'path k hk2).2.1 (hy_eq ▸ hyA)
  have hw'_not_fk : ∀ k, k + 33 ≤ (T_u + 2) * (2 * W + 1) → w' k ∉ Φ_fk := fun k hk hmem => by
    obtain ⟨v, hv, hmem'⟩ := mem_biUnion.1 hmem
    obtain ⟨c, -, heq⟩ := mem_image.1 hmem'
    simp only [fk_opt, dif_pos hv] at heq
    have hfar0 : ∀ p : G.Walk v (w' 0), 65 < p.length := fun p => by
      simpa using hfarA v hv a₀ S_st.tipA (p.copy rfl hw'0)
    exact (fk v hv).avoid_path65 (hYsub_deg v hv) hw'inj
      (fun j hj => ⟨(hw'path j hj).1, (hw'path j hj).2.2.2⟩) hfar0 hk heq
  obtain ⟨x₀, hx₀_up, hx₀_ef, hx₀_len⟩ := h_tail_unit (fun k => w' (k + 1))
    (hw'path 0 (Nat.mul_pos (by omega) (by omega))).2.1 (by rw [hRp_w1]; exact S_st.tipA) fun k hk => by
      have hkL : k + 2 + 33 ≤ (T_u + 2) * (2 * W + 1) := by
        calc k + 2 + 33 ≤ T_u * (2 * W + 1) + 35 := by omega
          _ ≤ T_u * (2 * W + 1) + 2 * (2 * W + 1) := Nat.add_le_add_left (by omega) _
          _ = (T_u + 2) * (2 * W + 1) := by ring
      refine ⟨(hw'path (k + 1) (by omega)).2.1, ?_, hw'_Rp (k + 1) (by omega)⟩
      intro hmem
      obtain ⟨-, hnotA, h1 | ⟨w, hwA, hwne, hwp⟩ | h3 | h4⟩ := mem_filter.1 hmem
      · rw [hw'_Rp (k + 1) (by omega)] at h1
        exact (hw'path k (by omega)).2.1 h1
      · rw [hw'_Rp (k + 1) (by omega)] at hwp
        have hdegk : G.degree (w' (k + 1)) = 2 := (hw'path (k + 1) (by omega)).2.2.2
        have ha1 : G.Adj (w' (k + 1)) (w' k) := (hw'path k (by omega)).1.symm
        have ha2 : G.Adj (w' (k + 1)) (w' (k + 2)) := (hw'path (k + 1) (by omega)).1
        have hwa : G.Adj (w' (k + 1)) w := (hwp ▸ R.step w (fun e => hwA (e ▸ hzA))).symm
        have hne : w' k ≠ w' (k + 2) := fun e => by
          have := hw'inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e; omega
        have hwk : w = w' k := by
          refine Classical.byContradiction fun hc => ?_
          have hsub : ({w, w' k, w' (k + 2)} : Finset (Fin n)) ⊆ G.neighborFinset (w' (k + 1)) := by
            intro t ht
            rcases mem_insert.1 ht with rfl | ht
            · exact (G.mem_neighborFinset _ _).2 hwa
            rcases mem_insert.1 ht with rfl | ht
            · exact (G.mem_neighborFinset _ _).2 ha1
            · rw [mem_singleton.1 ht]; exact (G.mem_neighborFinset _ _).2 ha2
          have hc' := card_le_card hsub
          rw [card_insert_of_not_mem (by simp [hc, hwne]), card_pair hne,
            card_neighborFinset_eq_degree, hdegk] at hc'
          omega
        subst hwk
        have hdec := R.decrease (w' (k + 1)) (fun e => (hw'path k (by omega)).2.1 (e ▸ hzA))
        have hdec' := R.decrease (w' k) (fun e => hwA (e ▸ hzA))
        rw [hw'_Rp k (by omega)] at hdec
        rw [hwp] at hdec'
        omega
      · rcases mem_union.1 h3 with h3 | h3
        · exact hw'_not_fk (k + 2) hkL h3
        · obtain ⟨i, -, hi⟩ := mem_image.1 h3
          exact hw'_not_sp (k + 2) (by omega) (by omega) i hi.symm
      · have h4' : R.p (w' (k + 1 + 1)) ∈ Φ := h4
        rw [hw'_Rp (k + 1) (by omega)] at h4'
        rcases mem_union.1 h4' with h4'' | h4''
        · exact hw'_not_fk (k + 1) (by omega) h4''
        · obtain ⟨i, -, hi⟩ := mem_image.1 h4''
          exact hw'_not_sp (k + 1) (by omega) (by omega) i hi.symm
  rw [hRp_w1] at hx₀_up
  have hx₀_uniq : ∀ x, U.up x = .inl a₀ → x = x₀ := fun x hx => by
    have h1 := U.lkA x a₀ hx
    have h2 : U.e x false = w' 1 := ha₀_uniq (U.e x false) (U.out (U.first_mem x)) h1.2
    exact Classical.byContradiction fun hne => U.disj_C hne (U.first_mem x) (h2.trans hx₀_ef.symm ▸ U.first_mem x₀)
  -- Contact values and spike units `su`
  obtain ⟨ct_u, hct_u, hct_bd⟩ := S_st.values U hx₀_uniq
  have hsu_ex : ∀ i : Fin U₁, ∃ x : X, U.C x = [sp i] := fun i =>
    h_sing_Φ (sp i) (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) (hsp_all i).2.2.1
  choose su hsu_C using hsu_ex
  have hsu_len : ∀ i, (U.C (su i)).length = 1 := fun i => by rw [hsu_C i]; rfl
  have hsu_inj : Function.Injective su := fun i j hij =>
    hsp_inj (by
      have h1 : sp i ∈ U.C (su i) := by rw [hsu_C i]; simp
      rw [hij, hsu_C j, List.mem_singleton] at h1; exact h1)
  have hsu_up' : ∀ i : Fin U₁, U.up (su i) = .inl (y_sp i) := fun i =>
    U.up_of_sing_adj_A hG R hzA hcl (by rw [hsu_C i]; simp) (hsp_all i).1 (hsp_all i).2.2.2.1
  have hsu_ne_x₀ : ∀ i : Fin U₁, su i ≠ x₀ := fun i e => by
    have h1 := hsu_up' i; rw [e, hx₀_up] at h1
    exact (hsp_all i).2.1 (Sum.inl.inj h1).symm
  have hsu_ct : ∀ i : Fin U₁, ct_u (su i) = ct_sp i.1 := fun i => by
    have h1 := hct_u (su i) (y_sp i) (hsu_ne_x₀ i) (hsu_up' i)
    have h2 := (hsp_all i).2.2.2.2.2
    have hmul : (2 * W + 1 : ℤ) * (ct_u (su i) - ct_sp i.1) = 0 := by
      simp only [ct_sp, dif_pos i.2]; linarith
    rcases mul_eq_zero.1 hmul with h | h <;> omega
  -- `X₀_core` and `cut_close`
  let X₀_core : Finset X :=
    ({x₀} ∪ univ.filter fun x : X => ∃ a, U.up x = .inl a) ∪
    ((univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)) ∪
     univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card)
  have hX₀_card : (X₀_core.card : ℝ) ≤
      1 + (δ_dm * m G + η_st * m G + 2 * N₁) + η_st * m G + tailMass G ∅ J / (J + 1 : ℝ) := by
    have c1 : (univ.filter fun x : X => ∃ a, U.up x = .inl a).card ≤
        ((A.biUnion fun v => G.neighborFinset v).filter (· ∉ A)).card := by
      refine card_le_card_of_injOn (fun x => U.e x false) (fun x hx => ?_) (fun x _ x' _ heq => ?_)
      · obtain ⟨a, ha⟩ := (mem_filter.1 hx).2
        obtain ⟨haA, hadj⟩ := U.lkA x a ha
        exact mem_filter.2 ⟨mem_biUnion.2 ⟨a, haA, (G.mem_neighborFinset _ _).2 hadj⟩, U.out (U.first_mem x)⟩
      · dsimp only at heq
        exact Classical.byContradiction fun hne => U.disj_C hne (U.first_mem x) (heq ▸ U.first_mem x')
    have c2 : (univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)).card ≤ ∑ i : Fin U₁, G.degree (sp i) := by
      have hsub : (univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)) ⊆
          univ.biUnion fun i : Fin U₁ => univ.filter fun x => U.up x = .inr (su i) := fun x hx => by
        obtain ⟨i, hi⟩ := (mem_filter.1 hx).2
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
      have he : U.e (su i) true = sp i := by
        obtain ⟨l, hl⟩ := U.xl (su i); rw [hsu_C i] at hl
        simpa using (congrArg List.getLast? hl).symm
      rw [← he]; exact U.parent_deg (su i)
    have c3 : ((univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card).card : ℝ) ≤
        tailMass G ∅ J / (J + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast count_high_deg_units U hJ2
    have hnat : X₀_core.card ≤ 1 + (univ.filter fun x : X => ∃ a, U.up x = .inl a).card +
        (univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)).card +
        (univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card).card := by
      have a1 := card_union_le ({x₀} ∪ univ.filter fun x : X => ∃ a, U.up x = .inl a)
        ((univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)) ∪
         univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card)
      have a2 := card_union_le {x₀} (univ.filter fun x : X => ∃ a, U.up x = .inl a)
      have a3 := card_union_le (univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i))
        (univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card)
      rw [card_singleton] at a2
      dsimp only [X₀_core] at *; omega
    have hR : (X₀_core.card : ℝ) ≤ 1 + ((univ.filter fun x : X => ∃ a, U.up x = .inl a).card : ℝ) +
        ((univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)).card : ℝ) +
        ((univ.filter fun y : X => J < (univ.filter fun x => U.up x = .inr y).card).card : ℝ) := by
      exact_mod_cast hnat
    have c1R : ((univ.filter fun x : X => ∃ a, U.up x = .inl a).card : ℝ) ≤ δ_dm * m G + η_st * m G + 2 * N₁ :=
      (Nat.cast_le.2 c1).trans hφ_start_bd
    have c2R : ((univ.filter fun x : X => ∃ i : Fin U₁, U.up x = .inr (su i)).card : ℝ) ≤ η_st * m G :=
      (Nat.cast_le.2 c2).trans (by simpa only [Nat.cast_sum] using hsp_deg_sum)
    linarith
  let par_X : X → Option X := fun x => match U.up x with | .inl _ => none | .inr y => some y
  have hpar_rk : ∀ x y, par_X x = some y → U.rk y < U.rk x := fun x y h => by
    dsimp only [par_X] at h
    rcases hu : U.up x with a | y'
    · rw [hu] at h; cases h
    · rw [hu] at h; cases h; exact U.dec x y hu
  obtain ⟨X_cut, hX₀_sub, hXcut_le, hXcut_tight, pc, hpc_eq, hpc_sz⟩ := hcut par_X U.rk hpar_rk X₀_core
  -- `|X| ≤ 2 * H` (in fact `|X| ≤ H + 1`)
  have hcardX_le : (Fintype.card X : ℝ) ≤ 2 * H := by
    have htot := U.total S_st
    have h1 : (Fintype.card X : ℤ) ≤ ∑ x : X, ((U.C x).length : ℤ) := by
      rw [← card_univ, card_eq_sum_ones]; push_cast
      exact sum_le_sum fun x _ => by exact_mod_cast List.length_pos_of_mem (U.first_mem x)
    have h2 : 2 * e ≤ (W : ℤ) := by linarith only [hsh.he', hsh.he]
    have h3 : (∑ x : X, ((U.C x).length : ℤ)) ≤ 2 * H * (2 * W + 1) := by
      rw [htot]
      have heW : 2 * e ≤ (H : ℤ) * (2 * W + 1) := h2.trans (by
        have hH1 : (1 : ℤ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
        calc (W : ℤ) ≤ 2 * W + 1 := by omega
          _ = 1 * (2 * W + 1) := (one_mul _).symm
          _ ≤ (H : ℤ) * (2 * W + 1) := mul_le_mul_of_nonneg_right hH1 (by omega))
      linarith only [heW]
    have h4 : (Fintype.card X : ℤ) ≤ 2 * H * (2 * W + 1) := h1.trans h3
    have hlg_cnt : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length).card : ℝ) ≤ 2 * H / T_u := by
      have s1 : (univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length).card * (T_u * (2 * W + 1)) ≤
          ∑ x : X, (U.C x).length := by
        calc _ = ∑ _x ∈ univ.filter (fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length), (T_u * (2 * W + 1)) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ univ.filter (fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length), (U.C x).length :=
              sum_le_sum fun x hx => (mem_filter.1 hx).2
          _ ≤ ∑ x : X, (U.C x).length := sum_le_sum_of_subset (subset_univ _)
      have s2 : (∑ x : X, ((U.C x).length : ℝ)) ≤ 2 * H * (2 * W + 1) := by exact_mod_cast h3
      have s1R : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length).card : ℝ) * (T_u * (2 * W + 1)) ≤
          ∑ x : X, ((U.C x).length : ℝ) := by exact_mod_cast s1
      rw [le_div_iff₀ hTu_pos]
      have hWpos : (0 : ℝ) < 2 * W + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) W]
      have hmul' : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length).card : ℝ) * T_u * (2 * W + 1) ≤ (2 * H) * (2 * W + 1) := by
        rw [mul_assoc]; exact s1R.trans s2
      exact le_of_mul_le_mul_right hmul' hWpos
    have hsp_eq := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset X))
      (fun x => T_u * (2 * W + 1) ≤ (U.C x).length)
    have hneg : (univ.filter fun x : X => ¬ T_u * (2 * W + 1) ≤ (U.C x).length) =
        univ.filter fun x : X => (U.C x).length < T_u * (2 * W + 1) := by ext x; simp [not_le]
    rw [hneg, card_univ] at hsp_eq
    have hspR : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length).card : ℝ) +
        ((univ.filter fun x : X => (U.C x).length < T_u * (2 * W + 1)).card : ℝ) = Fintype.card X := by
      exact_mod_cast hsp_eq
    have hTu2 : (2 : ℝ) ≤ T_u := by exact_mod_cast (show 2 ≤ T_u by omega)
    have : 2 * (H : ℝ) / T_u ≤ H := (div_le_iff₀ hTu_pos).2 (by
      have := mul_le_mul_of_nonneg_left hTu2 hHR_pos.le; linarith only [this])
    have : (10 / 10^6 : ℝ) * H / T_u ≤ H := (div_le_iff₀ hTu_pos).2 (by
      have := mul_le_mul_of_nonneg_left (show (10 / 10^6 : ℝ) ≤ T_u by linarith only [hTu2]) hHR_pos.le; linarith only [this])
    linarith only [hspR, hlg_cnt, h_nonlg_le, ‹2 * (H : ℝ) / T_u ≤ H›, ‹(10 / 10^6 : ℝ) * H / T_u ≤ H›]
  -- Bound `(J + 1) * X_cut.card + 2 * tailMass G ∅ J`
  have hXcut_bd : ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) ≤
      min (0.001 * β * H) (min (η * b' / 40) (ρ₂ * b' / 10^10)) := by
    have h1 : ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) ≤
        2 * (J + 1 : ℝ) * ((δ_dm + 2 * η_st) * m G + 2 * N₁ + 1) +
        4 * tailMass G ∅ J + 2 * (J + 1 : ℝ) * β_cut * H + (J + 1 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hXcut_le (by positivity : (0 : ℝ) ≤ J + 1)
      have hm2 := mul_le_mul_of_nonneg_left hX₀_card (by positivity : (0 : ℝ) ≤ 2 * (J + 1 : ℝ))
      have hc1 : (2 * (J + 1 : ℝ)) * (tailMass G ∅ J / (J + 1 : ℝ)) = 2 * tailMass G ∅ J := by
        field_simp [show (J : ℝ) + 1 ≠ 0 by positivity]; ring
      have hc2 : (J + 1 : ℝ) * (β_cut * (Fintype.card X : ℝ)) ≤ 2 * (J + 1 : ℝ) * β_cut * H := by
        have := mul_le_mul_of_nonneg_left hcardX_le (by positivity : (0 : ℝ) ≤ (J + 1 : ℝ) * β_cut)
        linarith only [this]
      linarith only [hm1, hm2, hc1, hc2]
    have hsum_coef : 2 * (J + 1 : ℝ) * (δ_dm + 2 * η_st) * (4 * ε) + 4 * δ_J * (4 * ε) + 2 * (J + 1 : ℝ) * β_cut ≤
        26 * (J + 1 : ℝ) * β_cut + 16 * δ_J := by
      have hdmη : δ_dm + 2 * η_st ≤ 3 * β_cut := by linarith only [hδdm1, hηst]
      have hp1 : 2 * (J + 1 : ℝ) * (δ_dm + 2 * η_st) * (4 * ε) ≤ 24 * (J + 1 : ℝ) * β_cut := by
        calc _ ≤ 2 * (J + 1 : ℝ) * (3 * β_cut) * 4 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdmη (by positivity)) (by linarith only [hε1]) (by positivity) (by positivity)
          _ = 24 * (J + 1 : ℝ) * β_cut := by ring
      have hp2 : 4 * δ_J * (4 * ε) ≤ 16 * δ_J := by
        have := mul_le_mul_of_nonneg_left hε1 hδJ0.le; linarith only [this]
      have hnn : (0 : ℝ) ≤ (J + 1 : ℝ) * β_cut := by positivity
      linarith only [hp1, hp2, hnn]
    have h2 : ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) ≤
        (26 * (J + 1 : ℝ) * β_cut + 16 * δ_J) * H +
        4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) := by
      have htm := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 4)
      have hdm := mul_le_mul_of_nonneg_left hm_bd.2 (by rw [hηst]; positivity : (0 : ℝ) ≤ 2 * (J + 1 : ℝ) * (δ_dm + 2 * η_st))
      have hdJ := mul_le_mul_of_nonneg_left hm_bd.2 (by positivity : (0 : ℝ) ≤ 4 * δ_J)
      have hcH := mul_le_mul_of_nonneg_right hsum_coef hHR_pos.le
      have hN : (2 * (2 * N₁ + 1) + 1 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
        have := Nat.cast_nonneg (α := ℝ) U₁; have := Nat.cast_nonneg (α := ℝ) Δ_sp
        have := Nat.cast_nonneg (α := ℝ) B_dm; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
      have hNJ := mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ J + 1)
      linarith only [h1, htm, hdm, hdJ, hcH, hNJ]
    have hconst_le : 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
        min (0.0001 * β * H) (min (η * b' / 80) (ρ₂ * b' / (2 * 10^10))) := by
      have hb'_lo : (H : ℝ) / (26 * u) ≤ b' := (div_le_iff₀ (by positivity)).2 (by exact_mod_cast (by linarith only [hH_b'.2] : H ≤ b' * (26 * u)))
      have h1_u : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have h1_Tu : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
      have h1_v0 : (1 : ℝ) ≤ v₀ := by exact_mod_cast (show 1 ≤ v₀ by omega)
      have hq_Tv : (1 : ℝ) ≤ (T_u : ℝ) * v₀ * ((Δ_sp : ℝ)^2 * C₀') :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1_Tu h1_v0) hΔC_ge1
      have ha1 : (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H ≤ 0.0001 * β * H := by
        have hp : ρ₂ * min η 1 ≤ 1 := mul_le_one₀ hρ₂_le1 hη1.le hη1_le1
        have hq : (1 : ℝ) ≤ (u : ℝ) * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀' := by
          have := one_le_mul_of_one_le_of_one_le h1_u hq_Tv; linarith only [this]
        have hd : ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') ≤ 1 :=
          (div_le_one (by positivity)).2 (hp.trans hq)
        have hd' : (4 / 10^11 : ℝ) * (β * (ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀'))) * H ≤
            (4 / 10^11 : ℝ) * β * H := by
          have := mul_le_mul_of_nonneg_left hd hβ.le
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 4 / 10^11)) hHR_pos.le
          linarith only [this]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (4 / 10^11 : ℝ) ≤ 0.0001) (show 0 ≤ β * H by positivity)
        have heq : (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H =
            (4 / 10^11 : ℝ) * (β * (ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀'))) * H := by ring
        linarith only [heq, hd', hsm]
      have ha2 : (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H ≤ η * b' / 80 := by
        have hp : β * ρ₂ ≤ 1 := mul_le_one₀ hβ1 hρ₂.le hρ₂_le1
        have hd : β * ρ₂ / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') ≤ 1 :=
          (div_le_one (by positivity)).2 (hp.trans (by linarith only [hq_Tv]))
        have hη_le : min η 1 ≤ η := min_le_left _ _
        have hstep : (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H ≤
            (4 / 10^11 : ℝ) * η * (H / u) := by
          have hm1 : (β * ρ₂ / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * min η 1 ≤ η :=
            (mul_le_mul hd hη_le hη1.le zero_le_one).trans_eq (one_mul η)
          calc (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H
              = (4 / 10^11 : ℝ) * ((β * ρ₂ / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * min η 1 * (H / u)) := by ring
            _ ≤ (4 / 10^11 : ℝ) * (η * (H / u)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 (div_nonneg hHR_pos.le huR.le)) (by norm_num)
            _ = (4 / 10^11 : ℝ) * η * (H / u) := by ring
        have hb' : η * (H / u) ≤ 26 * η * b' := by
          have := mul_le_mul_of_nonneg_left hb'_lo (show (0 : ℝ) ≤ 26 * η by positivity)
          have heq : 26 * η * ((H : ℝ) / (26 * u)) = η * (H / u) := by field_simp; ring
          linarith only [this, heq]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (4 / 10^11 : ℝ) * 26 ≤ 1 / 80) (show 0 ≤ η * b' by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 4 / 10^11)
        linarith only [hstep, hstep2, hsm]
      have ha3 : (4 / 10^13 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H ≤ ρ₂ * b' / (2 * 10^10) := by
        have hp : β * min η 1 ≤ 1 := mul_le_one₀ hβ1 hη1.le hη1_le1
        have hd : β * min η 1 / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') ≤ 1 :=
          (div_le_one (by positivity)).2 (hp.trans (by linarith only [hq_Tv]))
        have hstep : (4 / 10^13 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H ≤
            (4 / 10^13 : ℝ) * ρ₂ * (H / u) := by
          have hm1 : (β * min η 1 / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * ρ₂ ≤ ρ₂ :=
            (mul_le_mul_of_nonneg_right hd hρ₂.le).trans_eq (one_mul ρ₂)
          calc (4 / 10^13 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H
              = (4 / 10^13 : ℝ) * ((β * min η 1 / (T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * ρ₂ * (H / u)) := by ring
            _ ≤ (4 / 10^13 : ℝ) * (ρ₂ * (H / u)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 (div_nonneg hHR_pos.le huR.le)) (by norm_num)
            _ = (4 / 10^13 : ℝ) * ρ₂ * (H / u) := by ring
        have hb' : ρ₂ * (H / u) ≤ 26 * ρ₂ * b' := by
          have := mul_le_mul_of_nonneg_left hb'_lo (show (0 : ℝ) ≤ 26 * ρ₂ by positivity)
          have heq : 26 * ρ₂ * ((H : ℝ) / (26 * u)) = ρ₂ * (H / u) := by field_simp; ring
          linarith only [this, heq]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (4 / 10^13 : ℝ) * 26 ≤ 1 / (2 * 10^10)) (show 0 ≤ ρ₂ * b' by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 4 / 10^13)
        linarith only [hstep, hstep2, hsm]
      have h4C : 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
          (4 / 10^11 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H := by
        have := mul_le_mul_of_nonneg_left hC_ηρ (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [this]
      have h4C13 : 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) ≤
          (4 / 10^13 : ℝ) * (β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀')) * H := by
        have := mul_le_mul_of_nonneg_left hC_ηρ_13 (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [this]
      exact le_min (h4C.trans ha1) (le_min (h4C.trans ha2) (h4C13.trans ha3))
    -- Also bound `26 * (J + 1) * β_cut + 16 * δ_J`
    have hmain_le : (26 * (J + 1 : ℝ) * β_cut + 16 * δ_J) * H ≤
        min (0.0001 * β * H) (min (η * b' / 80) (ρ₂ * b' / (2 * 10^10))) := by
      have hb'_lo : (H : ℝ) / (26 * u) ≤ b' := (div_le_iff₀ (by positivity)).2 (by exact_mod_cast (by linarith only [hH_b'.2] : H ≤ b' * (26 * u)))
      have hb1 : (J + 1 : ℝ) * β_cut ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
        have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
        have h0 : β_cut ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u * (J + 1 : ℝ)) := by
          rw [hC₀'_eq]; exact hβcut_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
        have heq : (J + 1 : ℝ) * (β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u * (J + 1 : ℝ))) =
            β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by field_simp [show (J : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ J + 1), heq]
      have hd1 : δ_J ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
        have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
        rw [hC₀'_eq]; exact hδJ_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hb2 : (J + 1 : ℝ) * β_cut ≤ min η 1 / (10^6 * u) := by
        have h0 : β_cut ≤ min η 1 / (10^6 * u * (J + 1 : ℝ)) :=
          hβcut_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have heq : (J + 1 : ℝ) * (min η 1 / (10^6 * u * (J + 1 : ℝ))) = min η 1 / (10^6 * u) := by
          rw [mul_div_assoc', mul_comm (10^6 * (u : ℝ)) ((J : ℝ) + 1)]
          exact mul_div_mul_left (min η 1) (10^6 * (u : ℝ)) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ J + 1), heq]
      have hd2 : δ_J ≤ min η 1 / (10^6 * u) :=
        hδJ_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hb3 : (J + 1 : ℝ) * β_cut ≤ ρ₂ / (10^14 * u) := by
        have h0 : β_cut ≤ ρ₂ / (10^14 * u * (J + 1 : ℝ)) :=
          hβcut_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have heq : (J + 1 : ℝ) * (ρ₂ / (10^14 * u * (J + 1 : ℝ))) = ρ₂ / (10^14 * u) := by
          rw [mul_div_assoc', mul_comm (10^14 * (u : ℝ)) ((J : ℝ) + 1)]
          exact mul_div_mul_left ρ₂ (10^14 * (u : ℝ)) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ J + 1), heq]
      have hd3 : δ_J ≤ ρ₂ / (10^14 * u) :=
        hδJ_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      refine le_min ?_ (le_min ?_ ?_)
      · have hpos : β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) ≤ β / 10^10 :=
          div_le_div_of_nonneg_left hβ.le (by norm_num) (by
            have h1_Tu : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
            have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hΔC_ge1 h1_Tu) (by norm_num : (0 : ℝ) ≤ 10^10)
            linarith only [this])
        have hsum : 26 * (J + 1 : ℝ) * β_cut + 16 * δ_J ≤ 42 * (β / 10^10) := by linarith only [hb1, hd1, hpos]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (42 : ℝ) / 10^10 ≤ 0.0001) (show 0 ≤ β * H by positivity)
        have hstep := mul_le_mul_of_nonneg_right hsum hHR_pos.le
        linarith only [hstep, hsm]
      · have hη_le : min η 1 ≤ η := min_le_left _ _
        have hsum : 26 * (J + 1 : ℝ) * β_cut + 16 * δ_J ≤ 42 * (η / (10^6 * u)) := by
          have := div_le_div_of_nonneg_right hη_le (by positivity : (0 : ℝ) ≤ 10^6 * u)
          linarith only [hb2, hd2, this]
        have hstep : (26 * (J + 1 : ℝ) * β_cut + 16 * δ_J) * H ≤ (42 / 10^6 : ℝ) * η * (H / u) := by
          calc _ ≤ 42 * (η / (10^6 * u)) * H := mul_le_mul_of_nonneg_right hsum hHR_pos.le
            _ = (42 / 10^6 : ℝ) * η * (H / u) := by ring
        have hb' : η * (H / u) ≤ 26 * η * b' := by
          have := mul_le_mul_of_nonneg_left hb'_lo (show (0 : ℝ) ≤ 26 * η by positivity)
          have heq : 26 * η * ((H : ℝ) / (26 * u)) = η * (H / u) := by field_simp; ring
          linarith only [this, heq]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (42 / 10^6 : ℝ) * 26 ≤ 1 / 80) (show 0 ≤ η * b' by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 42 / 10^6)
        linarith only [hstep, hstep2, hsm]
      · have hstep : (26 * (J + 1 : ℝ) * β_cut + 16 * δ_J) * H ≤ (42 / 10^14 : ℝ) * ρ₂ * (H / u) := by
          calc _ ≤ 42 * (ρ₂ / (10^14 * u)) * H := mul_le_mul_of_nonneg_right (by linarith only [hb3, hd3]) hHR_pos.le
            _ = (42 / 10^14 : ℝ) * ρ₂ * (H / u) := by ring
        have hb' : ρ₂ * (H / u) ≤ 26 * ρ₂ * b' := by
          have := mul_le_mul_of_nonneg_left hb'_lo (show (0 : ℝ) ≤ 26 * ρ₂ by positivity)
          have heq : 26 * ρ₂ * ((H : ℝ) / (26 * u)) = ρ₂ * (H / u) := by field_simp; ring
          linarith only [this, heq]
        have hsm := mul_le_mul_of_nonneg_right (by norm_num : (42 / 10^14 : ℝ) * 26 ≤ 1 / (2 * 10^10)) (show 0 ≤ ρ₂ * b' by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 42 / 10^14)
        linarith only [hstep, hstep2, hsm]
    refine le_min ?_ (le_min ?_ ?_) <;>
      linarith only [h2, hconst_le, hmain_le,
        show (0 : ℝ) ≤ β * H by positivity,
        min_le_left (0.0001 * β * H) (min (η * b' / 80) (ρ₂ * b' / (2 * 10^10))),
        (min_le_right (0.0001 * β * H) (min (η * b' / 80) (ρ₂ * b' / (2 * 10^10)))).trans (min_le_left _ _),
        (min_le_right (0.0001 * β * H) (min (η * b' / 80) (ρ₂ * b' / (2 * 10^10)))).trans (min_le_right _ _)]
  -- Also tight bound on `X_cut.card` (with `/ T_u`!) for `h_nonrow_sh_units` and `M_Y`
  have hXcut_MY : (X_cut.card : ℝ) ≤ 0.00001 * (β / ((Δ_sp : ℝ)^2 * C₀' * T_u)) * H := by
    have h1 : (X_cut.card : ℝ) ≤ 2 * (δ_dm + 2 * η_st) * (4 * ε * H) +
        2 * (2 * N₁ + 1) + 2 * δ_J * (4 * ε * H) + 2 * β_cut * H + 1 := by
      have htm : tailMass G ∅ J / (J + 1 : ℝ) ≤ tailMass G ∅ J :=
        div_le_self (Nat.cast_nonneg _) hJ1_ge1
      have hcardX : β_cut * (Fintype.card X : ℝ) ≤ 2 * β_cut * H := by
        have := mul_le_mul_of_nonneg_left hcardX_le hβcut0.le; linarith only [this]
      have hdm := mul_le_mul_of_nonneg_left hm_bd.2 (by rw [hηst]; positivity : (0 : ℝ) ≤ 2 * (δ_dm + 2 * η_st))
      have hdJ := mul_le_mul_of_nonneg_left hm_bd.2 (by positivity : (0 : ℝ) ≤ 2 * δ_J)
      linarith only [hXcut_le, hX₀_card, htm, hcardX, htail, hdm, hdJ]
    have hcoef : 2 * (δ_dm + 2 * η_st) * (4 * ε) + 2 * δ_J * (4 * ε) + 2 * β_cut ≤
        26 * β_cut + 8 * δ_J := by
      have hdmη : δ_dm + 2 * η_st ≤ 3 * β_cut := by linarith only [hδdm1, hηst]
      have hp1 : 2 * (δ_dm + 2 * η_st) * (4 * ε) ≤ 24 * β_cut := by
        calc _ ≤ 2 * (3 * β_cut) * 4 := by
              refine mul_le_mul (by linarith only [hdmη]) (by linarith only [hε1]) (by positivity) (by positivity)
          _ = 24 * β_cut := by ring
      have hp2 : 2 * δ_J * (4 * ε) ≤ 8 * δ_J := by
        have := mul_le_mul_of_nonneg_left hε1 hδJ0.le; linarith only [this]
      linarith only [hp1, hp2]
    have hb1 : β_cut ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
      have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
      have h0 : β_cut ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u * (J + 1 : ℝ)) := by
        rw [hC₀'_eq]; exact hβcut_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact h0.trans (div_le_div_of_nonneg_left hβ.le (by positivity)
        (le_mul_of_one_le_right (show (0 : ℝ) ≤ 10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u by positivity) hJ1_ge1))
    have hd1 : δ_J ≤ β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
      have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
      rw [hC₀'_eq]; exact hδJ_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hconst : (2 * (2 * N₁ + 1) + 1 : ℝ) ≤ (4 / 10^11 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀' * T_u)) * H := by
      have hN : (2 * (2 * N₁ + 1) + 1 : ℝ) ≤ 4 * (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
        have := Nat.cast_nonneg (α := ℝ) U₁; have := Nat.cast_nonneg (α := ℝ) Δ_sp
        have := Nat.cast_nonneg (α := ℝ) B_dm; have := Nat.cast_nonneg (α := ℝ) C₀'; linarith
      have h1' : (2 * (2 * N₁ + 1) + 1 : ℝ) ≤ 4 * ((N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ)) :=
        hN.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hJ1_ge1) (by norm_num))
      have h2' := h1'.trans (mul_le_mul_of_nonneg_left hC_ηρ (by norm_num))
      have hp : ρ₂ * min η 1 ≤ 1 := mul_le_one₀ hρ₂_le1 hη1.le hη1_le1
      have hq : (1 : ℝ) ≤ (u : ℝ) * v₀ :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu) (by exact_mod_cast (show 1 ≤ v₀ by omega))
      have hdiv : β * ρ₂ * min η 1 / (u * T_u * v₀ * (Δ_sp : ℝ)^2 * C₀') ≤ β / ((Δ_sp : ℝ)^2 * C₀' * T_u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hL := mul_le_mul_of_nonneg_left hp (show 0 ≤ β * ((Δ_sp : ℝ)^2 * C₀' * T_u) by positivity)
        have hR := mul_le_mul_of_nonneg_left hq (show 0 ≤ β * ((Δ_sp : ℝ)^2 * C₀' * T_u) by positivity)
        linarith only [hL, hR]
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4 / 10^11)) hHR_pos.le
      linarith only [h2', h3']
    have hmain := mul_le_mul_of_nonneg_right (by linarith only [hcoef, hb1, hd1] :
      2 * (δ_dm + 2 * η_st) * (4 * ε) + 2 * δ_J * (4 * ε) + 2 * β_cut ≤ 34 * (β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u))) hHR_pos.le
    have heq : 34 * (β / (10^10 * (Δ_sp : ℝ)^2 * C₀' * T_u)) * H = (34 / 10^10 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀' * T_u)) * H := by ring
    have hsm := mul_le_mul_of_nonneg_right (by norm_num : (34 / 10^10 : ℝ) + 4 / 10^11 ≤ 0.00001) (show 0 ≤ (β / ((Δ_sp : ℝ)^2 * C₀' * T_u)) * H by positivity)
    linarith only [h1, hmain, heq, hconst, hsm]
  -- Clean bundles `K_bun` and fork units `cu`
  let K_bun : ℕ := ∑ j : Fin mJ, bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j.1
  have hKbun_le : (K_bun : ℝ) ≤ ρ₂ * H := by
    have hb'_pos : 0 < b' := by
      have h1 := hH_b'.2; have h2 := hQH.1
      rcases Nat.eq_zero_or_pos b' with rfl | hp
      · simp at h1; omega
      · exact hp
    have h1 := sum_bn_le_rho (U := 2 * U₁) (b' := b') (j₀ := j₀) (mJ := mJ) (ρ₂ := ρ₂) (X₀ := X₀) (X₁ := X₁) (u := u)
      (by omega) hb'_pos hρ₂ hρ₂1 hX0 hX1 hu1
    have h2 : ((20 * u * b' : ℕ) : ℝ) ≤ H := by exact_mod_cast hH_b'.1
    push_cast at h2
    have hK_R : (K_bun : ℝ) = ∑ j : Fin mJ, (bn (k3 j₀ ρ₂) X₀ X₁ (2 * U₁) b' j.1 : ℝ) := by exact_mod_cast rfl
    rw [hK_R]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hρ₂.le)
  have hbun_fit_MY : 8 * K_bun + 2 * X_cut.card ≤ M_Y := by
    have h1 : 8 * (K_bun : ℝ) ≤ (β / (10^7 * (Δ_sp : ℝ)^2 * C₀')) * H := by
      have hρ_bd : ρ₂ ≤ β / (10^72 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by
        have hsq : (β * s)^2 ≤ β * s := by
          have h1' : β * s ≤ 1 := mul_le_one₀ hβ1 hs0.le hs1
          calc (β * s)^2 = (β * s) * (β * s) := sq _
            _ ≤ 1 * (β * s) := mul_le_mul_of_nonneg_right h1' (mul_nonneg hβ.le hs0.le)
            _ = β * s := one_mul _
        have h2 : ρ₂ ≤ β * s / 10^66 := hρ₂_sq.trans (div_le_div_of_nonneg_right hsq (by norm_num))
        have h3 := mul_le_mul_of_nonneg_left hs_bd (by positivity : (0 : ℝ) ≤ β / 10^66)
        have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
        rw [hC₀'_eq]
        have heq : β / 10^66 * (1 / (10^6 * (Δ_sp : ℝ)^2 * max (C₀ : ℝ) (200 * T_u) * T_u)) =
            β / (10^72 * (Δ_sp : ℝ)^2 * max (C₀ : ℝ) (200 * T_u) * T_u) := by ring
        linarith only [h2, h3, heq]
      have h2 : 8 * ρ₂ ≤ β / (10^7 * (Δ_sp : ℝ)^2 * C₀') := by
        have hTu1 : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
        have hst1 : β / (10^72 * (Δ_sp : ℝ)^2 * C₀' * T_u) ≤ β / (10^72 * (Δ_sp : ℝ)^2 * C₀') :=
          div_le_div_of_nonneg_left hβ.le (by positivity)
            (le_mul_of_one_le_right (show (0 : ℝ) ≤ 10^72 * (Δ_sp : ℝ)^2 * C₀' by positivity) hTu1)
        have hst2 : 8 * (β / (10^72 * (Δ_sp : ℝ)^2 * C₀')) ≤ β / (10^7 * (Δ_sp : ℝ)^2 * C₀') := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hsm := mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) * 10^7 ≤ 10^72) (show (0 : ℝ) ≤ β * ((Δ_sp : ℝ)^2 * C₀') by positivity)
          linarith only [hsm]
        linarith only [hρ_bd, hst1, hst2]
      exact (mul_le_mul_of_nonneg_left hKbun_le (by norm_num : (0 : ℝ) ≤ 8)).trans (by
        have := mul_le_mul_of_nonneg_right h2 hHR_pos.le; linarith only [this])
    have h2 : 2 * (X_cut.card : ℝ) ≤ (β / (10^7 * (Δ_sp : ℝ)^2 * C₀')) * H := by
      have hTu_12 : (10^12 : ℝ) ≤ T_u := by exact_mod_cast (show 10^12 ≤ T_u by omega)
      have hst1 : β / ((Δ_sp : ℝ)^2 * C₀' * T_u) ≤ β / ((Δ_sp : ℝ)^2 * C₀' * 10^12) :=
        div_le_div_of_nonneg_left hβ.le (by positivity)
          (mul_le_mul_of_nonneg_left hTu_12 (by positivity))
      have hst2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst1 (by norm_num : (0 : ℝ) ≤ 2 * 0.00001)) hHR_pos.le
      have heq1 : (2 : ℝ) * 0.00001 * (β / ((Δ_sp : ℝ)^2 * C₀' * 10^12)) * H =
          (2 * 0.00001 / 10^12 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀') * H) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      have hsm := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) * 0.00001 / 10^12 ≤ 1 / 10^7) (show (0 : ℝ) ≤ β / ((Δ_sp : ℝ)^2 * C₀') * H by positivity)
      have heq : (1 / 10^7 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀') * H) = (β / (10^7 * (Δ_sp : ℝ)^2 * C₀')) * H := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, one_mul]; ring
      linarith only [hXcut_MY, hst2, heq1, hsm, heq]
    have h3 : ((8 * K_bun + 2 * X_cut.card : ℕ) : ℝ) ≤ M_Y := by
      push_cast
      have hsm := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) / 10^7 ≤ 1 / 10^6) (show (0 : ℝ) ≤ β / ((Δ_sp : ℝ)^2 * C₀') * H by positivity)
      have heq1 : (β / (10^7 * (Δ_sp : ℝ)^2 * C₀')) * H = (1 / 10^7 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀') * H) := by ring
      have heq2 : (β / (10^6 * (Δ_sp : ℝ)^2 * C₀')) * H = (1 / 10^6 : ℝ) * (β / ((Δ_sp : ℝ)^2 * C₀') * H) := by ring
      linarith only [h1, h2, hMY_lo, hsm, heq1, heq2]
    exact_mod_cast h3
  have hsing_fk : ∀ v (hv : v ∈ Y_sub) c, ∃ x, U.C x = [(fk v hv).fn c] := fun v hv c =>
    h_sing_Φ _ (mem_union_left _ (hΦfk_mem v hv c)) (hfk_noA v hv c)
  obtain ⟨bun_v, hbv_mem, hbv_inj, hbv_clean⟩ := exists_clean_bun (by omega : 66 ≤ R_fk) U h_int
    hYsub_deg hYsub_sep fk hsing_fk X_cut (hYsub_card ▸ hbun_fit_MY)
  obtain ⟨cu, hcu_C, hcu_inj, hcu_be, hcu_bu⟩ := fork_units_spec hG R hzA hcl U bun_v hbv_mem hbv_inj
    fk hsing_fk hfk_disj
  have hcu_len : ∀ r c, (U.C (cu r c)).length = 1 := fun r c => by rw [hcu_C]; rfl
  have hcu_not_cut : ∀ r c, cu r c ∉ X_cut := fun r c hx =>
    (hbv_clean (r, c.1) c.2 (cu r c) hx).1 (by rw [hcu_C]; simp)
  have hcu_not_inl : ∀ r c a, U.up (cu r c) ≠ .inl a := fun r c a hup => by
    obtain ⟨haA, hadj⟩ := U.lkA _ _ hup
    have he : U.e (cu r c) false = (fk (bun_v (r, c.1)) (hbv_mem (r, c.1))).fn c.2 := by
      obtain ⟨l, hl⟩ := U.xf (cu r c); rw [hcu_C] at hl; exact (List.cons.inj hl).1.symm
    rw [he] at hadj
    exact hfk_noAn _ (hbv_mem (r, c.1)) c.2 a hadj.symm haA
  -- `F_all`, `N_all`, `X_excl`
  let F_all : Finset X := univ.image fun p : Fin K_bun × FkC => cu p.1 p.2
  have hF_def : ∀ x, x ∈ F_all ↔ ∃ r c, x = cu r c := fun x => by
    simp only [F_all, mem_image, mem_univ, true_and, Prod.exists, eq_comm]
  have hF_card : F_all.card ≤ 528 * K_bun := card_image_le.trans_eq (by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    have : Fintype.card FkC = 528 := by simp only [FkC, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [this, mul_comm])
  let N_all : Finset X := univ.filter fun y => y ∉ F_all ∧ ∃ x ∈ F_all, U.up x = .inr y ∨ U.up y = .inr x
  have hN_def : ∀ y, y ∈ N_all ↔ y ∉ F_all ∧ ∃ x ∈ F_all, U.up x = .inr y ∨ U.up y = .inr x :=
    fun y => by simp [N_all]
  have hN_adj_fk : ∀ y ∈ N_all, ∃ p c u, u ∈ U.C y ∧ G.Adj ((fk (bun_v p) (hbv_mem p)).fn c) u := fun y hy => by
    obtain ⟨-, x, hxF, hup⟩ := (hN_def y).1 hy
    obtain ⟨r, c, rfl⟩ := (hF_def x).1 hxF
    have he : ∀ σ, U.e (cu r c) σ = (fk (bun_v (r, c.1)) (hbv_mem (r, c.1))).fn c.2 := fun σ => by
      cases σ
      · obtain ⟨l, hl⟩ := U.xf (cu r c); rw [hcu_C] at hl; exact (List.cons.inj hl).1.symm
      · obtain ⟨l, hl⟩ := U.xl (cu r c); rw [hcu_C] at hl; simpa using (congrArg List.getLast? hl).symm
    rcases hup with h | h
    · have ha := U.lkX _ _ h; rw [he] at ha; exact ⟨(r, c.1), c.2, U.e y true, U.last_mem y, ha.symm⟩
    · have ha := U.lkX _ _ h; rw [he] at ha; exact ⟨(r, c.1), c.2, U.e y false, U.first_mem y, ha⟩
  have hN_not_cut : ∀ y ∈ N_all, y ∉ X_cut := fun y hy hx => by
    obtain ⟨p, c, u, hu, hadj⟩ := hN_adj_fk y hy
    exact (hbv_clean p c y hx).2 u hu hadj
  have hN_not_inl : ∀ y ∈ N_all, ∀ a, U.up y ≠ .inl a := fun y hy a hup =>
    hN_not_cut y hy (hX₀_sub (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, hup⟩))))
  have hN_deg : ∀ y ∈ N_all, (U.C y).length = 1 → G.degree (U.e y true) ≤ Δ_sp := fun y hy hlen => by
    obtain ⟨p, c, u, hu, hadj⟩ := hN_adj_fk y hy
    have heq : u = U.e y true := by
      obtain ⟨l, hl⟩ := U.xl y; rw [hl] at hu hlen
      simp only [List.length_append, List.length_singleton] at hlen
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0; simpa using hu
    rw [← heq]; exact hfk_ndeg _ (hbv_mem p) c u hadj
  have hN_card : N_all.card ≤ Δ_sp * F_all.card := by
    let fkV : Finset (Fin n) := F_all.image fun x => U.e x true
    have hfkV_card : fkV.card ≤ F_all.card := card_image_le
    have hfkV_deg : ∀ v ∈ fkV, G.degree v ≤ Δ_sp := fun v hv => by
      obtain ⟨x, hxF, rfl⟩ := mem_image.1 hv
      obtain ⟨r, c, rfl⟩ := (hF_def x).1 hxF
      have he : U.e (cu r c) true = (fk (bun_v (r, c.1)) (hbv_mem (r, c.1))).fn c.2 := by
        obtain ⟨l, hl⟩ := U.xl (cu r c); rw [hcu_C] at hl; simpa using (congrArg List.getLast? hl).symm
      rw [he]; exact hfk_deg _ (hbv_mem (r, c.1)) c.2
    have hN_sub : ∀ y ∈ N_all, ∃ u ∈ fkV.biUnion (fun v => G.neighborFinset v), u ∈ U.C y := fun y hy => by
      obtain ⟨-, x, hxF, hup⟩ := (hN_def y).1 hy
      obtain ⟨r, c, rfl⟩ := (hF_def x).1 hxF
      have he : ∀ σ, U.e (cu r c) σ = U.e (cu r c) true := fun σ => by
        cases σ
        · obtain ⟨l1, h1⟩ := U.xf (cu r c); obtain ⟨l2, h2⟩ := U.xl (cu r c)
          rw [hcu_C] at h1 h2
          have e1 := (List.cons.inj h1).1.symm
          have e2 : U.e (cu r c) true = (fk (bun_v (r, c.1)) (hbv_mem (r, c.1))).fn c.2 := by
            simpa using (congrArg List.getLast? h2).symm
          exact e1.trans e2.symm
        · rfl
      rcases hup with h | h
      · exact ⟨U.e y true, mem_biUnion.2 ⟨U.e (cu r c) true, mem_image_of_mem _ hxF,
          (G.mem_neighborFinset _ _).2 (by rw [← he false]; exact (U.lkX _ _ h).symm)⟩, U.last_mem y⟩
      · exact ⟨U.e y false, mem_biUnion.2 ⟨U.e (cu r c) true, mem_image_of_mem _ hxF,
          (G.mem_neighborFinset _ _).2 (U.lkX _ _ h)⟩, U.first_mem y⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    calc N_all.card ≤ (fkV.biUnion fun v => G.neighborFinset v).card := by
          refine card_le_card_of_injOn (fun y => if hy : y ∈ N_all then (hN_sub y hy).choose else Classical.arbitrary _)
            (fun y hy => by dsimp only; rw [dif_pos hy]; exact (hN_sub y hy).choose_spec.1)
            (fun y hy y' hy' heq => ?_)
          dsimp only at heq
          rw [dif_pos (mem_coe.1 hy), dif_pos (mem_coe.1 hy')] at heq
          exact Classical.byContradiction fun hne =>
            U.disj_C hne (hN_sub y (mem_coe.1 hy)).choose_spec.2 (heq ▸ (hN_sub y' (mem_coe.1 hy')).choose_spec.2)
      _ ≤ ∑ v ∈ fkV, G.degree v := card_biUnion_le.trans (sum_le_sum fun v _ => by rw [G.card_neighborFinset_eq_degree])
      _ ≤ ∑ _v ∈ fkV, Δ_sp := sum_le_sum hfkV_deg
      _ = Δ_sp * fkV.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ Δ_sp * F_all.card := Nat.mul_le_mul_left _ hfkV_card
  let X_excl : Finset X := X_cut ∪ (F_all ∪ N_all)
  let Tc : X → Prop := fun x => (U.C x).length = 1 ∧ (∀ y, U.up y ≠ .inr x) ∧ (∃ y, U.up x = .inr y ∧ y ∉ X_excl)
  have hC₀'_eq : (C₀' : ℝ) = max (C₀ : ℝ) (200 * T_u) := by exact_mod_cast rfl
  have hs_bd' : s ≤ 1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u) := by rw [hC₀'_eq]; exact hs_bd
  have hTu1 : (1 : ℝ) ≤ T_u := by exact_mod_cast (show 1 ≤ T_u by omega)
  have hΔ1R : (1 : ℝ) ≤ Δ_sp := by exact_mod_cast (show 1 ≤ Δ_sp by omega)
  have hC₀1R : (1 : ℝ) ≤ C₀' := by exact_mod_cast (show 1 ≤ C₀' by omega)
  have hu1R : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hβ1 : β ≤ 1 := by linarith only [hsβ, hs1]
  have hρ₂_le1 : ρ₂ ≤ 1 := by linarith only [hρ₂1]
  have hβe : β ≤ ε := by linarith only [hsβ, hs_ε, hs0]
  have h2e : 2 * e ≤ (W : ℤ) := by linarith only [hsh.he', hsh.he]
  have hQ2H : (Q : ℝ) ≤ 2 * H := by exact_mod_cast (show Q ≤ 2 * H by omega)
  have hQ5_mul : 10^10 * (u : ℝ) * T_u * v₀ ≤ (Q : ℝ) * (β * ρ₂) :=
    (div_le_iff₀ (mul_pos hβ hρ₂)).1 hQ5
  have hQ5_H : 10^10 * (T_u : ℝ) * v₀ ≤ 2 * H * β := by
    have h1 : 10^10 * (T_u : ℝ) * v₀ ≤ 10^10 * (u : ℝ) * T_u * v₀ := by
      have : (10^10 : ℝ) * T_u * v₀ * 1 ≤ (10^10 : ℝ) * T_u * v₀ * u :=
        mul_le_mul_of_nonneg_left hu1R (by positivity)
      linarith only [this]
    have h2 : (Q : ℝ) * (β * ρ₂) ≤ (2 * H) * β :=
      mul_le_mul hQ2H (mul_le_of_le_one_right hβ.le hρ₂_le1) (mul_nonneg hβ.le hρ₂.le) (by positivity)
    linarith only [h1, hQ5_mul, h2]
  have hρ_sq_le : ρ₂ ≤ β * s / 10^66 := by
    have hβs0 : 0 ≤ β * s := mul_nonneg hβ.le hs0.le
    have hβs1 : β * s ≤ 1 := mul_le_one₀ hβ1 hs0.le hs1
    have hsq : (β * s)^2 ≤ β * s := by
      have := mul_le_mul_of_nonneg_left hβs1 hβs0
      linarith only [this]
    linarith only [hρ₂_sq, div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 10^66)]
  have hpc_excl : ∀ p, (univ.filter fun x : X => x ∉ X_excl ∧ pc x = p).card ≤ M_cut := fun p => by
    refine le_trans (card_le_card ?_) (hpc_sz p)
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, fun hc => hx.2.1 (mem_union_left _ hc), hx.2.2⟩
  have htot_eq_int := U.total S_st
  have hXexcl_card_le : (X_excl.card : ℝ) ≤ (X_cut.card : ℝ) + (528 * (Δ_sp + 1 : ℝ)) * K_bun := by
    have hnat : X_excl.card ≤ X_cut.card + F_all.card + N_all.card := by
      have a1 := card_union_le X_cut (F_all ∪ N_all)
      have a2 := card_union_le F_all N_all
      dsimp only [X_excl] at *; omega
    have hN' : N_all.card ≤ Δ_sp * (528 * K_bun) := hN_card.trans (Nat.mul_le_mul_left _ hF_card)
    have htotN : X_excl.card ≤ X_cut.card + 528 * (Δ_sp + 1) * K_bun :=
      calc X_excl.card ≤ X_cut.card + (F_all.card + N_all.card) := by omega
        _ ≤ X_cut.card + (528 * K_bun + Δ_sp * (528 * K_bun)) := Nat.add_le_add_left (Nat.add_le_add hF_card hN') _
        _ = X_cut.card + 528 * (Δ_sp + 1) * K_bun := by ring
    exact_mod_cast htotN
  have hρ_Tu : 528 * (Δ_sp + 1 : ℝ) * ρ₂ ≤ 0.00001 * β / T_u := by
    have hΔ1 : (Δ_sp + 1 : ℝ) ≤ 2 * Δ_sp := by linarith only [hΔ1R]
    have h4' := mul_le_mul_of_nonneg_left hs_bd' (by positivity : (0 : ℝ) ≤ 1056 * Δ_sp * β / 10^66)
    have h5' : 1056 * (Δ_sp : ℝ) * β / 10^66 * (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u)) =
        (1056 / 10^72) * (1 / ((Δ_sp : ℝ) * C₀')) * (β / T_u) := by
      field_simp [hΔ_pos.ne', hC₀'_pos.ne', hTu_pos.ne']; ring
    have hd : 1 / ((Δ_sp : ℝ) * C₀') ≤ 1 := (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le hΔ1R hC₀1R)
    have hc : (1056 / 10^72 : ℝ) * (1 / ((Δ_sp : ℝ) * C₀')) ≤ 0.00001 := by
      have := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1056 / 10^72) hd
      linarith only [this]
    calc 528 * (Δ_sp + 1 : ℝ) * ρ₂
        ≤ 528 * (2 * Δ_sp) * (β * s / 10^66) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΔ1 (by norm_num)) hρ_sq_le hρ₂.le (by positivity)
      _ = (1056 * (Δ_sp : ℝ) * β / 10^66) * s := by ring
      _ ≤ (1056 * (Δ_sp : ℝ) * β / 10^66) * (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u)) := h4'
      _ = (1056 / 10^72) * (1 / ((Δ_sp : ℝ) * C₀')) * (β / T_u) := h5'
      _ ≤ 0.00001 * (β / T_u) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 0.00001 * β / T_u := by ring
  have hFN_Tu : 528 * (Δ_sp + 1 : ℝ) * K_bun ≤ 0.00001 * β * H / T_u := by
    calc 528 * (Δ_sp + 1 : ℝ) * K_bun
        ≤ 528 * (Δ_sp + 1 : ℝ) * (ρ₂ * H) := mul_le_mul_of_nonneg_left hKbun_le (by positivity)
      _ = (528 * (Δ_sp + 1 : ℝ) * ρ₂) * H := by ring
      _ ≤ (0.00001 * β / T_u) * H := mul_le_mul_of_nonneg_right hρ_Tu hHR_pos.le
      _ = 0.00001 * β * H / T_u := by ring
  have hXexcl_Tu : (X_excl.card : ℝ) ≤ 0.00002 * β * H / T_u := by
    have hX1 : (X_cut.card : ℝ) ≤ 0.00001 * β * H / T_u := by
      have hd : T_u ≤ (Δ_sp : ℝ)^2 * C₀' * T_u :=
        le_mul_of_one_le_left hTu_pos.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ1R) hC₀1R)
      have hdiv : β / ((Δ_sp : ℝ)^2 * C₀' * T_u) ≤ β / T_u := div_le_div_of_nonneg_left hβ.le hTu_pos hd
      calc (X_cut.card : ℝ)
          ≤ 0.00001 * (β / ((Δ_sp : ℝ)^2 * C₀' * T_u)) * H := hXcut_MY
        _ ≤ 0.00001 * (β / T_u) * H :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hHR_pos.le
        _ = 0.00001 * β * H / T_u := by ring
    have heq_ex : 0.00001 * β * (H : ℝ) / T_u + 0.00001 * β * H / T_u = 0.00002 * β * H / T_u := by ring
    linarith only [hXexcl_card_le, hX1, hFN_Tu, heq_ex]
  have hM_le : (M_cut * (M_cut + 1)^4 : ℝ) ≤ 0.1 * v₀ := by
    have h1 : (10 * M_cut * (M_cut + 1)^4 + 10 : ℝ) ≤ v₀ := by exact_mod_cast hv0_3
    linarith only [h1]
  have hM_beta_v0 : (M_cut * 2 * (M_cut + 1)^4 : ℝ) ≤ β * v₀ / (10^10 * T_u) := by
    have h5 := (div_le_iff₀ hβ).1 hv0_5
    have hle : (M_cut * 2 * (M_cut + 1)^4 : ℝ) ≤ (M_cut * 2 * (M_cut + 1)^4 + nBN : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [h5, mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 10^10 * T_u)]
  have hNall_kids : ((Δ_sp * N_all.card : ℕ) : ℝ) ≤ 0.001 * β * H := by
    have h1 : (N_all.card : ℝ) ≤ Δ_sp * (528 * K_bun) := by exact_mod_cast (hN_card.trans (Nat.mul_le_mul_left _ hF_card))
    have h3 : 528 * (Δ_sp : ℝ)^2 * ρ₂ ≤ 0.001 * β := by
      have h4 := mul_le_mul_of_nonneg_left hs_bd' (by positivity : (0 : ℝ) ≤ 528 * (Δ_sp : ℝ)^2 * β / 10^66)
      have heq : 528 * (Δ_sp : ℝ)^2 * β / 10^66 * (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u)) =
          (528 / 10^72) * (1 / ((C₀' : ℝ) * T_u)) * β := by field_simp; ring
      have hd : 1 / ((C₀' : ℝ) * T_u) ≤ 1 := (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le hC₀1R hTu1)
      have hc : (528 / 10^72 : ℝ) * (1 / ((C₀' : ℝ) * T_u)) ≤ 0.001 := by
        have := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 528 / 10^72) hd
        linarith only [this]
      calc 528 * (Δ_sp : ℝ)^2 * ρ₂
          ≤ 528 * (Δ_sp : ℝ)^2 * (β * s / 10^66) := mul_le_mul_of_nonneg_left hρ_sq_le (by positivity)
        _ = (528 * (Δ_sp : ℝ)^2 * β / 10^66) * s := by ring
        _ ≤ (528 * (Δ_sp : ℝ)^2 * β / 10^66) * (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u)) := h4
        _ = (528 / 10^72) * (1 / ((C₀' : ℝ) * T_u)) * β := heq
        _ ≤ 0.001 * β := mul_le_mul_of_nonneg_right hc hβ.le
    push_cast
    calc (Δ_sp : ℝ) * N_all.card
        ≤ (Δ_sp : ℝ) * (Δ_sp * (528 * K_bun)) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
      _ = 528 * (Δ_sp : ℝ)^2 * K_bun := by ring
      _ ≤ 528 * (Δ_sp : ℝ)^2 * (ρ₂ * H) := mul_le_mul_of_nonneg_left hKbun_le (by positivity)
      _ = (528 * (Δ_sp : ℝ)^2 * ρ₂) * H := by ring
      _ ≤ 0.001 * β * H := mul_le_mul_of_nonneg_right h3 hHR_pos.le
  have hKbun_Tu : (K_bun : ℝ) ≤ (β / 800 : ℝ) * H / T_u := by
    have h1 : ρ₂ ≤ β / (800 * T_u) := by
      have hd : 1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u) ≤ 1 / (10^6 * T_u) :=
        div_le_div_of_nonneg_left one_pos.le (by positivity)
          (by
            have h1' : (1 : ℝ) ≤ (Δ_sp : ℝ)^2 * C₀' := hΔC_ge1
            have h2' := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 10^6 * T_u)
            linarith only [h2'])
      calc ρ₂ ≤ β * s / 10^66 := hρ_sq_le
        _ = (β / 10^66) * s := by ring
        _ ≤ (β / 10^66) * (1 / (10^6 * (Δ_sp : ℝ)^2 * C₀' * T_u)) := mul_le_mul_of_nonneg_left hs_bd' (by positivity)
        _ ≤ (β / 10^66) * (1 / (10^6 * T_u)) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = (1 / 10^72 : ℝ) * (β / T_u) := by ring
        _ ≤ (1 / 800 : ℝ) * (β / T_u) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = β / (800 * T_u) := by ring
    have h2 : (K_bun : ℝ) ≤ (β / 800 : ℝ) * H / T_u := by
      calc (K_bun : ℝ) ≤ ρ₂ * H := hKbun_le
        _ ≤ (β / (800 * T_u)) * H := mul_le_mul_of_nonneg_right h1 hHR_pos.le
        _ = (β / 800 : ℝ) * H / T_u := by ring
    exact h2
  -- leaves outside the excluded units may be tilted
  have htot3 : (ε / 10 : ℝ) * H ≤ (univ.filter Tc).card := by
    have chain_adj : ∀ (L : List (Fin n)), L.Chain' G.Adj →
        ∀ k (hk : k + 1 < L.length), G.Adj L[k] L[k + 1] := by
      intro L; induction L with
      | nil => intro _ k hk; simp at hk
      | cons a t ih =>
        cases t with
        | nil => intro _ k hk; simp at hk
        | cons b rest =>
          intro hc k hk
          cases hc with
          | cons h1 h2 =>
            cases k with
            | zero => exact h1
            | succ j => exact ih h2 j (by simpa using hk)
    have hlf : m G ≤ 2 * leafCount G := leaf_count_ge hG hn2
    have hlfR : (ε / 8 : ℝ) * H ≤ leafCount G := by
      have : (m G : ℝ) ≤ 2 * leafCount G := by exact_mod_cast hlf
      linarith only [hm_bd.1, this]
    let BadLf : Finset (Fin n) := (A.filter fun v => G.degree v = 1) ∪
      (((univ.filter fun x : X => x ∈ X_excl) ∪ univ.filter (fun x : X => ∃ y ∈ X_excl, U.up x = .inr y)).image fun x => U.e x true)
    have hlf_map : leafCount G ≤ (univ.filter Tc).card + BadLf.card := by
      have hsub : (univ.filter fun v : Fin n => G.degree v = 1) \ BadLf ⊆
          (univ.filter Tc).image fun x => U.e x true := fun v hv => by
        obtain ⟨hvd, hvnb⟩ := mem_sdiff.1 hv
        have hd1 : G.degree v = 1 := (mem_filter.1 hvd).2
        have hvA : v ∉ A := fun hA => hvnb (mem_union_left _ (mem_filter.2 ⟨hA, hd1⟩))
        have hmem_ex : ∃ x : X, v ∈ U.C x := by
          have : v ∈ ∑ x : X, (U.C x : Multiset (Fin n)) + A.val := by rw [U.verts]; exact mem_def.1 (mem_univ v)
          rcases Multiset.mem_add.1 this with h | h
          · obtain ⟨x, -, hx⟩ := (Finset.mem_sum _ _).1 h; exact ⟨x, Multiset.mem_coe.1 hx⟩
          · exact absurd (mem_def.2 h) hvA
        obtain ⟨x, hx⟩ := hmem_ex
        have hnd : (U.C x).Nodup := by
          have hun : (univ.val : Multiset (Fin n)).Nodup := univ.nodup
          rw [← U.verts] at hun
          exact Multiset.nodup_of_le (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (mem_univ x)) (Multiset.nodup_add.1 hun).1
        have hx_len : (U.C x).length = 1 := by
          refine Classical.byContradiction fun hne => ?_
          have h2 : 2 ≤ (U.C x).length := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (List.length_pos_of_mem hx)) (Ne.symm hne)
          refine Exists.elim (List.mem_iff_getElem.1 hx) fun i hih => Exists.elim hih fun hi hiv => ?_
          have hch := chain_adj (U.C x) (U.path x)
          have hdeg2 : ∀ w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → False := fun w₁ w₂ a1 a2 hne' => by
            have hpair : ({w₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset v := fun t ht => by
              rcases mem_insert.1 ht with rfl | ht
              · exact (G.mem_neighborFinset _ _).2 a1
              · rw [mem_singleton.1 ht]; exact (G.mem_neighborFinset _ _).2 a2
            have hc := card_le_card hpair
            rw [card_pair hne', card_neighborFinset_eq_degree, hd1] at hc; omega
          by_cases hi0 : i = 0
          · have hv_ef : v = U.e x false := by
              obtain ⟨l, hl⟩ := U.xf x
              rw [← hiv]; subst hi0; simp [hl]
            have ha1 : G.Adj v (U.C x)[1] := by
              rw [← hiv]; subst hi0; exact hch 0 (by omega)
            have h1_mem : (U.C x)[1] ∈ U.C x := List.getElem_mem (by omega)
            rcases hux : U.up x with a | y
            · have ha2 : G.Adj v a := by rw [hv_ef]; exact (U.lkA x a hux).2.symm
              exact hdeg2 _ _ ha1 ha2 fun e => U.out h1_mem (e ▸ (U.lkA x a hux).1)
            · have ha2 : G.Adj v (U.e y true) := by rw [hv_ef]; exact (U.lkX x y hux).symm
              exact hdeg2 _ _ ha1 ha2 fun e =>
                U.disj_C (fun h => by subst h; have := U.dec x x hux; omega) h1_mem (e ▸ U.last_mem y)
          · by_cases hil : i + 1 = (U.C x).length
            · have hv_el : v = U.e x true := by
                obtain ⟨l, hl⟩ := U.xl x
                rw [← hiv]
                have hi' : i = l.length := by rw [hl, List.length_append, List.length_singleton] at hil; omega
                simp [hl, hi']
              have ha1 : G.Adj v (U.C x)[i - 1] := by
                have hstep := (hch (i - 1) (by omega)).symm
                have hidx : i - 1 + 1 = i := by omega
                simpa only [hidx, hiv] using hstep
              have h1_mem : (U.C x)[i - 1] ∈ U.C x := List.getElem_mem (by omega)
              obtain ⟨y, hyx, -⟩ := h_one_kid x hne
              have ha2 : G.Adj v (U.e y false) := by rw [hv_el]; exact U.lkX y x hyx
              exact hdeg2 _ _ ha1 ha2 fun e =>
                U.disj_C (fun h => by subst h; have := U.dec x x hyx; omega) h1_mem (e ▸ U.first_mem y)
            · have ha1 : G.Adj v (U.C x)[i - 1] := by
                have hstep := (hch (i - 1) (by omega)).symm
                have hidx : i - 1 + 1 = i := by omega
                simpa only [hidx, hiv] using hstep
              have ha2 : G.Adj v (U.C x)[i + 1] := by
                simpa only [hiv] using hch i (by omega)
              have hne' : (U.C x)[i - 1] ≠ (U.C x)[i + 1] := fun e => by
                have := (List.Nodup.getElem_inj_iff hnd).1 e; omega
              exact hdeg2 _ _ ha1 ha2 hne'
        have he : U.e x true = v := by
          obtain ⟨l, hl⟩ := U.xl x; rw [hl] at hx hx_len
          simp only [List.length_append, List.length_singleton] at hx_len
          have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hl0; exact (List.mem_singleton.1 (by simpa using hx)).symm
        have hno_kid : ∀ y, U.up y ≠ .inr x := fun y hup => by
          have ha1 : G.Adj v (U.e y false) := by rw [← he]; exact U.lkX y x hup
          have h0 : U.e x true = U.e x false := by
            obtain ⟨l, hl⟩ := U.xf x
            obtain ⟨l', hl'⟩ := U.xl x
            rw [hl] at hx_len; simp at hx_len; subst hx_len; rw [hl] at hl'
            simpa using (congrArg List.getLast? hl').symm
          have ha2 : ∃ w, G.Adj v w ∧ w ≠ U.e y false := by
            rcases hux : U.up x with a | y'
            · refine ⟨a, by rw [← he, h0]; exact (U.lkA x a hux).2.symm,
                fun e => U.out (U.first_mem y) (e ▸ (U.lkA x a hux).1)⟩
            · refine ⟨U.e y' true, by rw [← he, h0]; exact (U.lkX x y' hux).symm,
                fun e => by
                  have hye : y = y' := Classical.byContradiction fun h => U.disj_C h (U.first_mem y) (e ▸ U.last_mem y')
                  subst hye; have := U.dec y x hup; have := U.dec x y hux; omega⟩
          obtain ⟨w, hw, hwne⟩ := ha2
          have hpair : ({U.e y false, w} : Finset (Fin n)) ⊆ G.neighborFinset v := fun t ht => by
            rcases mem_insert.1 ht with rfl | ht
            · exact (G.mem_neighborFinset _ _).2 ha1
            · rw [mem_singleton.1 ht]; exact (G.mem_neighborFinset _ _).2 hw
          have hc := card_le_card hpair
          rw [card_pair hwne.symm, card_neighborFinset_eq_degree, hd1] at hc; omega
        have hx_notE : x ∉ X_excl := fun hE => hvnb (mem_union_right _ (mem_image.2 ⟨x, mem_union_left _ (mem_filter.2 ⟨mem_univ _, hE⟩), he⟩))
        have hpar_inr : ∃ y, U.up x = .inr y ∧ y ∉ X_excl := by
          rcases hux : U.up x with a | y
          · exact absurd (hX₀_sub (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, hux⟩))))
              (fun h => hx_notE (mem_union_left _ h))
          · refine ⟨y, rfl, fun hyE => hvnb (mem_union_right _ (mem_image.2 ⟨x, mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, hyE, hux⟩), he⟩))⟩
        exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx_len, hno_kid, hpar_inr⟩, he⟩
      have h1 := (card_le_card hsub).trans card_image_le
      have h2 := card_sdiff_add_card_inter (univ.filter fun v : Fin n => G.degree v = 1) BadLf
      have h3 := card_le_card (inter_subset_right (s₁ := univ.filter fun v : Fin n => G.degree v = 1) (s₂ := BadLf))
      dsimp only [leafCount]; omega
    have hBad_le : (BadLf.card : ℝ) ≤ 0.01 * ε * H := by
      have hA_lf : (A.filter fun v => G.degree v = 1).card ≤ N₁ :=
        (card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, .inl (by have := (mem_filter.1 hv).2; omega)⟩).trans hK_A
      have hkids_X : (univ.filter fun x : X => ∃ y ∈ X_cut, U.up x = .inr y).card ≤
          (J + 1) * X_cut.card + 2 * tailMass G ∅ J := sum_kids_subset U X_cut hJ2
      have hkids_F : (univ.filter fun x : X => ∃ y ∈ F_all, U.up x = .inr y).card ≤ F_all.card + N_all.card := by
        calc _ ≤ (F_all ∪ N_all).card := card_le_card fun x hx => by
              by_cases hxF : x ∈ F_all
              · exact mem_union_left _ hxF
              · obtain ⟨y, hyF, hup⟩ := (mem_filter.1 hx).2
                exact mem_union_right _ ((hN_def x).2 ⟨hxF, y, hyF, .inr hup⟩)
          _ ≤ F_all.card + N_all.card := card_union_le _ _
      have hN_k : (univ.filter fun x : X => ∃ y ∈ N_all, U.up x = .inr y).card ≤ Δ_sp * N_all.card := by
        have hsub : (univ.filter fun x : X => ∃ y ∈ N_all, U.up x = .inr y) ⊆
            N_all.biUnion fun y => univ.filter fun x => U.up x = .inr y := fun x hx => by
          obtain ⟨y, hy, hup⟩ := (mem_filter.1 hx).2
          exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hup⟩⟩
        calc _ ≤ ∑ y ∈ N_all, (univ.filter fun x => U.up x = .inr y).card := (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _y ∈ N_all, Δ_sp := sum_le_sum fun y hy => by
              by_cases h1 : (U.C y).length = 1
              · exact (U.parent_deg y).trans (hN_deg y hy h1)
              · obtain ⟨z, _, hz⟩ := h_one_kid y h1
                exact (card_le_one.2 fun a ha b hb => (hz a (mem_filter.1 ha).2).trans (hz b (mem_filter.1 hb).2).symm).trans (by omega)
          _ = Δ_sp * N_all.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hkids_sub : (univ.filter fun x : X => ∃ y ∈ X_excl, U.up x = .inr y).card ≤
          (univ.filter fun x : X => ∃ y ∈ X_cut, U.up x = .inr y).card +
          (univ.filter fun x : X => ∃ y ∈ F_all, U.up x = .inr y).card +
          (univ.filter fun x : X => ∃ y ∈ N_all, U.up x = .inr y).card := by
        have hcov : (univ.filter fun x : X => ∃ y ∈ X_excl, U.up x = .inr y) ⊆
            (univ.filter fun x : X => ∃ y ∈ X_cut, U.up x = .inr y) ∪
            ((univ.filter fun x : X => ∃ y ∈ F_all, U.up x = .inr y) ∪
             univ.filter fun x : X => ∃ y ∈ N_all, U.up x = .inr y) := fun x hx => by
          obtain ⟨y, hy, hup⟩ := (mem_filter.1 hx).2
          rcases mem_union.1 hy with h1 | h2
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, y, h1, hup⟩)
          · rcases mem_union.1 h2 with h2 | h3
            · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, y, h2, hup⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, h3, hup⟩))
        exact (card_le_card hcov).trans ((card_union_le _ _).trans (by have := card_union_le (univ.filter fun x : X => ∃ y ∈ F_all, U.up x = .inr y) (univ.filter fun x : X => ∃ y ∈ N_all, U.up x = .inr y); omega))
      have hBad_nat : BadLf.card ≤ N₁ + X_excl.card + ((J + 1) * X_cut.card + 2 * tailMass G ∅ J) +
          F_all.card + N_all.card + Δ_sp * N_all.card := by
        have u1 := card_union_le (A.filter fun v => G.degree v = 1)
          (((univ.filter fun x : X => x ∈ X_excl) ∪ univ.filter (fun x : X => ∃ y ∈ X_excl, U.up x = .inr y)).image fun x => U.e x true)
        have u2 := card_image_le (f := fun x => U.e x true)
          (s := (univ.filter fun x : X => x ∈ X_excl) ∪ univ.filter (fun x : X => ∃ y ∈ X_excl, U.up x = .inr y))
        have u3 := card_union_le (univ.filter fun x : X => x ∈ X_excl) (univ.filter fun x : X => ∃ y ∈ X_excl, U.up x = .inr y)
        have u4 : (univ.filter fun x : X => x ∈ X_excl).card = X_excl.card := by congr 1; ext x; simp
        calc BadLf.card ≤ (A.filter fun v => G.degree v = 1).card +
              (univ.filter fun x : X => x ∈ X_excl).card +
              (univ.filter fun x : X => ∃ y ∈ X_excl, U.up x = .inr y).card := by
                have := u1.trans (Nat.add_le_add_left (u2.trans u3) _)
                dsimp only [BadLf]; omega
          _ ≤ N₁ + X_excl.card + (((J + 1) * X_cut.card + 2 * tailMass G ∅ J) + (F_all.card + N_all.card) + Δ_sp * N_all.card) := by
                rw [u4]
                exact Nat.add_le_add (Nat.add_le_add_right hA_lf _)
                  (hkids_sub.trans (Nat.add_le_add (Nat.add_le_add hkids_X hkids_F) hN_k))
          _ = N₁ + X_excl.card + ((J + 1) * X_cut.card + 2 * tailMass G ∅ J) + F_all.card + N_all.card + Δ_sp * N_all.card := by ring
      have hBadR : (BadLf.card : ℝ) ≤ (N₁ : ℝ) + X_excl.card + ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) +
          F_all.card + N_all.card + (Δ_sp * N_all.card : ℕ) := by exact_mod_cast hBad_nat
      have hN1_bd : (N₁ : ℝ) ≤ 0.0001 * ε * H := by
        have h1 : (N₁ : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) := by
          linarith only [show (0 : ℝ) ≤ U₁ + Δ_sp + B_dm + C₀' + 10 by positivity]
        have h2 : (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) ≤ (N₁ + U₁ + Δ_sp + B_dm + C₀' + 10 : ℝ) * (J + 1 : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ J + 1 by omega))
        have h3 : (1 / 10^11 : ℝ) * (ε * s) * H ≤ 0.0001 * ε * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (mul_le_of_le_one_right hε0.le hs1) (by positivity) (by norm_num)) hHR_pos.le
        exact h1.trans (h2.trans (hC_s.trans h3))
      have hXex_bd : (X_excl.card : ℝ) ≤ 0.00002 * ε * H := by
        have h1 := hXexcl_Tu.trans (div_le_self (by positivity) hTu1)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβe (by norm_num : (0 : ℝ) ≤ 0.00002)) hHR_pos.le
        linarith only [h1, h2]
      have hXc_bd : ((J + 1) * X_cut.card + 2 * tailMass G ∅ J : ℝ) ≤ 0.001 * ε * H := by
        have h1 := hXcut_bd.trans (min_le_left _ _)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβe (by norm_num : (0 : ℝ) ≤ 0.001)) hHR_pos.le
        linarith only [h1, h2]
      have hFN_bd : (F_all.card : ℝ) + N_all.card ≤ 0.002 * ε * H := by
        have hnat : F_all.card + N_all.card ≤ 528 * (Δ_sp + 1) * K_bun := by
          have hN' : N_all.card ≤ Δ_sp * (528 * K_bun) := hN_card.trans (Nat.mul_le_mul_left _ hF_card)
          calc F_all.card + N_all.card ≤ 528 * K_bun + Δ_sp * (528 * K_bun) := Nat.add_le_add hF_card hN'
            _ = 528 * (Δ_sp + 1) * K_bun := by ring
        have h1 : (F_all.card : ℝ) + N_all.card ≤ 0.00001 * β * H :=
          (by exact_mod_cast hnat : (F_all.card : ℝ) + N_all.card ≤ 528 * (Δ_sp + 1 : ℝ) * K_bun).trans
            (hFN_Tu.trans (div_le_self (by positivity) hTu1))
        have h2 : 0.00001 * β * H ≤ 0.002 * ε * H :=
          mul_le_mul_of_nonneg_right (by linarith only [hβe, hβ]) hHR_pos.le
        exact h1.trans h2
      have hNk_bd : ((Δ_sp * N_all.card : ℕ) : ℝ) ≤ 0.001 * ε * H :=
        hNall_kids.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβe (by norm_num : (0 : ℝ) ≤ 0.001)) hHR_pos.le)
      linarith only [hBadR, hN1_bd, hXex_bd, hXc_bd, hFN_bd, hNk_bd, hε0, hHR_pos]
    have h1 : (leafCount G : ℝ) ≤ (univ.filter Tc).card + BadLf.card := by exact_mod_cast hlf_map
    have h2 : (0 : ℝ) ≤ ε * H := mul_nonneg hε0.le hHR_pos.le
    linarith only [hlfR, h1, hBad_le, h2]
  have hM_s : (M_cut * (M_cut + 1)^4 : ℝ) ≤ ε * v₀ / 10^4 := by
    have h1 := (div_le_iff₀ hs0).1 hv0_4
    have h2 : (M_cut * (M_cut + 1)^4 : ℝ) ≤ (M_cut * (M_cut + 1)^4 + 1 : ℝ) := by linarith only []
    have h3 := mul_le_mul_of_nonneg_right hs_ε (Nat.cast_nonneg (α := ℝ) v₀)
    have h4 : 10^4 * (M_cut * (M_cut + 1)^4 : ℝ) ≤ v₀ * s := by
      linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10^4), h1]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10^4)]
    linarith only [h4, h3]
  have hXe : (X_excl.card : ℝ) ≤ 0.01 * ε * H := by
    have h1 := hXexcl_Tu.trans (div_le_self (by positivity) hTu1)
    have h2 : 0.00002 * β * H ≤ 0.01 * ε * H :=
      mul_le_mul_of_nonneg_right (by linarith only [hβe, hβ]) hHR_pos.le
    exact h1.trans h2
  obtain ⟨D⟩ := deal_units (fun x : X => (U.C x).length) pc X_excl Tc (T_u := T_u) (u := u) (v₀ := v₀) (H := H) (W := W) (b' := b') (K_bun := K_bun) (M_cut := M_cut) (ε₃ := ε) (β := β)
    (by omega) (by omega) hu hβ hβ1 (by omega) hv0_1 hQ5_H hH_b'.2 h_len_cls h_nonlg_le
    (by zify; linarith only [htot_eq_int, hsh.he]) (by zify; linarith only [htot_eq_int, h2e, hsh.he, hsh.hW])
    (fun p => by convert hpc_excl p) hXexcl_Tu hM_le hM_beta_v0 hM_s x₀ hx₀_len
    (mem_union_left _ (hX₀_sub (mem_union_left _ (mem_union_left _ (mem_singleton_self x₀))))) hKbun_Tu (by convert htot3) hXe hε0.le
  exact ⟨
    { H := H, I := I, mJ := mJ, N := N, b' := b', T' := T', q_tip := q_tip, l := l,
      A := A, g_st := g_st, EA := EA, a₀ := a₀, S_st := S_st,
      X := X, fX := fX, U := U, x₀ := x₀, ct_u := ct_u, hx₀ := hx₀_up, hx₀_lg := hx₀_len, hx₀_uniq := hx₀_uniq,
      hct_u := hct_u, hct_bd := hct_bd, h_len_cls := h_len_cls, h_one_kid := h_one_kid,
      c₀ := c₀, x_sp := x_sp, ct_sp := ct_sp, su := su, hsu_len := hsu_len, hsu_inj := hsu_inj,
      hsu_up := fun i => ⟨y_sp i, (hsp_all i).1, (hsp_all i).2.1, hsu_up' i⟩,
      hsu_ct := hsu_ct, hsu_ne_x₀ := hsu_ne_x₀,
      X_cut := X_cut,
      hx₀_cut := hX₀_sub (mem_union_left _ (mem_union_left _ (mem_singleton_self x₀))),
      hsu_cut := fun i => hX₀_sub (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, y_sp i, hsu_up' i⟩))),
      hcon_cut := fun x a hx => hX₀_sub (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, a, hx⟩))),
      hsm_cut := fun x i hx => hX₀_sub (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, i, hx⟩))),
      htight_cut := fun x hx y hy y' hy' h1 h2 => by
        refine hXcut_tight x hx y hy y' hy' ?_ ?_
        · rcases h1 with h1 | h1 <;> [exact .inl (by simp [par_X, h1]); exact .inr (by simp [par_X, h1])]
        · rcases h2 with h2 | h2 <;> [exact .inl (by simp [par_X, h2]); exact .inr (by simp [par_X, h2])],
      K_bun := K_bun, hKbun_eq := rfl, cu := cu, F_all := F_all, N_all := N_all, X_excl := X_excl,
      hF_def := hF_def, hN_def := hN_def, hXexcl_def := rfl,
      hcu_len := hcu_len, hcu_inj := hcu_inj, hcu_not_cut := hcu_not_cut, hcu_not_inl := hcu_not_inl,
      hN_not_cut := hN_not_cut, hN_not_inl := hN_not_inl, hN_deg := hN_deg,
      hcu_be := hcu_be, hcu_bu := hcu_bu,
      K_tot := D.K_tot, K_gr := D.K_gr, K_rows := D.K_rows, v := D.V 0, V := D.V,
      base_all := D.base_all, hf := D.hf, base := D.base,
      hK_split := D.split, hKgr_hi := D.gr_hi, hbase_all_excl := D.excl,
      hbase_all_eq := fun x hx y hy hup => D.eq x hx y hy
        (hpc_eq x (fun h => hx (mem_union_left _ h)) y (fun h => hy (mem_union_left _ h)) (by dsimp only [par_X]; rw [hup])),
      hbase_def := D.base_def, hV0_eq := rfl,
      hV_sum := fun j c β' => (sum_congr rfl fun x _ => by fin_cases j <;> exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl).trans (D.sum j c β'),
      h_v_lt := D.v_lt, h_v_ge := D.v_ge, h_Krows_ge := D.rows_ge, h_Kgr_ge := D.gr_ge,
      h_Krows_le := D.rows_le, h_Ktot_hi := D.tot_hi,
      h_mJ_ok := ⟨hI, hmJ1, hI_top, hJ_hi⟩,
      h_even_ok := ⟨hBb', hT2, hT3, hH_eq⟩,
      h_q_ok := hq_ok,
      h_sp_ok := ⟨hsp1, hsp2', hsp3, hsp4, hsp5, hsp6, hsp7, hsp8⟩,
      h_row_sh_fit := D.sh_fit,
      h_gl_sh_fit := Nat.mul_le_mul_left _ ((card_le_card fun x hx => by
        obtain ⟨h1, h2, -⟩ := ((@mem_filter _ _ (_) _ _).1 hx).2; exact (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, h1, h2⟩).trans D.gl_fit),
      h_Aty_fit := D.Aty_fit,
      h_Kbun_fit := D.Kbun_fit, h_V3_ge := D.V3_ge,
      h_nonrow_lg_pkts := D.nonrow_lg, h_nonrow_sh_units := D.nonrow_sh,
      h_row_lg_ge := D.row_lg,
      h_Xcut_bd := hXcut_bd, h_Nall_kids := hNall_kids, h_Kbun_le := hKbun_le,
      h_m_bd := hm_bd, h_N_le := hNN1, h_max_deg := hmax_deg }⟩

end LargeTrees.LongChains

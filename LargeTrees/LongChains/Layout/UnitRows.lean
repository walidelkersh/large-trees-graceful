import LargeTrees.LongChains.Boundary.Bundle
import LargeTrees.LongChains.Boundary.BundleCount
import LargeTrees.LongChains.Deficits.Shortest
import LargeTrees.LongChains.Tree.PacketForest

/-!
# Classes 3 and 4: units dealt into rows

`UnitRows`: a tree cut into units, with a start, a small set `X_cut` of frozen units, forks `cu` for the bundles, reserved greedy units `N_all`, and all other units dealt evenly into `K_tot` classes, `K_rows` of which become rows.
Class 3 fills it from `RowPack`; Class 4 has no forks (`C = Empty`), its frozen units contain the big hubs and `N_all` holds the contacts.
`Tc`: units that may be tilted. `ε₃`: how many of them there are. `sz1`–`sz3`: the tree is large.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree
open scoped Classical

structure UnitRows {n : ℕ} (G : SimpleGraph (Fin n)) {C E : Type} (K : Fk C E) (kq : ℕ → ℝ) (U₁ T_u u v₀ Δ : ℕ)
    (ε₃ β ρ₂ X₀ X₁ η : ℝ) (B_lay N₁ W : ℕ) (e b : ℤ) where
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
  /-- Units on the start are frozen, or single without frozen children. -/
  hcon_cut : ∀ x a, U.up x = .inl a → x ∉ X_cut → (U.C x).length = 1 ∧ ∀ y, U.up y = .inr x → y ∉ X_cut
  hsm_cut : ∀ x i, U.up x = .inr (su i) → x ∈ X_cut
  htight_cut : ∀ x, x ∉ X_cut → ∀ y ∈ X_cut, ∀ y' ∈ X_cut,
    (U.up x = .inr y ∨ U.up y = .inr x) → (U.up x = .inr y' ∨ U.up y' = .inr x) → y = y'
  K_bun : ℕ
  hKbun_eq : K_bun = ∑ j : Fin mJ, bn kq X₀ X₁ (2 * U₁) b' j.1
  cu : Fin K_bun → C → X
  F_all : Finset X
  N_all : Finset X
  X_excl : Finset X
  hF_def : ∀ x, x ∈ F_all ↔ ∃ r c, x = cu r c
  hN_F : ∀ y ∈ N_all, y ∉ F_all
  hN_nb : ∀ y ∉ F_all, ∀ x ∈ F_all, (U.up x = .inr y ∨ U.up y = .inr x) → y ∈ N_all
  hXexcl_def : X_excl = X_cut ∪ (F_all ∪ N_all)
  hcu_len : ∀ r c, (U.C (cu r c)).length = 1
  hcu_inj : ∀ r r' c c', cu r c = cu r' c' → r = r' ∧ c = c'
  hcu_not_cut : ∀ r c, cu r c ∉ X_cut
  hcu_not_inl : ∀ r c a, U.up (cu r c) ≠ .inl a
  hN_not_cut : ∀ y ∈ N_all, y ∉ X_cut
  hN_deg : ∀ y ∈ N_all, (U.C y).length = 1 → (univ.filter fun x => U.up x = .inr y ∧ x ∉ N_all).card ≤ Δ
  hcu_be : ∀ r e, U.up (cu r (K.e1 e)) = .inr (cu r (K.e2 e)) ∨ U.up (cu r (K.e2 e)) = .inr (cu r (K.e1 e))
  hcu_bu : ∀ r r' c c', U.up (cu r c) = .inr (cu r' c') →
    r = r' ∧ ∃ e, (K.e1 e = c ∧ K.e2 e = c') ∨ (K.e1 e = c' ∧ K.e2 e = c)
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
  Tc : X → Prop
  hTc : ∀ x, Tc x → (U.C x).length = 1 ∧ ∀ y, U.up y = .inr x → ¬ Tc y
  hV_sum : ∀ (j : Fin 4) (c : Fin K_tot) (β' : Bool),
    ∑ x ∈ univ.filter (fun x => base_all x = some c ∧ hf x = β'),
      (match j with
       | 0 => if T_u * (2 * W + 1) ≤ (U.C x).length then 1 else 0
       | 1 => if (U.C x).length = 1 then 1 else 0
       | 2 => if ¬ (T_u * (2 * W + 1) ≤ (U.C x).length) ∧ (U.C x).length ≠ 1 then 1 else 0
       | 3 => if Tc x then 1 else 0) = V j
  x₁ : X
  y₁ : X
  hx₁ : (U.C x₁).length = 1 ∧ (∀ y, U.up y ≠ .inr x₁) ∧ U.up x₁ = .inr y₁ ∧ x₁ ∉ X_cut ∧ x₁ ∉ F_all ∧ base x₁ = none
  h_v_lt : v < v₀
  h_v_ge : 240000 ≤ v
  h_Krows_ge : 1 ≤ K_rows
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
  h_V3_ge : (ε₃ / 40) * (H : ℝ) / K_tot ≤ V 3
  h_nonrow_lg_pkts : ((univ.filter fun x : X => T_u * (2 * W + 1) ≤ (U.C x).length ∧ base x = none).card : ℝ) * (3 * T_u + 7) ≤ 0.09 * β * H
  h_nonrow_sh_units : ((univ.filter fun x : X => ¬ (T_u * (2 * W + 1) ≤ (U.C x).length) ∧ base x = none).card : ℝ) ≤ 0.0002 * β * H
  h_row_lg_ge : (H : ℝ) / (4 * T_u) ≤ (2 * v * K_rows : ℕ)
  h_cut1 : (X_cut.card : ℝ) ≤ 0.001 * β * H
  h_cut2 : (X_cut.card : ℝ) ≤ η * b' / 40
  h_cut3 : (X_cut.card : ℝ) ≤ ρ₂ * b' / 10^10
  h_Kbun_le : (K_bun : ℝ) ≤ ρ₂ * H
  h_N_le : N ≤ N₁
  sz1 : 10^9 * (u : ℝ) * T_u * v₀ / (β * ρ₂) ≤ H
  sz2 : (2 * (N₁ + 2 * U₁ + 2) + 36 * U₁ + 100 : ℝ) ≤ 0.1 * b'
  sz3 : (4 * U₁ + 4 : ℝ) ≤ 0.001 * β * H

attribute [instance] UnitRows.fX

end LargeTrees.LongChains

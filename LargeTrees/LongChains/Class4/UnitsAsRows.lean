import LargeTrees.LongChains.Class4.PathRows
import LargeTrees.LongChains.Layout.UnitRows
import LargeTrees.LongChains.Tree.DealUnits

/-!
# Class 4: the units as rows

`uPar U`: the unit above. **`rows4`**: the row record `UnitRows` for the fork-free pattern `kP`, from the start, the units, the cut, the greedy units `Na` and the dealing `D`. There are no fork units, so every fork field is empty.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The unit above, `none` on the start. -/
def uPar {A : Finset (Fin n)} {X : Type} [Fintype X] (U : USplit G A X) (x : X) : Option X := (U.up x).elim (fun _ => none) some

theorem uPar_some {A : Finset (Fin n)} {X : Type} [Fintype X] {U : USplit G A X} {x y : X} : uPar U x = some y ↔ U.up x = .inr y := by
  unfold uPar; rcases U.up x with a | z <;> simp

theorem uPar_none {A : Finset (Fin n)} {X : Type} [Fintype X] {U : USplit G A X} {x : X} : uPar U x = none ↔ ∃ a, U.up x = .inl a := by
  unfold uPar; rcases U.up x with a | z <;> simp

/-- **Rows for Class 4.** -/
def rows4 {kq : ℕ → ℝ} {U₁ T_u u v₀ Δ B_lay N₁ W : ℕ} {ε₃ β ρ₂ X₀ X₁ η : ℝ} {e b : ℤ} {H I mJ N b' T' q_tip : ℕ} {l : ℤ} {A : Finset (Fin n)} {g_st : Fin n → ℤ} {EA : Multiset (Fin n × Fin n)} {a₀ : Fin n}
    (S_st : StartT G H N q_tip W e b l A g_st EA a₀) {X : Type} [fX : Fintype X] (U : USplit G A X) (x₀ : X) (ct_u : X → ℤ) (hx₀ : U.up x₀ = .inl a₀) (hx₀_lg : T_u*(2*W+1) ≤ (U.C x₀).length)
    (hct_u : ∀ x v, x ≠ x₀ → U.up x = .inl v → g_st v = l + ((2*W+1)*ct_u x + e + W/2 + b))
    (hct_bd : ∀ ln h0 x c, (U.uf ln h0 x₀ ct_u).up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N)
    (h_len : ∀ x, (U.C x).length = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ (U.C x).length = 2*(2*d+1)) ∨ (T_u*(2*W+1) ≤ (U.C x).length ∧ (U.C x).length ≤ 3*(T_u*(2*W+1))))
    (h_one : ∀ x, (U.C x).length ≠ 1 → ∃ y, U.up y = .inr x ∧ ∀ y', U.up y' = .inr x → y' = y)
    (c₀ : ℕ) (x_sp : ℕ → ℕ) (ct_sp : ℕ → ℤ) (su : Fin U₁ → X) (hsu_len : ∀ i, (U.C (su i)).length = 1) (hsu_inj : Function.Injective su) (hsu_up : ∀ i, ∃ a ∈ A, a ≠ a₀ ∧ U.up (su i) = .inl a) (hsu_ct : ∀ i, ct_u (su i) = ct_sp i.1) (hsu_ne : ∀ i, su i ≠ x₀)
    (cut Na : Finset X) (tp : X → X) (x₀_cut : x₀ ∈ cut) (su_cut : ∀ i, su i ∈ cut) (con_cut : ∀ x a, U.up x = .inl a → x ∉ cut → (U.C x).length = 1 ∧ ∀ y, U.up y = .inr x → y ∉ cut) (sm_cut : ∀ x i, U.up x = .inr (su i) → x ∈ cut)
    (tight : ∀ x ∉ cut, ∀ y ∈ cut, ∀ y' ∈ cut, (uPar U x = some y ∨ uPar U y = some x) → (uPar U x = some y' ∨ uPar U y' = some x) → y = y') (htp : ∀ x y, uPar U x = some y → y ∉ cut → tp x = tp y) (Na_cut : ∀ y ∈ Na, y ∉ cut)
    (Na_deg : ∀ y ∈ Na, (U.C y).length = 1 → (univ.filter fun x => U.up x = .inr y ∧ x ∉ Na).card ≤ Δ) (Tc : X → Prop) (hTc : ∀ x, Tc x → (U.C x).length = 1 ∧ ∀ y, U.up y = .inr x → ¬ Tc y)
    (D : Dealt (fun x => (U.C x).length) tp (cut ∪ (∅ ∪ Na)) Tc T_u u v₀ H W b' (∑ j : Fin mJ, bn kq X₀ X₁ (2*U₁) b' j.1) ε₃ β)
    (x₁ y₁ : X) (hx₁ : (U.C x₁).length = 1 ∧ (∀ y, U.up y ≠ .inr x₁) ∧ U.up x₁ = .inr y₁ ∧ x₁ ∉ cut ∧ x₁ ∈ Na)
    (h_mJ : I + 2*U₁ = H ∧ 1 ≤ mJ ∧ I ≤ 2^(mJ-1)*(2*U₁) ∧ 2^mJ*(2*U₁) ≤ 4*H) (h_even : B_lay ≤ b' ∧ 2*b' ≤ T' ∧ T' ≤ 3*b' ∧ 20*u*b' + 2*T' = H)
    (h_q : 1 ≤ q_tip ∧ 2*q_tip ≤ H ∧ 20*(N₁ + 2*U₁ + 2) ≤ H ∧ 2*(N₁ + 2*U₁ + 2) < H)
    (h_sp : (1 ≤ c₀ ∧ c₀ + 1 ≤ U₁) ∧ (∀ i < U₁, (ct_sp i - x_sp i).natAbs + (2*i + 2) = H) ∧
      (∀ i < U₁, (10^60*(3*U₁ + 1) + U₁ + 10) ≤ x_sp i ∧ x_sp i + (10^60*(3*U₁ + 1) + U₁ + 10) + 1 ≤ H) ∧ (∀ i < U₁, ∀ j < U₁, i < j → x_sp i + 2 ≤ x_sp j ∨ x_sp j + 2 ≤ x_sp i) ∧
      ((∀ i < U₁, 2*x_sp i + 2 ≤ H) ∨ ∀ i < U₁, H + 2 ≤ 2*x_sp i) ∧ (U₁ < H - q_tip ∧ (H - q_tip) + U₁ < H) ∧
      (∀ i, fok U₁ c₀ (.g i none) → H - q_tip ≠ x_sp i ∧ H - q_tip ≠ H - x_sp i ∧ H - q_tip ≠ H - 1 - x_sp i) ∧ (∀ i < U₁, x_sp i ≤ N₁ + 2*U₁ + 2 ∨ (H ≤ x_sp i + (N₁ + 2*U₁ + 2) ∧ x_sp i ≤ H)))
    (cut1 : (cut.card : ℝ) ≤ 0.001*β*H) (cut2 : (cut.card : ℝ) ≤ η*b'/40) (cut3 : (cut.card : ℝ) ≤ ρ₂*b'/10^10) (hKb : ((∑ j : Fin mJ, bn kq X₀ X₁ (2*U₁) b' j.1 : ℕ) : ℝ) ≤ ρ₂*H) (hN : N ≤ N₁)
    (sz1 : 10^9*(u:ℝ)*T_u*v₀/(β*ρ₂) ≤ H) (sz2 : (2*(N₁ + 2*U₁ + 2) + 36*U₁ + 100 : ℝ) ≤ 0.1*b') (sz3 : (4*U₁ + 4 : ℝ) ≤ 0.001*β*H) :
    UnitRows G kP kq U₁ T_u u v₀ Δ ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b where
  H := H
  I := I
  mJ := mJ
  N := N
  b' := b'
  T' := T'
  q_tip := q_tip
  l := l
  A := A
  g_st := g_st
  EA := EA
  a₀ := a₀
  S_st := S_st
  X := X
  fX := fX
  U := U
  x₀ := x₀
  ct_u := ct_u
  hx₀ := hx₀
  hx₀_lg := hx₀_lg
  hct_u := hct_u
  hct_bd := hct_bd
  h_len_cls := h_len
  h_one_kid := h_one
  c₀ := c₀
  x_sp := x_sp
  ct_sp := ct_sp
  su := su
  hsu_len := hsu_len
  hsu_inj := hsu_inj
  hsu_up := hsu_up
  hsu_ct := hsu_ct
  hsu_ne_x₀ := hsu_ne
  X_cut := cut
  hx₀_cut := x₀_cut
  hsu_cut := su_cut
  hcon_cut := con_cut
  hsm_cut := sm_cut
  htight_cut := fun x hx y hy y' hy' h h' => tight x hx y hy y' hy' (h.imp uPar_some.2 uPar_some.2) (h'.imp uPar_some.2 uPar_some.2)
  K_bun := ∑ j : Fin mJ, bn kq X₀ X₁ (2*U₁) b' j.1
  hKbun_eq := rfl
  cu := fun _ c => c.elim
  F_all := ∅
  N_all := Na
  X_excl := cut ∪ (∅ ∪ Na)
  hF_def := fun x => ⟨fun h => absurd h (not_mem_empty x), fun ⟨_, c, _⟩ => c.elim⟩
  hN_F := fun y _ => not_mem_empty y
  hN_nb := fun _ _ x hx => absurd hx (not_mem_empty x)
  hXexcl_def := rfl
  hcu_len := fun _ c => c.elim
  hcu_inj := fun _ _ c => c.elim
  hcu_not_cut := fun _ c => c.elim
  hcu_not_inl := fun _ c => c.elim
  hN_not_cut := Na_cut
  hN_deg := Na_deg
  hcu_be := fun _ e => e.elim
  hcu_bu := fun _ _ c => c.elim
  K_tot := D.K_tot
  K_gr := D.K_gr
  K_rows := D.K_rows
  v := D.V 0
  V := D.V
  base_all := D.base_all
  hf := D.hf
  base := D.base
  hK_split := D.split
  hKgr_hi := D.gr_hi
  hbase_all_excl := D.excl
  hbase_all_eq := fun x hx y hy h => D.eq x hx y hy (htp x y (uPar_some.2 h) fun h' => hy (mem_union_left _ h'))
  hbase_def := D.base_def
  hV0_eq := rfl
  Tc := Tc
  hTc := hTc
  hV_sum := D.sum
  x₁ := x₁
  y₁ := y₁
  hx₁ := ⟨hx₁.1, hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2.1, not_mem_empty _, by rw [D.base_def, D.excl x₁ (mem_union_right _ (mem_union_right _ hx₁.2.2.2.2))]⟩
  h_v_lt := D.v_lt
  h_v_ge := D.v_ge
  h_Krows_ge := D.rows_ge
  h_Krows_le := D.rows_le
  h_Ktot_hi := D.tot_hi
  h_mJ_ok := h_mJ
  h_even_ok := h_even
  h_q_ok := h_q
  h_sp_ok := h_sp
  h_row_sh_fit := D.sh_fit
  h_gl_sh_fit := Nat.mul_le_mul_left _ ((card_le_card fun x hx => by
    obtain ⟨h1, h2, -⟩ := ((@mem_filter _ _ (_) _ _).1 hx).2; exact (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, h1, h2⟩).trans D.gl_fit)
  h_Aty_fit := D.Aty_fit
  h_Kbun_fit := D.Kbun_fit
  h_V3_ge := D.V3_ge
  h_nonrow_lg_pkts := D.nonrow_lg
  h_nonrow_sh_units := D.nonrow_sh
  h_row_lg_ge := D.row_lg
  h_cut1 := cut1
  h_cut2 := cut2
  h_cut3 := cut3
  h_Kbun_le := hKb
  h_N_le := hN
  sz1 := sz1
  sz2 := sz2
  sz3 := sz3

end LargeTrees.LongChains

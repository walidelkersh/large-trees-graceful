import LargeTrees.LongChains.Boundary.BundleCount
import LargeTrees.LongChains.Rows.MainFamily

/-!
# Classes 3/4: loads of main rows and bundles, slot by slot

`load0` … `load3`: load of a slot by the main rows. `Bd`, `BdL`: load of a label (with the mirror images of centres) and of a length by the bundles on all scales, with the bounds from the profile; `BdS_le`, `BdLS_eq`: the same for the rows moved inwards.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

section bulk
variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]
variable {H u b T m q L : ℕ} {θ B ω X₀ X₁ : ℝ} {w : ℕ → ℝ} {Z : Bulk R J₀ E₀ St} (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hw : BaseW (20*u) w)
  {P₀ P₁ : Law (Fin (20*(u*b)))} {Zs : Law (Fin (q+13+1) → Fin (20*(u*b)))} {F : Law (Fin (0+13+1) → Fin (20*(u*b)))}

theorem load_nn' (hL : 0 < L) (z : Fin 4 × Fin H) : 0 ≤ Z.load hu hb hH hw hL m θ Zs F z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pr_nn _

theorem load0 (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) {x : Fin H} (hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)) :
    Z.load hu hb hH hw hL m θ Zs F (0, x) = ∑ p : Z.V 0, den (20*u) m θ w b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) x + Fintype.card Z.An * (labOf Zs (x-T) + L * labOf F (x-T) - mean P₀ fun a => ch ((a:ℕ) = x-T)) := by
  refine (bk_lab hu hb hH hw ok h0 h1 hs hL (strL (fitT hH) Zs F) 0 x).trans ?_
  rw [if_neg (by decide), if_pos rfl, strL_lab, if_pos hx, str_first (fitT hH) z0, if_pos hx, zero_add]

theorem load1 (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (x : Fin H) :
    Z.load hu hb hH hw hL m θ Zs F (1, x) = ∑ p : Z.V 1, den (20*u) m θ w b T (Z.κ p.1.1 p.1.2) (Z.β p.1.1 p.1.2) x := by
  refine (bk_lab hu hb hH hw ok h0 h1 hs hL (strL (fitT hH) Zs F) 1 x).trans ?_
  rw [if_neg (by decide), if_neg (by decide), add_zero, mul_zero, add_zero]

theorem load2 (ok : Z.Ok) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ w B ω) (hL : 0 < L) (z0 : ∀ f : ℕ → ℝ, mean Zs (fun ω => f (ω 0)) = mean P₀ fun a => f a) {x : Fin H} (hx : T ≤ x.1 ∧ x.1 < T + 20*(u*b)) :
    Z.load hu hb hH hw hL m θ Zs F (2, x) = Fintype.card Z.An * mean P₀ fun a => ch ((a:ℕ) = x-T) := by
  refine (bk_lab hu hb hH hw ok h0 h1 hs hL (strL (fitT hH) Zs F) 2 x).trans ?_
  haveI : IsEmpty (Z.V 2) := ⟨fun p => ok.c2 _ _ p.2⟩
  rw [univ_eq_empty (α := Z.V 2), sum_empty, if_pos rfl, if_neg (by decide), str_first (fitT hH) z0, if_pos hx, zero_add, add_zero]

/-- Densities are bounded. -/
theorem den_le (hu : 0 < u) (hb : 0 < b) (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω) (hW : 0 < tw (20*u) X₀ X₁) {κ : ℕ} (hκ : κ ≠ 3 ∧ κ ≤ 5) (β : Bool) (x : ℕ) :
    den (20*u) m θ (baseW (20*u) X₀ X₁) b T κ β x ≤ (4/tw (20*u) X₀ X₁ + (B*(12*θ^2 + 4/(2*m+1)) + 17*ω))/b := by
  have hN : 0 < 20*u := by omega
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 := hs.om0 h0
  have r0 : 0 ≤ B*(12*θ^2 + 4/(2*m+1)) + 17*ω := by positivity
  unfold den
  split_ifs with h
  swap
  · positivity
  refine div_le_div_of_nonneg_right ?_ b0.le
  have hj := tb_lt β ((Nat.div_lt_iff_lt_mul hb).2 (by omega : x - T < 20*u*b))
  set j := tb (20*u) β ((x-T)/b)
  have l0 : lb (20*u) m θ (baseW (20*u) X₀ X₁) 0 j ≤ 2/tw (20*u) X₀ X₁ := by
    rw [lb_ul]; exact div_le_div_of_nonneg_right (by linarith [(ul_mem (X₀ := X₀) (X₁ := X₁) (20*u) j).1]) hW.le
  have e4 : 4/tw (20*u) X₀ X₁ = 2*(2/tw (20*u) X₀ X₁) := by ring
  have t0 : 0 ≤ 2/tw (20*u) X₀ X₁ := by positivity
  have hp := (abs_le.1 (lb_pair hw hN h0 h1 hs (.inl ⟨rfl, rfl⟩ : Opp 1 2) hj)).2
  have hq := (abs_le.1 (lb_pair hw hN h0 h1 hs (.inr ⟨rfl, rfl⟩ : Opp 4 5) hj)).2
  have nn {k : ℕ} (hk : k ≠ 3) := lb_nn hw hN h0 h1 hs hk hj
  have n1 := nn (k := 1) (by decide); have n2 := nn (k := 2) (by decide); have n4 := nn (k := 4) (by decide); have n5 := nn (k := 5) (by decide)
  have hc : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 4 ∨ κ = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> linarith
end bulk

section bdry
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {I U A : ℕ} {Q : ℕ → ℕ} {B : Bun J E} {η : ℕ → ℝ} {m : ℕ}

/-- Load of a label by all bundles, including mirror images of centres. -/
def Bd (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I m x : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ i, (bl1 U Q η I (B.a i) j x + if B.ce i then bl1 U Q η I (B.a i) j (I-x) + bl1 U Q η I (B.a i) j (I-1-x) else 0)
/-- Load of a length by all bundles. -/
def BdL (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I m d : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ e, be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false d) (dfc I (B.σ e) (B.τ e) true d)

omit [DecidableEq J] [Fintype E] in
theorem Bd_nn (hη : ∀ j, 0 ≤ η j) (x : ℕ) : 0 ≤ Bd B U Q η I m x := sum_nonneg fun j _ => sum_nonneg fun i _ => add_nonneg (bl1_nn hη _ _ _ _) (by
  split_ifs; exacts [add_nonneg (bl1_nn hη _ _ _ _) (bl1_nn hη _ _ _ _), le_rfl])

omit [DecidableEq J] in
theorem BdL_eq (d : Fin I) : ∑ j ∈ range m, B.load U Q η I j (3, d) = BdL B U Q η I m d := sum_congr rfl fun _ _ => load_c3 _ _ _ _ _ _ _

omit [DecidableEq J] in
theorem BdL_nn (hη : ∀ j, 0 ≤ η j) {d : ℕ} (hd : d < I) : 0 ≤ BdL B U Q η I m d := BdL_eq (B := B) (U := U) (Q := Q) (η := η) (m := m) ⟨d, hd⟩ ▸ sum_nonneg fun j _ => B.load_nn hη j _

/-- Centre loads by number. -/
def Bc (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I m x : ℕ) : ℝ := if h : x < I then ∑ j ∈ range m, B.load U Q η I j (1, ⟨x, h⟩) else 0

omit [DecidableEq J] in
theorem Bc_nn (hη : ∀ j, 0 ≤ η j) (x : ℕ) : 0 ≤ Bc B U Q η I m x := by unfold Bc; split_ifs; exacts [sum_nonneg fun j _ => B.load_nn hη j _, le_rfl]

omit [DecidableEq J] in
theorem Bd_split (hη : ∀ j, 0 ≤ η j) (x : Fin I) : ∑ j ∈ range m, B.load U Q η I j (0, x) + (Bc B U Q η I m x + Bc B U Q η I m (I-x) + Bc B U Q η I m (I-1-x)) ≤ Bd B U Q η I m x := by
  have hc (y : ℕ) : Bc B U Q η I m y ≤ ∑ j ∈ range m, ∑ i, ch (B.ce i) * bl1 U Q η I (B.a i) j y := by
    unfold Bc
    split_ifs with h
    · exact (sum_congr rfl fun j _ => load_c1 _ _ _ _ _ _ _).le
    · exact sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (ch_nn _) (bl1_nn hη _ _ _ _)
  refine (add_le_add (sum_congr rfl fun j _ => load_c0 _ _ _ _ _ _ _).le (add_le_add (add_le_add (hc _) (hc _)) (hc _))).trans (le_of_eq ?_)
  unfold Bd
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : B.ce i
  · rw [if_pos h, ch_of h, ch_not (not_not.2 h)]; ring
  · rw [if_neg h, ch_not h, ch_of h]; ring

omit [DecidableEq J] in
/-- Centres of the bundles are rare. -/
theorem Bc_le (ok : B.Ok A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (hη : ∀ j, 0 ≤ η j) {κ ϑ : ℝ} (k0 : 0 ≤ κ) (t0 : 0 ≤ ϑ) (h : ∀ j, η j ≤ κ ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) (x : Fin I) :
    ∑ j ∈ range m, B.load U Q η I j (1, x) ≤ κ*(1 + 6*ϑ) * ∑ i, (if B.ce i then 1 else 0) / (B.a i : ℝ) := by
  rw [sum_congr rfl fun j _ => load_c1 B U Q η I j x, sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  have h1 := bl1_sum (m := m) (H := I) (x := x) (ok.a1 i).1 (ok.a1 i).2 hU hQ0 hQ hη k0 k0 t0 (fun j _ _ => h j) (fun j _ _ => h j)
  by_cases hc : B.ce i
  · rw [ch_of hc, if_pos hc, one_mul]; refine h1.trans_eq ?_; ring
  · rw [ch_not hc, if_neg hc, zero_mul, zero_div, mul_zero]

/-! ### Rows moved inwards -/
variable {H σ : ℕ}

omit [DecidableEq J] in
theorem loadS_lab {c : Fin 4} (hc : c ≠ 3) (j : ℕ) (x : Fin H) : B.loadS U Q η I σ j (c, x) = if h : σ ≤ x.1 ∧ x.1 - σ < I then B.load U Q η I j (c, ⟨x.1 - σ, h.2⟩) else 0 := if_neg hc
omit [DecidableEq J] in
theorem loadS_len (j : ℕ) (d : Fin H) : B.loadS U Q η I σ j (3, d) = if h : d.1 < I then B.load U Q η I j (3, ⟨d.1, h⟩) else 0 := if_pos rfl

/-- Centre loads by number, moved inwards. -/
def BcS (B : Bun J E) (U : ℕ) (Q : ℕ → ℕ) (η : ℕ → ℝ) (I σ H m x : ℕ) : ℝ := if h : x < H then ∑ j ∈ range m, B.loadS U Q η I σ j ((1, ⟨x, h⟩) : Fin 4 × Fin H) else 0

omit [DecidableEq J] in
theorem BcS_eq (hI : I + 2*σ = H) (x : ℕ) : BcS B U Q η I σ H m x = if σ ≤ x then Bc B U Q η I m (x-σ) else 0 := by
  unfold BcS Bc
  by_cases h1 : σ ≤ x
  · rw [if_pos h1]
    by_cases h2 : x - σ < I
    · rw [dif_pos (by omega : x < H), dif_pos h2]
      exact sum_congr rfl fun j _ => (loadS_lab (by decide) j _).trans (dif_pos ⟨h1, h2⟩)
    · rw [dif_neg h2]
      split_ifs with h3
      · exact sum_eq_zero fun j _ => (loadS_lab (by decide) j _).trans (dif_neg fun h => h2 h.2)
      · rfl
  · rw [if_neg h1]
    split_ifs with h3
    · exact sum_eq_zero fun j _ => (loadS_lab (by decide) j _).trans (dif_neg fun h => h1 h.1)
    · rfl

omit [DecidableEq J] in
/-- Label load of the rows moved inwards. -/
theorem BdS_le (hI0 : 0 < I) (hI : I + 2*σ = H) (hη : ∀ j, 0 ≤ η j) (x : Fin H) :
    ∑ j ∈ range m, B.loadS U Q η I σ j (0, x) + (BcS B U Q η I σ H m x + BcS B U Q η I σ H m (H-x) + BcS B U Q η I σ H m (H-1-x)) ≤ Bd B U Q η I m (if σ ≤ x.1 ∧ x.1-σ < I then x.1-σ else 0) := by
  have hx := x.2
  have big (y : ℕ) (hy : I ≤ y) : Bc B U Q η I m y = 0 := dif_neg (by omega)
  rw [BcS_eq hI, BcS_eq hI, BcS_eq hI]
  by_cases h : σ ≤ x.1 ∧ x.1 - σ < I
  · rw [if_pos h, if_pos h.1, if_pos (by omega), if_pos (by omega), sum_congr rfl fun j _ => (loadS_lab (by decide) j x).trans (dif_pos h)]
    refine le_trans (le_of_eq ?_) (Bd_split hη ⟨x.1-σ, h.2⟩)
    dsimp only
    rw [show H - x.1 - σ = I - (x.1-σ) by omega, show H - 1 - x.1 - σ = I - 1 - (x.1-σ) by omega]
  · rw [if_neg h, sum_congr rfl fun j _ => (loadS_lab (by decide) j x).trans (dif_neg h), sum_const_zero, zero_add]
    have h0 := Bd_split (B := B) (U := U) (Q := Q) (η := η) (m := m) hη ⟨0, hI0⟩
    have n0 : 0 ≤ ∑ j ∈ range m, B.load U Q η I j (0, ⟨0, hI0⟩) := sum_nonneg fun j _ => B.load_nn hη j _
    have n1 := Bc_nn (B := B) (U := U) (Q := Q) (I := I) (m := m) hη
    dsimp only at h0
    have e1 : (if σ ≤ x.1 then Bc B U Q η I m (x-σ) else 0) = 0 := by split_ifs with h1; exacts [big _ (by omega), rfl]
    have e3 : (if σ ≤ H-1-x.1 then Bc B U Q η I m (H-1-x-σ) else 0) = 0 := by split_ifs with h1; exacts [big _ (by omega), rfl]
    have e2 : (if σ ≤ H-x.1 then Bc B U Q η I m (H-x-σ) else 0) ≤ Bc B U Q η I m 0 := by
      split_ifs with h1
      · by_cases h2 : I ≤ H-x-σ
        · rw [big _ h2]; exact n1 0
        · rw [show H-x.1-σ = 0 by omega]
      · exact n1 0
    rw [e1, e3]; linarith [n1 (I-0), n1 (I-1-0)]

omit [DecidableEq J] in
theorem BdLS_eq (d : Fin H) : ∑ j ∈ range m, B.loadS U Q η I σ j (3, d) = if d.1 < I then BdL B U Q η I m d else 0 := by
  split_ifs with h
  · rw [← BdL_eq ⟨d.1, h⟩]; exact sum_congr rfl fun j _ => (loadS_len j d).trans (dif_pos h)
  · exact sum_eq_zero fun j _ => (loadS_len j d).trans (dif_neg h)
end bdry
section prof
variable {N : ℕ} {X₀ X₁ : ℝ}

theorem ulE_at {b T j r : ℕ} (hj : j < N) (hr : r < b) : ulE N X₀ X₁ b T (T+(j*b+r)) = ul N X₀ X₁ j := by
  have h1 : (j+1)*b ≤ N*b := Nat.mul_le_mul_right b hj
  rw [Nat.succ_mul] at h1
  unfold ulE
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, mul_comm j b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

/-- Total profile of the labels. -/
theorem ulE_sum {b T : ℕ} (hb : 0 < b) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hN : 1 ≤ N) : ∑ y ∈ range (N*b), ulE N X₀ X₁ b T (T+y) ≤ b*(2*X₁+3)/2 := by
  have h2 : ∑ y ∈ range (N*b), ulE N X₀ X₁ b T (T+y) = ∑ y ∈ range (N*b), ul N X₀ X₁ (y/b) := sum_congr rfl fun y hy => by
    unfold ulE; rw [if_pos ⟨by omega, by have := mem_range.1 hy; omega⟩, Nat.add_sub_cancel_left]
  have h3 : ∀ k, ∑ y ∈ range (k*b), ul N X₀ X₁ (y/b) = b * ∑ j ∈ range k, ul N X₀ X₁ j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      rw [sum_congr rfl fun r hr => by rw [mul_comm k b, Nat.mul_add_div hb, Nat.div_eq_of_lt (mem_range.1 hr), add_zero], sum_const, card_range, nsmul_eq_mul]
  rw [h2, h3, sum_ul]
  have := mul_le_mul_of_nonneg_left (uw_sum h0 h1 hN) (Nat.cast_nonneg (α := ℝ) b)
  linarith

/-- No profile at the short lengths. -/
theorem uwE_short {u b d : ℕ} (hb : 0 < b) (hu : 0 < u) (h0 : 0 < X₀) (h1 : X₀ < X₁) (h4 : X₁ ≤ 4*u-1) (hd : d ≤ 16*(u*b)) : itp b (uwE (20*u) X₀ X₁) d = 0 := by
  have dD : d/b ≤ 16*u := by
    have := Nat.div_le_div_right (c := b) hd
    rwa [← mul_assoc, Nat.mul_div_cancel _ hb] at this
  have z (D : ℕ) (hD : D ≤ 16*u+1) : uwE (20*u) X₀ X₁ D = 0 := by
    unfold uwE
    rw [if_pos (by omega)]
    refine uw_zero h0 h1 (by omega) (h4.trans ?_)
    have h3 : 4*u ≤ dep (20*u) (20*u-1-D) + 1 + 1 := by unfold dep; omega
    have h4 : ((4*u : ℕ):ℝ) ≤ ((dep (20*u) (20*u-1-D) + 1 + 1 : ℕ):ℝ) := by exact_mod_cast h3
    push_cast at h4; linarith
  unfold itp; rw [z _ (by omega), z _ (by omega)]; simp
end prof
end LargeTrees.LongChains

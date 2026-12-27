import LargeTrees.LongChains.Boundary.BundleCount

/-!
# Class 4: hub links as extra main edges

`Bulk.ph Z Hd`: the main rows `Z` with one more edge of kind `0` for every hub link `Hd`, without labels and strings. The balance (`bulk_fit`) for `Z.ph` leaves room for the hub links.
`den_hub`, `den_hub_ge`: a link to a label above the window loads every length like such an edge, up to `la`; `ph_lbal`: same balance of the labels.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {R J₀ E₀ St : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype St] [DecidableEq St]

/-- Main rows with one more edge for every `Hd`. -/
def Bulk.ph (Z : Bulk R J₀ E₀ St) (Hd : Type) (i₀ i₁ : J₀) (e₀ : E₀) : Bulk (R ⊕ Hd) J₀ E₀ St where
  D := Sum.elim Z.D fun _ => ⟨fun _ => none, fun e => if e = e₀ then some ((i₀, none), (i₁, none)) else none, fun _ => none⟩
  β := Sum.elim Z.β fun _ _ => false
  h := Sum.elim Z.h fun _ i => if i = i₁ then 1 else 0
  κ := Sum.elim Z.κ fun _ _ => 0

section
variable {Z : Bulk R J₀ E₀ St} {Hd : Type} [Fintype Hd] {i₀ i₁ : J₀} {e₀ : E₀}

omit [Fintype R] [Fintype J₀] [Fintype E₀] [Fintype St] [DecidableEq St] [Fintype Hd] in
theorem ph_ok (ok : Z.Ok) (h01 : i₀ ≠ i₁) : (Z.ph Hd i₀ i₁ e₀).Ok where
  c2 ρ i := by
    rcases ρ with ρ | h
    · exact ok.c2 ρ i
    · exact fun h => by cases h
  h1 ρ i := by
    rcases ρ with ρ | h
    · exact ok.h1 ρ i
    · show (if i = i₁ then 1 else 0) ≤ 1; split_ifs <;> omega
  k2 ρ i := by
    rcases ρ with ρ | h
    · exact ok.k2 ρ i
    · exact ⟨show (0:ℕ) ≠ 3 by decide, Nat.zero_le _⟩
  ed ρ e i j σ τ he := by
    rcases ρ with ρ | h
    · exact ok.ed ρ e i j σ τ he
    · change (if e = e₀ then some ((i₀, none), (i₁, none)) else none) = some ((i, σ), (j, τ)) at he
      split_ifs at he with h1
      cases he
      exact ⟨h01, rfl, by show (if i₀ = i₁ then 1 else 0) + (if i₁ = i₁ then 1 else 0) = 1; rw [if_neg h01, if_pos rfl], rfl⟩
  an ρ s v he := by
    rcases ρ with ρ | h
    · exact ok.an ρ s v he
    · cases he

/-- Same labels. -/
def phV (Z : Bulk R J₀ E₀ St) (Hd : Type) (i₀ i₁ : J₀) (e₀ : E₀) (c : Fin 3) : Z.V c ≃ (Z.ph Hd i₀ i₁ e₀).V c where
  toFun p := ⟨(.inl p.1.1, p.1.2), p.2⟩
  invFun p := match p with
    | ⟨(.inl ρ, i), h⟩ => ⟨(ρ, i), h⟩
    | ⟨(.inr _, _), h⟩ => absurd (show (none : Option (Fin 3)) = some c from h) (by simp)
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨ρ | x, i⟩, h⟩
    · rfl
    · exact absurd (show (none : Option (Fin 3)) = some c from h) (by simp)

/-- Same strings. -/
def phA (Z : Bulk R J₀ E₀ St) (Hd : Type) (i₀ i₁ : J₀) (e₀ : E₀) : Z.An ≃ (Z.ph Hd i₀ i₁ e₀).An where
  toFun p := ⟨((.inl p.1.1.1, p.1.1.2), p.1.2), p.2⟩
  invFun p := match p with
    | ⟨((.inl ρ, s), i), h⟩ => ⟨((ρ, s), i), h⟩
    | ⟨((.inr _, _), i), h⟩ => absurd (show (none : Option J₀) = some i from h) (by simp)
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨⟨ρ | x, s⟩, i⟩, h⟩
    · rfl
    · exact absurd (show (none : Option J₀) = some i from h) (by simp)

/-- The edges and the hub links. -/
def phE (Z : Bulk R J₀ E₀ St) (Hd : Type) (i₀ i₁ : J₀) (e₀ : E₀) : Z.Ed ⊕ Hd ≃ (Z.ph Hd i₀ i₁ e₀).Ed where
  toFun p := match p with
    | .inl p => ⟨((.inl p.1.1.1, p.1.1.2), p.1.2), p.2⟩
    | .inr x => ⟨((.inr x, e₀), ((i₀, none), (i₁, none))), if_pos rfl⟩
  invFun p := match p with
    | ⟨((.inl ρ, e), q), h⟩ => .inl ⟨((ρ, e), q), h⟩
    | ⟨((.inr x, _), _), _⟩ => .inr x
  left_inv p := by rcases p with p | x <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨ρ | x, e⟩, q⟩, h⟩
    · rfl
    · have h' : (if e = e₀ then some ((i₀, (none : Option Bool)), (i₁, (none : Option Bool))) else none) = some q := h
      split_ifs at h' with h1
      cases h'; subst h1; rfl

omit [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem ph_nl : (Z.ph Hd i₀ i₁ e₀).nl = Z.nl := by
  unfold Bulk.nl; rw [← Fintype.card_congr (phV Z Hd i₀ i₁ e₀ 0), ← Fintype.card_congr (phV Z Hd i₀ i₁ e₀ 1)]
omit [Fintype E₀] [DecidableEq St] in
theorem ph_An : Fintype.card (Z.ph Hd i₀ i₁ e₀).An = Fintype.card Z.An := (Fintype.card_congr (phA Z Hd i₀ i₁ e₀)).symm
omit [Fintype E₀] [Fintype St] [DecidableEq St] in
theorem ph_V (c : Fin 3) : Fintype.card ((Z.ph Hd i₀ i₁ e₀).V c) = Fintype.card (Z.V c) := (Fintype.card_congr (phV Z Hd i₀ i₁ e₀ c)).symm
omit [Fintype St] [DecidableEq St] in
theorem ph_Ed : Fintype.card (Z.ph Hd i₀ i₁ e₀).Ed = Fintype.card Z.Ed + Fintype.card Hd := by
  rw [← Fintype.card_congr (phE Z Hd i₀ i₁ e₀), Fintype.card_sum]

omit [Fintype E₀] [Fintype St] [DecidableEq St] in
/-- Same labels, same balance. -/
theorem ph_lbal {g : ℕ} (bal : Z.LBal g) : (Z.ph Hd i₀ i₁ e₀).LBal g := by
  have cV (c : Fin 3) (Q : (Z.ph Hd i₀ i₁ e₀).V c → Prop) [DecidablePred Q] : (univ.filter Q).card = (univ.filter fun o => Q (phV Z Hd i₀ i₁ e₀ c o)).card :=
    (card_equiv (phV Z Hd i₀ i₁ e₀ c) fun o => by simp only [mem_filter, mem_univ, true_and]).symm
  have h (κ : ℕ) (β : Bool) : (Z.ph Hd i₀ i₁ e₀).lc κ β = Z.lc κ β := congrArg₂ (· + ·) (cV 0 _) (congrArg₂ (fun x y => x + 2*y) (cV 1 _) (cV 1 _))
  exact ⟨fun β => by rw [h, h, bal.b1], fun β => by rw [h, h, bal.b4], by simpa only [h] using bal.le⟩

variable {N m u b : ℕ} {θ : ℝ} {w : ℕ → ℝ} {T H : ℕ} {X₀ X₁ : ℝ}

omit [Fintype E₀] [DecidableEq St] in
theorem ph_anod (D : ℕ) : (Z.ph Hd i₀ i₁ e₀).anod m θ w u b D = Z.anod m θ w u b D := by
  have h : (Z.ph Hd i₀ i₁ e₀).adn m θ w u b = Z.adn m θ w u b := funext fun j => by
    unfold Bulk.adn; rw [← (phA Z Hd i₀ i₁ e₀).sum_comp]; rfl
  unfold Bulk.anod; rw [h]

end

/-! ### Comparison of the profiles -/

section
variable {N : ℕ} {X₀ X₁ : ℝ}

theorem uwE_near (h0 : 12 ≤ X₀) (h1 : X₀ < X₁) {k i D : ℕ} (hk : k < N) (hi : i ≤ 1) (hD : k + 1 ≤ N - D + 5 ∨ N - k ≤ N - D + 5) :
    uwE N X₀ X₁ D ≤ uw N X₀ X₁ (2*k+i) + Real.log 12 / Real.log (X₁/X₀) := by
  have X0 : 0 < X₀ := by linarith
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X0).2 h1)).le
  have uE : uwE N X₀ X₁ D ≤ 1 := by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
  by_cases ht : 2*k+i = 2*N-1
  · rw [ht, uw_top (by omega)]; linarith
  have hy : dep N (2*k+i) + 1 ≤ 2*(N-D) + 10 := by unfold dep; omega
  rw [uw_eq (by omega)]
  by_cases hN : D < N
  · unfold uwE; rw [if_pos hN, uw_eq (by omega)]
    have e1 : dep N (N-1-D) + 1 = N - D := by unfold dep; omega
    have e2 : ((dep N (N-1-D) : ℝ)+1) = ((N-D : ℕ) : ℝ) := by rw [← e1]; push_cast; ring
    rw [e2]
    have h2 : (1:ℝ) ≤ ((N-D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N-D)
    have h3 : (dep N (2*k+i) : ℝ) + 1 ≤ 2*((N-D : ℕ) : ℝ) + 10 := by exact_mod_cast hy
    exact prof_cmp X0 h1 (by norm_num) (by linarith) (by positivity) (by linarith)
  · have h3 : (dep N (2*k+i) : ℝ) + 1 ≤ 10 := by
      have : dep N (2*k+i) + 1 ≤ 10 := by omega
      exact_mod_cast this
    rw [prof_one X0 h1 (by positivity) (by linarith)]; linarith

/-- Load of a length by one link to a label above the window. -/
theorem den_hub {m b T : ℕ} {θ : ℝ} (h0 : 12 ≤ X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hW : 0 < tw N X₀ X₁) (β : Bool) {e x d : ℕ} (he : T + N*b ≤ e ∧ e ≤ T + N*b + 3*b) (hx : x + d = e) (hxe : x < T + N*b) :
    den N m θ (baseW N X₀ X₁) b T 0 β x ≤ 2*(1 - itp b (uwE N X₀ X₁) d + Real.log 12 / Real.log (X₁/X₀)) / (tw N X₀ X₁ * b) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X0 : 0 < X₀ := by linarith
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X0).2 h1)).le
  have uE : ∀ D, uwE N X₀ X₁ D ≤ 1 := fun D => by unfold uwE; split_ifs; exacts [uw_le _, le_rfl]
  unfold den
  split_ifs with h
  swap
  · have := itp_leC (d := d) hb (uE _) (uE _)
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨j, hj⟩ : ∃ j, j = (x-T)/b := ⟨_, rfl⟩
  have j1 : j*b ≤ x - T := by rw [hj]; exact Nat.div_mul_le_self _ _
  have jN : j < N := by rw [hj]; exact (Nat.div_lt_iff_lt_mul hb).2 (by omega)
  rw [← hj, lb_ul, div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hk := tb_lt β jN
  -- the block of `d`
  have dD : d/b + j ≤ N + 3 := by
    have e1 : (d/b)*b ≤ d := Nat.div_mul_le_self _ _
    have e2 : (d/b + j)*b ≤ (N+3)*b := by rw [add_mul, add_mul]; omega
    exact Nat.le_of_mul_le_mul_right e2 hb
  have near : ∀ D, D + j ≤ N + 4 → uwE N X₀ X₁ D ≤ ul N X₀ X₁ (tb N β j) + Real.log 12 / Real.log (X₁/X₀) := fun D hD => by
    have hs : tb N β j + 1 ≤ N - D + 5 ∨ N - tb N β j ≤ N - D + 5 := by unfold tb; split_ifs <;> omega
    have a0 := uwE_near h0 h1 hk (Nat.zero_le 1) hs
    have a1 := uwE_near h0 h1 hk le_rfl hs
    unfold ul; rw [add_zero] at a0; linarith
  have := itp_leC (d := d) hb (near (d/b) (by omega)) (near (d/b+1) (by omega))
  linarith

/-- Load of a length by one link to a label above the window, from below. -/
theorem den_hub_ge {N m b T : ℕ} {X₀ X₁ θ : ℝ} (h0 : 12 ≤ X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hN : 20 ≤ N) (hW : 0 < tw N X₀ X₁) (β : Bool) {e x d : ℕ} (he : T + N*b ≤ e) (hx : x + d = e) (hT : T ≤ x) (hj2 : 2*((x-T)/b) ≤ N) :
    2*(1 - itp b (uwE N X₀ X₁) d - Real.log 12 / Real.log (X₁/X₀)) / (tw N X₀ X₁ * b) ≤ den N m θ (baseW N X₀ X₁) b T 0 β x := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X0 : 0 < X₀ := by linarith
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X0).2 h1)).le
  obtain ⟨j, hj⟩ : ∃ j, j = (x-T)/b := ⟨_, rfl⟩
  rw [← hj] at hj2
  have j1 : x - T < (j+1)*b := by rw [hj]; exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
  have jN : j < N := by omega
  have x1 : x < T + N*b := by have := Nat.mul_le_mul_right b (show j+1 ≤ N by omega); omega
  have hk := tb_lt β jN
  unfold den; rw [if_pos ⟨hT, x1⟩, ← hj, lb_ul, div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have dD : N ≤ d/b + j + 1 := by
    have e1 : d < (d/b+1)*b := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
    have e2 : N*b < (d/b + 1 + (j+1))*b := by rw [add_mul (d/b+1)]; omega
    have := Nat.lt_of_mul_lt_mul_right e2; omega
  have near : ∀ D, N ≤ D + j + 1 → ∀ i ≤ 1, uw N X₀ X₁ (2*tb N β j + i) ≤ uwE N X₀ X₁ D + Real.log 12 / Real.log (X₁/X₀) := fun D hD i hi => by
    have g0 := uw_le (N := N) (X₀ := X₀) (X₁ := X₁) (2*tb N β j + i)
    by_cases hN' : D < N
    · unfold uwE; rw [if_pos hN', uw_eq (k := N-1-D) (by omega)]
      have e1 : dep N (N-1-D) + 1 = N - D := by unfold dep; omega
      have e2 : ((dep N (N-1-D) : ℝ)+1) = ((N-D : ℕ) : ℝ) := by rw [← e1]; push_cast; ring
      rw [e2]
      have h2 : (0:ℝ) < ((N-D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N-D)
      by_cases ht : 2*tb N β j + i = 2*N-1
      · have h3 : N - D ≤ 1 := by unfold tb at ht; split_ifs at ht <;> omega
        have h4 : ((N-D : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h3
        rw [prof_one X0 h1 h2 (by linarith)]; linarith
      · rw [uw_eq (k := 2*tb N β j + i) (by omega)]
        refine prof_cmp X0 h1 (by norm_num) (by positivity) h2 ?_
        have h3 : N - D ≤ 12*(dep N (2*tb N β j + i) + 1) := by unfold dep tb; split_ifs <;> omega
        exact_mod_cast h3
    · unfold uwE; rw [if_neg hN']; linarith
  have key : ∀ D, N ≤ D + j + 1 → ul N X₀ X₁ (tb N β j) - Real.log 12 / Real.log (X₁/X₀) ≤ uwE N X₀ X₁ D := fun D hD => by
    have a0 := near D hD 0 (Nat.zero_le 1); have a1 := near D hD 1 le_rfl
    unfold ul; rw [add_zero] at a0; linarith
  have := itp_ge hb (d := d) (key (d/b) dD) (key (d/b+1) (by omega))
  linarith

end
end LargeTrees.LongChains

import LargeTrees.LongChains.Boundary.Families
import LargeTrees.LongChains.Lengths.Sums

/-!
# Classes 3/4: number of the boundary bundles

`bn`: number of bundles at the scale `2^j U`, following the profile `prof X₀ X₁`, with density `κ j`. **`bn_lab`**: they cover a label with weight at most `y (ulE + λ) Λ/2`; **`bn_len`**, **`bn_len_ge`**: they supply the long
lengths with weight `y uwE Λ'` up to small errors; `y`, `ϑ`, `ι`, `ε` bound `κ j`, the relative block size, `1/Q j` and the rounding on the scales that reach the slot. `ulE`, `uwE`: the profile in the units of the main rows, `1` outside the window.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

def ulE (N : ℕ) (X₀ X₁ : ℝ) (b T x : ℕ) : ℝ := if T ≤ x ∧ x < T + N*b then ul N X₀ X₁ ((x-T)/b) else 1
def uwE (N : ℕ) (X₀ X₁ : ℝ) (D : ℕ) : ℝ := if D < N then uw N X₀ X₁ (N-1-D) else 1

/-- Number of bundles at the scale `2^j U`. -/
def bn (κ : ℕ → ℝ) (X₀ X₁ : ℝ) (U b j : ℕ) : ℕ := ⌊κ j * prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) * tot U j⌋₊

variable {κ : ℕ → ℝ} {X₀ X₁ : ℝ} {U b : ℕ}

theorem bn_eta (hU : 0 < U) (k0 : ∀ j, 0 ≤ κ j) (j : ℕ) : eta U (bn κ X₀ X₁ U b) j ≤ κ j * prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) ∧ κ j * prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) - 4/((2^j*U : ℕ) : ℝ) ≤ eta U (bn κ X₀ X₁ U b) j := by
  have t0 := tot_pos hU j
  have p0 : 0 ≤ κ j * prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) := mul_nonneg (k0 j) prof_nn
  have b0 := pow_pos' hU j
  unfold eta bn
  constructor
  · rw [div_le_iff₀ t0]; exact Nat.floor_le (mul_nonneg p0 t0.le)
  · have h1 := (Nat.lt_floor_add_one (κ j * prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) * tot U j)).le
    have h3 := tot_ge hU j
    have h5 : 1 ≤ 4/((2^j*U : ℕ) : ℝ) * tot U j := by rw [div_mul_eq_mul_div, le_div_iff₀ b0]; linarith
    rw [le_div_iff₀ t0, sub_mul]; linarith

theorem bn_eta1 (hU : 0 < U) (k0 : ∀ j, 0 ≤ κ j) (j : ℕ) : eta U (bn κ X₀ X₁ U b) j ≤ κ j := (bn_eta hU k0 j).1.trans (mul_le_of_le_one_right (k0 j) prof_le)

theorem bn_zero (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) {j : ℕ} (h : X₁*b ≤ ((2^j*U : ℕ) : ℝ)) : bn κ X₀ X₁ U b j = 0 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  unfold bn
  rw [prof_zero h0 h1 ((le_div_iff₀ b0).2 h), mul_zero, zero_mul, Nat.floor_zero]

theorem bn_le (hU : 0 < U) (k0 : ∀ j, 0 ≤ κ j) {r : ℕ} (hr : ∀ j, 2*κ j ≤ r) (j : ℕ) : bn κ X₀ X₁ U b j ≤ r*(2^j*U) := by
  have h1 : (bn κ X₀ X₁ U b j : ℝ) ≤ κ j * tot U j := (div_le_iff₀ (tot_pos hU j)).1 (bn_eta1 hU k0 j)
  have h2 := mul_le_mul_of_nonneg_left (tot_le hU j) (k0 j)
  have h3 : κ j * (2*((2^j*U : ℕ) : ℝ)) ≤ r * ((2^j*U : ℕ) : ℝ) := by rw [← mul_assoc, mul_comm (κ j) 2]; exact mul_le_mul_of_nonneg_right (hr j) (Nat.cast_nonneg _)
  exact_mod_cast (h1.trans h2).trans h3

/-- Bundles only on scales that fit into the interval. -/
theorem bn_far (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) {H A : ℕ} (hA : 1 ≤ A) (hX : 6*A*X₁*b + 1 ≤ H) {j : ℕ} (hj : H ≤ 6*(A*(2^j*U)) + 1) : bn κ X₀ X₁ U b j = 0 := by
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  refine bn_zero h0 h1 hb ?_
  have h3 : (H:ℝ) ≤ 6*(A*((2^j*U : ℕ):ℝ)) + 1 := by exact_mod_cast hj
  have h4 : 6*(A:ℝ)*(X₁*b) ≤ 6*A*((2^j*U : ℕ):ℝ) := by linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem itp_ge {b : ℕ} (hb : 0 < b) {g : ℕ → ℝ} {y : ℝ} {d : ℕ} (h1 : y ≤ g (d/b)) (h2 : y ≤ g (d/b+1)) : y ≤ itp b g d :=
  (itp_const hb y d).symm.le.trans (itp_le_at hb h1 h2)
theorem itp_leC {b : ℕ} (hb : 0 < b) {g : ℕ → ℝ} {y : ℝ} {d : ℕ} (h1 : g (d/b) ≤ y) (h2 : g (d/b+1) ≤ y) : itp b g d ≤ y :=
  (itp_le_at hb h1 h2).trans_eq (itp_const hb y d)

variable {J E : Type} [Fintype J] [Fintype E] {H m A N T : ℕ} {Q : ℕ → ℕ}

/-- **Labels of the bundles.** -/
theorem bn_lab (a : J → ℕ) (ce : J → Prop) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ A) (hA : 1 ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (k0 : ∀ j, 0 ≤ κ j) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : b ≤ T) (hH : N*b + 2*T = H)
    (hX : 6*A*X₁*b + 1 ≤ H) {x : ℕ} (hx : x < H) {y ϑ : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (h : ∀ j < m, min x (H-1-x) ≤ 3*(A*(2^j*U)) → κ j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
    ∑ j ∈ range m, ∑ i, (bl1 U Q (eta U (bn κ X₀ X₁ U b)) H (a i) j x + if ce i then bl1 U Q (eta U (bn κ X₀ X₁ U b)) H (a i) j (H-x) + bl1 U Q (eta U (bn κ X₀ X₁ U b)) H (a i) j (H-1-x) else 0) ≤
      y * (ulE N X₀ X₁ b T x + Real.log (6*A) / Real.log (X₁/X₀)) * (1 + 6*ϑ) / 2 * ∑ i, (if ce i then 3 else 1) / (a i : ℝ) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have l0 : 0 ≤ Real.log (6*A) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div h0).2 h1)).le
  have u0 : 0 ≤ ulE N X₀ X₁ b T x := by unfold ulE; split_ifs; exacts [(ul_mem _ _).1, zero_le_one]
  refine bdry_cover a ce ha hU hQ0 hQ (fun j => eta_nn hU _ j) (fun j _ hj => ?_) hx (mul_nonneg hy (add_nonneg u0 l0)) hϑ fun j hjm hj => ⟨?_, (h j hjm hj).2⟩
  · unfold eta
    rw [bn_far h0 h1 hb hA hX hj, Nat.cast_zero, zero_div]
  · refine (bn_eta hU k0 j).1.trans (mul_le_mul (h j hjm hj).1 ?_ prof_nn hy)
    unfold ulE
    split_ifs with hw
    swap
    · exact prof_le.trans (by linarith)
    set i := (x-T)/b with hi
    have e : x = T + (i*b + (x-T)%b) := by rw [hi, Nat.div_add_mod']; omega
    have hiN : i < N := by rw [hi, Nat.div_lt_iff_lt_mul hb]; omega
    have hr := Nat.mod_lt (x-T) hb
    have hmin : b ≤ min x (H-1-x) := by
      have : i*b + (x-T)%b + 1 ≤ N*b := by
        have h3 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hiN); rw [Nat.succ_mul] at h3; omega
      omega
    have c3 : prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) ≤ prof X₀ X₁ ((min x (H-1-x) : ℕ) / (3*A*b)) := by
      have h3 : ((min x (H-1-x) : ℕ) : ℝ) ≤ 3*(A*((2^j*U : ℕ):ℝ)) := by exact_mod_cast hj
      have h4 : (0:ℝ) < (min x (H-1-x) : ℕ) := by exact_mod_cast hb.trans_le hmin
      refine prof_anti h0 h1 (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) b0]
      have := mul_le_mul_of_nonneg_right h3 b0.le
      linarith
    have p (i' : ℕ) (hi' : i' ≤ 1) := prof_label (T := T) (H := H) h0 h1 hb hA hT hH hiN hr hi'
    rw [← e] at p
    have p1 := p 0 (by omega)
    have p2 := p 1 le_rfl
    rw [add_zero] at p1
    unfold ul
    linarith

theorem shR_le (σ : Option Bool) : shR σ ≤ 1 := by rcases σ with _ | _ | _ <;> simp [shR]

theorem dfc_mem {d : ℕ} (hd : d < H) (σ τ : Option Bool) (β : Bool) : H - 2 - d ≤ dfc H σ τ β d ∧ dfc H σ τ β d ≤ H - d := by
  have h1 := shR_le σ
  have h2 := shR_le τ
  unfold dfc; split_ifs <;> omega

/-- **Long lengths of the bundles, upper bound.** -/
theorem bn_len (p p' : E → ℕ) (hp : ∀ e, 1 ≤ p e ∧ p e ≤ A) (hp' : ∀ e, 1 ≤ p' e ∧ p' e ≤ A) (σ τ : E → Option Bool) (hA : 1 ≤ A) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (k0 : ∀ j, 0 ≤ κ j) (h0 : 0 < X₀) (h1 : X₀ < X₁) (hb : 0 < b) (hT : b ≤ T)
    (hH : N*b + 2*T = H) {d : ℕ} (hd : d < H) {y ϑ ι : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hι : 0 ≤ ι) (h : ∀ j < m, Rch U A j (H-2-d) (H-d) → (κ j ≤ y ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) ∧ 1/(Q j : ℝ) ≤ ι) :
    ∑ j ∈ range m, ∑ e, be1 U Q (eta U (bn κ X₀ X₁ U b)) (p e) (p' e) j (dfc H (σ e) (τ e) false d) (dfc H (σ e) (τ e) true d) ≤
      y * (itp b (uwE N X₀ X₁) d + Real.log (6*A) / Real.log (X₁/X₀)) * (1 + 6*ϑ) * ∑ e, (1/((p e : ℝ) + p' e) + ι) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have A1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have l0 : 0 ≤ Real.log (6*A) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos ((one_lt_div h0).2 h1)).le
  have u0 : ∀ D, 0 ≤ uwE N X₀ X₁ D := fun D => by unfold uwE; split_ifs; exacts [uw_nn _, zero_le_one]
  refine bdry_len p p' hp hp' hU hQ0 hQ (fun j => eta_nn hU _ j) (fun e => dfc H (σ e) (τ e) false d) (fun e => dfc H (σ e) (τ e) true d) (fun e => ⟨dfc_mem hd _ _ _, dfc_mem hd _ _ _⟩)
    (mul_nonneg hy (add_nonneg (itp_ge hb (u0 _) (u0 _)) l0)) hϑ hι fun j hjm hr => ⟨⟨?_, (h j hjm hr).1.2⟩, (h j hjm hr).2⟩
  have hj := hr.1
  refine (bn_eta hU k0 j).1.trans (mul_le_mul (h j hjm hr).1.1 ?_ prof_nn hy)
  rw [← sub_le_iff_le_add]
  have key : ∀ D, d/b ≤ D → prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) - Real.log (6*A) / Real.log (X₁/X₀) ≤ uwE N X₀ X₁ D := fun D hD => by
    unfold uwE
    split_ifs with hDN
    swap
    · linarith [prof_le (X₀ := X₀) (X₁ := X₁) (x := ((2^j*U : ℕ) : ℝ)/b)]
    have h3 : d < (D+1)*b := by
      have h4 := Nat.div_add_mod' d b; have h5 := Nat.mod_lt d hb; have h6 := Nat.mul_le_mul_right b hD
      rw [Nat.succ_mul]; omega
    have h4 : (N-D)*b ≤ H-2-d := by
      have h5 : (N-D)*b + D*b = N*b := by rw [← add_mul, Nat.sub_add_cancel hDN.le]
      rw [Nat.succ_mul] at h3; omega
    have h5 : 0 < (N-D)*b := Nat.mul_pos (by omega) hb
    have h6 := prof_length h0 h1 hb hA hDN h4
    have h7 : prof X₀ X₁ (((2^j*U : ℕ) : ℝ)/b) ≤ prof X₀ X₁ (((H-2-d : ℕ) : ℝ)/(6*A*b)) := by
      have h8 : ((H-2-d : ℕ) : ℝ) ≤ 6*(A*((2^j*U : ℕ):ℝ)) := by exact_mod_cast hj
      have h9 : (0:ℝ) < (H-2-d : ℕ) := by exact_mod_cast h5.trans_le h4
      refine prof_anti h0 h1 (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) b0]
      have := mul_le_mul_of_nonneg_right h8 b0.le
      linarith
    linarith
  exact itp_ge hb (key _ le_rfl) (key _ (Nat.le_succ _))

/-- **Long lengths of the bundles, lower bound.** -/
theorem bn_len_ge (p p' : E → ℕ) (hp : ∀ e, 1 ≤ p e ∧ p e ≤ A) (hp' : ∀ e, 1 ≤ p' e ∧ p' e ≤ A) (σ τ : E → Option Bool) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) (hm : 1 ≤ m) (k0 : ∀ j, 0 ≤ κ j) (h0 : 1 ≤ X₀) (h1 : X₀ < X₁) (hb : 0 < b)
    (hT : 2*T + b ≤ X₀*b) (hUb : (U:ℝ) ≤ X₀*b) (hH : N*b + 2*T = H) {d : ℕ} (hd : d < H) (hm' : H ≤ d + 2^m*U) {y ϑ ι ε : ℝ} (hy : 0 ≤ y) (hϑ : 0 ≤ ϑ) (hϑ1 : 6*ϑ ≤ 1) (hι : 2*A*ι ≤ 1)
    (h : ∀ j < m, Rch U A j (H-2-d) (H-d) → (y ≤ κ j ∧ (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ) ∧ 4/((2^j*U : ℕ) : ℝ) ≤ ε) ∧ 1/(Q j : ℝ) ≤ ι ∧ 2*A ≤ Q j ∧ 2*(A*(Q j + 1)) ≤ H-2-d) :
    (y * (itp b (uwE N X₀ X₁) d - Real.log (X₀+1) / Real.log (X₁/X₀)) - ε) * (1 - 6*ϑ) * ∑ e, (1/((p e : ℝ) + p' e) - ι) ≤
      ∑ j ∈ range m, ∑ e, be1 U Q (eta U (bn κ X₀ X₁ U b)) (p e) (p' e) j (dfc H (σ e) (τ e) false d) (dfc H (σ e) (τ e) true d) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have X00 : 0 < X₀ := by linarith
  have ll := Real.log_pos ((one_lt_div X00).2 h1)
  have s0 : 0 ≤ (1 - 6*ϑ) * ∑ e, (1/((p e : ℝ) + p' e) - ι) := by
    refine mul_nonneg (by linarith) (sum_nonneg fun e _ => ?_)
    have h2 : (0:ℝ) < p e + p' e := by exact_mod_cast (by have := (hp e).1; omega : 0 < p e + p' e)
    have h3 : ((p e:ℝ) + p' e) ≤ 2*A := by exact_mod_cast (by have := (hp e).2; have := (hp' e).2; omega : p e + p' e ≤ 2*A)
    rw [sub_nonneg, le_div_iff₀ h2]
    rcases le_total ι 0 with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg h4 h2.le).trans zero_le_one
    · linarith [mul_le_mul_of_nonneg_left h3 h4]
  have mn := bdry_len_ge (m := m) (η := eta U (bn κ X₀ X₁ U b)) p p' hp hp' hU hQ hm (fun j => eta_nn hU _ j) (fun e => dfc H (σ e) (τ e) false d) (fun e => dfc H (σ e) (τ e) true d) (h₀ := H-2-d) (h₁ := H-d)
    (fun e => ⟨dfc_mem hd _ _ _, dfc_mem hd _ _ _⟩) (by omega) (le_max_left 0 (y * prof X₀ X₁ (((H-d : ℕ) : ℝ)/b) - ε)) hϑ hι fun j hjm hr => ⟨⟨?_, (h j hjm hr).1.2.1⟩, (h j hjm hr).2⟩
  · refine le_trans ?_ mn
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) s0
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hy) _
    rw [sub_le_iff_le_add]
    have hh : (0:ℝ) < (H-d : ℕ) := by exact_mod_cast (by omega : 0 < H-d)
    have X0b : 0 ≤ Real.log (X₀+1) / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by linarith)) ll.le
    have key : ∀ D, d/b ≤ D → D ≤ d/b+1 → uwE N X₀ X₁ D ≤ prof X₀ X₁ (((H-d : ℕ) : ℝ)/b) + Real.log (X₀+1) / Real.log (X₁/X₀) := fun D hD hD' => by
      have h4 := Nat.div_add_mod' d b
      have h5 := Nat.mul_le_mul_right b hD'
      rw [Nat.succ_mul] at h5
      have h6 : D*b ≤ d + b := by omega
      unfold uwE
      split_ifs with hDN
      · have hd2 : dep N (N-1-D) + 1 = N - D := by unfold dep; omega
        rw [uw_eq (by omega), show ((dep N (N-1-D) : ℝ) + 1) = ((N-D : ℕ) : ℝ) by rw [← hd2]; push_cast; rfl]
        have n1 : (1:ℝ) ≤ (N-D : ℕ) := by exact_mod_cast (by omega : 1 ≤ N-D)
        refine prof_cmp X00 h1 (by linarith) (by linarith) (by positivity) ?_
        rw [div_le_iff₀ b0]
        have h7 : H - d ≤ (N-D)*b + (2*T + b) := by
          have h8 : (N-D)*b + D*b = N*b := by rw [← add_mul, Nat.sub_add_cancel hDN.le]
          omega
        have h9 : ((H-d : ℕ):ℝ) ≤ (N-D : ℕ)*b + (2*T + b) := by exact_mod_cast h7
        have h10 : X₀*b ≤ X₀*(N-D : ℕ)*b := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b0.le n1) X00.le
        linarith
      · rw [prof_one X00 h1 (by positivity)]
        · linarith
        · rw [div_le_iff₀ b0]
          have h8 := Nat.mul_le_mul_right b (not_lt.1 hDN)
          have h9 : H - d ≤ 2*T + b := by omega
          have h10 : ((H-d : ℕ):ℝ) ≤ 2*T + b := by exact_mod_cast h9
          linarith
    exact itp_leC hb (key _ le_rfl (Nat.le_succ _)) (key _ (Nat.le_succ _) le_rfl)
  · obtain ⟨⟨k1, k2, k3⟩, -⟩ := h j hjm hr
    refine max_le (eta_nn hU _ j) (le_trans ?_ (bn_eta hU k0 j).2)
    refine sub_le_sub ?_ k3
    rcases hr.2 with rfl | hj
    · -- the profile is 1 on the first scale
      have e1 : prof X₀ X₁ (((2^0*U : ℕ) : ℝ)/b) = 1 := prof_one X00 h1 (by have := pow_pos' hU 0; positivity) (by rw [div_le_iff₀ b0, pow_zero, one_mul]; exact hUb)
      exact mul_le_mul k1 (prof_le.trans e1.ge) prof_nn (k0 _)
    · refine mul_le_mul k1 (prof_anti X00 h1 ?_ ?_) prof_nn (k0 _)
      · have := pow_pos' hU j
        positivity
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hj) b0.le
end LargeTrees.LongChains

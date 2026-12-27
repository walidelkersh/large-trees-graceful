import LargeTrees.Rows.Noise
import LargeTrees.Rows.Solid

/-!
# Rows: the weights and the cost of edits

`wt = un + no`: uniform part plus noise, divided by the colour probabilities. `Cfg.bad`: rows through
an object that meet an edited object have small total weight, when at most `ρ k` edits have depth at
most `k` for all `k ≥ J`. The noise at depth `h` weighs `O(1/h)` per row and only sees depths `≤ h`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m J : ℕ} {q τ Z ρ g ξ : ℝ} {pd : ℕ → ℝ}

/-- Uniform part. -/
def un (m : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) (a y : ℕ) : ℝ := τ/m/(q*pd (gap a y)*Z)

/-- Noise part. -/
def no (m J : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) (a y : ℕ) : ℝ :=
  (1-τ)*(m*pn (τ^3) m J a y)/(q*pd (gap a y)*Z)

/-- Admissible label pairs. -/
def Adm (m J a y : ℕ) : Prop := 1 ≤ a ∧ 1 ≤ y ∧ 1 ≤ gap a y ∧ gap a y + J ≤ m

/-- A function of label pairs as a function of rows. -/
def lift (J : ℕ) (f : ℕ → ℕ → ℝ) (e : Nm m × Nm m × Nm m) : ℝ :=
  if (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val then f e.1.2.val e.2.1.2.val else 0

/-- The row weights. -/
def wt (m J : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) : Nm m × Nm m × Nm m → ℝ :=
  lift J fun a y => un m q τ Z pd a y + no m J q τ Z pd a y

/-- The length is not one of the two labels. -/
def nc (e : Nm m × Nm m × Nm m) : Prop :=
  e.2.2.2.val ≠ e.1.2.val ∧ e.2.2.2.val ≠ e.2.1.2.val

/-- Depth. -/
def dp (v : Nm m) : ℕ := if v.1 = 2 then m - v.2.val else min v.2.val (m - v.2.val)

structure Cfg (m J : ℕ) (q τ Z : ℝ) (pd : ℕ → ℝ) : Prop where
  q0 : 0 < q
  q1 : q ≤ 1
  t0 : 0 < τ
  t1 : τ ≤ 1/10
  z1 : 1 ≤ Z
  z2 : Z ≤ 2
  m1 : 1 ≤ m
  Jm : J ≤ m
  law : NC (τ^3) J
  lo : ∀ d, 1 ≤ d → d + J ≤ m → q/2 ≤ pd d
  hi : ∀ d, 1 ≤ d → d + J ≤ m → pd d ≤ 2*q

theorem gap_row {e : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2) :
    gap e.1.2.val e.2.1.2.val = e.2.2.2.val := h.2.2.2

theorem row_eq {e e' : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2)
    (h' : (num m).IsRow e'.1 e'.2.1 e'.2.2) (ha : e.1.2.val = e'.1.2.val)
    (hy : e.2.1.2.val = e'.2.1.2.val) : e = e' := by
  have h1 := gap_row h
  have h2 := gap_row h'
  rw [ha, hy, h2] at h1
  exact Prod.ext (Prod.ext (h.1.trans h'.1.symm) (Fin.ext ha))
    (Prod.ext (Prod.ext (h.2.1.trans h'.2.1.symm) (Fin.ext hy))
      (Prod.ext (h.2.2.1.trans h'.2.2.1.symm) (Fin.ext h1.symm)))

theorem lift_row {f : ℕ → ℕ → ℝ} {e : Nm m × Nm m × Nm m} (h : lift J f e ≠ 0) :
    (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val :=
  Classical.byContradiction fun h1 => h (if_neg h1)

/-- Rows through `s` that meet `Z` elsewhere. -/
theorem touch {s : Nm m} {Z : Finset (Nm m)} {R : Finset (Nm m × Nm m × Nm m)}
    (h : ∀ e ∈ R, (num m).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ ∃ v ∈ Z, v ≠ s ∧ v ∈ tri e) :
    R.card ≤ 2 * Z.card := by
  have h1 : R ⊆ (Z.erase s).biUnion fun v => R.filter fun e => v ∈ tri e := fun e he => by
    obtain ⟨-, -, v, h2, h3, h4⟩ := h e he
    exact mem_biUnion.2 ⟨v, mem_erase.2 ⟨h3, h2⟩, mem_filter.2 ⟨he, h4⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun v hv =>
    two_rows (mem_erase.1 hv).1.symm fun e he => ?_).trans ?_))
  · obtain ⟨h2, h3⟩ := mem_filter.1 he
    exact ⟨(h e h2).1, (h e h2).2.1, h3⟩
  · rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))

/-- Rows through `s` with a coincidence. -/
theorem coin_rows {s : Nm m} {R : Finset (Nm m × Nm m × Nm m)}
    (h : ∀ e ∈ R, (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e ∧
      ¬ nc e) : R.card ≤ 2 := by
  refine (card_le_card_of_injOn (t:=(univ : Finset Bool))
    (fun e => decide (e.2.2.2.val = e.1.2.val)) (fun _ _ => mem_coe.2 (mem_univ _))
    fun e he e' he' hd => ?_).trans (by simp)
  obtain ⟨r, a, hs, hn⟩ := h e he
  obtain ⟨r', a', hs', hn'⟩ := h e' he'
  have g1 := gap_row r
  have g2 := gap_row r'
  rw [decide_eq_decide] at hd
  unfold nc at hn hn'
  unfold Adm at a a'
  unfold gap at g1 g2 a a'
  have key : e.1.2.val = e'.1.2.val ∧ e.2.1.2.val = e'.2.1.2.val := by
    rcases tri_part r hs with ⟨p, u⟩ | ⟨p, u⟩ | ⟨p, u⟩ <;>
    rcases tri_part r' hs' with ⟨p', u'⟩ | ⟨p', u'⟩ | ⟨p', u'⟩ <;>
    first
    | (rw [p] at p'; exact absurd p' (by decide))
    | (have h1 := congrArg (fun v : Nm m => v.2.val) (u.symm.trans u')
       dsimp only at h1
       by_cases h2 : e.2.2.2.val = e.1.2.val
       · have h3 := hd.1 h2
         omega
       · have h3 := fun h => h2 (hd.2 h)
         omega)
  exact row_eq r r' key.1 key.2

theorem pn_nat (hN : NC (τ^3) J) (hm : 0 < m) {a y : ℕ} (h : pn (τ^3) m J a y ≠ 0) :
    9*(m - gap a y) ≤ 20*min a y ∧ 20*min a y ≤ 11*(m - gap a y) ∧ J ≤ m - gap a y ∧
      1 ≤ gap a y ∧ pn (τ^3) m J a y ≤ 1/(m*(τ^3*(m - gap a y : ℕ))) := by
  obtain ⟨i, h1, -, h3, h4, h5, h6⟩ := hN.pn_le hm h
  have h7 := (mem_win.1 h1).2
  have h8 : τ^3*(m - gap a y : ℕ) ≤ 1/10*(m - gap a y : ℕ) :=
    mul_le_mul_of_nonneg_right hN.small (Nat.cast_nonneg _)
  obtain ⟨h9, h10⟩ := abs_le.1 (h7.trans h8)
  rw [← h3]
  refine ⟨?_, ?_, h4, h5, h6⟩
  · have : (9*(m - gap a y : ℕ) : ℝ) ≤ 20*i := by linarith only [h9]
    exact_mod_cast this
  · have : (20*i : ℝ) ≤ 11*(m - gap a y : ℕ) := by linarith only [h10]
    exact_mod_cast this

namespace Cfg
variable (h : Cfg m J q τ Z pd)
include h

theorem mp : (0:ℝ) < m := by exact_mod_cast h.m1

theorem den {a y : ℕ} (ha : Adm m J a y) : q^2/2 ≤ q*pd (gap a y)*Z ∧ q*pd (gap a y)*Z ≤ 4*q^2 := by
  have h0 := h.q0
  have h1 := h.lo _ ha.2.2.1 ha.2.2.2
  have h2 := h.hi _ ha.2.2.1 ha.2.2.2
  have h3 : 0 ≤ q*pd (gap a y) := by have : 0 ≤ pd (gap a y) := by linarith
                                     positivity
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1 h0.le, mul_le_mul_of_nonneg_left h.z1 h3]
  · nlinarith only [mul_le_mul_of_nonneg_left h2 h0.le, mul_le_mul_of_nonneg_left h.z2 h3]

theorem un_bd {a y : ℕ} (ha : Adm m J a y) : τ/(4*q^2)/m ≤ un m q τ Z pd a y ∧
    un m q τ Z pd a y ≤ 2/q^2/m := by
  obtain ⟨h1, h2⟩ := h.den ha
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  have h3 : 0 < q^2/2 := by positivity
  unfold un
  constructor
  · rw [show τ/(4*q^2)/m = τ/m/(4*q^2) by rw [div_div, div_div, mul_comm]]
    exact div_le_div_of_nonneg_left (by positivity) (h3.trans_le h1) h2
  · refine (div_le_div_of_nonneg_left (by positivity) h3 h1).trans ?_
    rw [show τ/m/(q^2/2) = τ*(2/q^2/m) by field_simp; ring]
    have h4 : 0 ≤ 2/q^2/m := by positivity
    nlinarith only [h4, h.t1]

theorem no_nn {a y : ℕ} (ha : Adm m J a y) : 0 ≤ no m J q τ Z pd a y := by
  have h1 := (h.den ha).1
  have h0 := h.q0
  have h2 : 0 ≤ 1 - τ := by linarith only [h.t1]
  have h3 : 0 ≤ q*pd (gap a y)*Z := le_trans (by positivity) h1
  have h4 := pn_nn (θ:=τ^3) (m:=m) (J:=J) a y
  unfold no
  positivity

theorem no_bd {a y : ℕ} (ha : Adm m J a y) (hn : no m J q τ Z pd a y ≠ 0) :
    no m J q τ Z pd a y ≤ 2/(q^2*τ^3)/(m - gap a y : ℕ) ∧ (0:ℝ) < (m - gap a y : ℕ) := by
  obtain ⟨h1, -⟩ := h.den ha
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  have h3 : 0 < q^2/2 := by positivity
  have hp : pn (τ^3) m J a y ≠ 0 := fun hp => hn (by unfold no; rw [hp]; simp)
  obtain ⟨-, -, h4, -, h5⟩ := pn_nat h.law h.m1 hp
  have hJ : (0:ℝ) < J := (by positivity : (0:ℝ) < 2/(τ^3)^2).trans_le h.law.big
  have h6 : (0:ℝ) < (m - gap a y : ℕ) := hJ.trans_le (by exact_mod_cast h4)
  have h7 := pn_nn (θ:=τ^3) (m:=m) (J:=J) a y
  refine ⟨?_, h6⟩
  have h8 : 0 ≤ 1 - τ := by linarith only [h.t1]
  unfold no
  refine (div_le_div_of_nonneg_left (by positivity) h3 h1).trans ?_
  have h9 : (1-τ)*(m*pn (τ^3) m J a y) ≤ 1*(m*(1/(m*(τ^3*(m - gap a y : ℕ))))) :=
    mul_le_mul (by linarith only [ht]) (mul_le_mul_of_nonneg_left h5 hm.le) (by positivity)
      zero_le_one
  refine (div_le_div_of_nonneg_right h9 h3.le).trans (le_of_eq ?_)
  generalize ((m - gap a y : ℕ) : ℝ) = k at h6 ⊢
  field_simp
  ring

/-- Uniform bound on row weights. -/
theorem wt_bd (hξ : 0 < ξ) (hJ : ξ*m ≤ J) (e : Nm m × Nm m × Nm m) :
    0 ≤ wt m J q τ Z pd e ∧ wt m J q τ Z pd e ≤ (2/q^2 + 2/(q^2*τ^3*ξ))/m := by
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  unfold wt lift
  split
  · next h1 =>
      obtain ⟨h2, h3⟩ := h.un_bd h1.2
      have h4 := h.no_nn h1.2
      refine ⟨add_nonneg (le_trans (by positivity) h2) h4, ?_⟩
      rw [add_div]
      refine add_le_add h3 ?_
      by_cases h5 : no m J q τ Z pd e.1.2.val e.2.1.2.val = 0
      · rw [h5]; positivity
      · obtain ⟨h6, h7⟩ := h.no_bd h1.2 h5
        refine h6.trans ?_
        have hp : pn (τ^3) m J e.1.2.val e.2.1.2.val ≠ 0 := fun hp => h5 (by unfold no; rw [hp]; simp)
        have h8 : (J:ℝ) ≤ (m - gap e.1.2.val e.2.1.2.val : ℕ) := by
          exact_mod_cast (pn_nat h.law h.m1 hp).2.2.1
        rw [show 2/(q^2*τ^3*ξ)/m = 2/(q^2*τ^3)/(ξ*m) by field_simp; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hJ.trans h8)
  · exact ⟨le_rfl, by positivity⟩

/-- One orientation class of noisy rows that meet edits. -/
theorem noise_class {s : Nm m} {Δ : Finset (Nm m)} (hρ : 0 ≤ ρ)
    (hΔ : ∀ k, J ≤ k → k ≤ m → ((Δ.filter fun v => dp v ≤ k).card : ℝ) ≤ ρ*k)
    {R : Finset (Nm m × Nm m × Nm m)}
    (hR : ∀ e ∈ R, (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e ∧
      (∃ v ∈ Δ, v ≠ s ∧ v ∈ tri e) ∧ no m J q τ Z pd e.1.2.val e.2.1.2.val ≠ 0)
    (hc : ∀ e ∈ R, ∀ e' ∈ R, m - e.2.2.2.val ≤ 2*(m - e'.2.2.2.val)) :
    ∑ e ∈ R, no m J q τ Z pd e.1.2.val e.2.1.2.val ≤ 4*ρ*(2/(q^2*τ^3)) := by
  have h0 := h.q0
  have ht := h.t0
  by_cases hne : R.Nonempty
  · obtain ⟨e₀, he₀, hmax⟩ := exists_max_image R (fun e => m - e.2.2.2.val) hne
    have hpn (e) (he : e ∈ R) : pn (τ^3) m J e.1.2.val e.2.1.2.val ≠ 0 := fun hp =>
      (hR e he).2.2.2.2 (by unfold no; rw [hp]; simp)
    set H := m - e₀.2.2.2.val with hH
    have hJH : J ≤ H := by
      have := (pn_nat h.law h.m1 (hpn _ he₀)).2.2.1
      rwa [gap_row (hR _ he₀).1] at this
    have hH0 : (0:ℝ) < H := by
      have := (h.no_bd (hR _ he₀).2.1 (hR _ he₀).2.2.2.2).2
      rwa [gap_row (hR _ he₀).1] at this
    have h1 : R.card ≤ 2*(Δ.filter fun v => dp v ≤ H).card := touch fun e he => by
      obtain ⟨r, -, hs, ⟨v, v1, v2, v3⟩, -⟩ := hR e he
      refine ⟨r, hs, v, mem_filter.2 ⟨v1, ?_⟩, v2, v3⟩
      have h2 := hmax e he
      obtain ⟨p1, p2, -, p3, -⟩ := pn_nat h.law h.m1 (hpn _ he)
      rw [gap_row r] at p1 p2 p3
      have g1 := gap_row r
      unfold gap at g1
      have l1 := e.1.2.isLt
      have l2 := e.2.1.2.isLt
      refine le_trans ?_ h2
      unfold dp
      rcases tri_part r v3 with ⟨p, u⟩ | ⟨p, u⟩ | ⟨p, u⟩
      · rw [if_neg (by rw [p]; decide), u]; omega
      · rw [if_neg (by rw [p]; decide), u]; omega
      · rw [if_pos p, u]
    have h2 : (R.card : ℝ) ≤ 2*(ρ*H) := by
      have h3 : (R.card : ℝ) ≤ 2*((Δ.filter fun v => dp v ≤ H).card : ℝ) := by exact_mod_cast h1
      have h4 := hΔ H hJH (Nat.sub_le _ _)
      linarith only [h3, h4]
    have h3 (e) (he : e ∈ R) : no m J q τ Z pd e.1.2.val e.2.1.2.val ≤ 2/(q^2*τ^3)*2/H := by
      obtain ⟨r, a, -, -, hn⟩ := hR e he
      obtain ⟨h4, h5⟩ := h.no_bd a hn
      rw [gap_row r] at h4 h5
      refine h4.trans ?_
      have h6 : (H:ℝ) ≤ 2*(m - e.2.2.2.val : ℕ) := by exact_mod_cast hc _ he₀ _ he
      rw [div_le_div_iff₀ h5 hH0, mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    refine (sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
    positivity

/-- Noisy rows through `s` that meet edits. -/
theorem noise {s : Nm m} {Δ : Finset (Nm m)} (hρ : 0 ≤ ρ)
    (hΔ : ∀ k, J ≤ k → k ≤ m → ((Δ.filter fun v => dp v ≤ k).card : ℝ) ≤ ρ*k)
    {R : Finset (Nm m × Nm m × Nm m)}
    (hR : ∀ e ∈ R, (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e ∧
      ∃ v ∈ Δ, v ≠ s ∧ v ∈ tri e) :
    ∑ e ∈ R, no m J q τ Z pd e.1.2.val e.2.1.2.val ≤ 8*ρ*(2/(q^2*τ^3)) := by
  let f : Nm m × Nm m × Nm m → ℝ := fun e => no m J q τ Z pd e.1.2.val e.2.1.2.val
  let R' := R.filter fun e => f e ≠ 0
  have h1 : ∑ e ∈ R, f e = ∑ e ∈ R', f e := (sum_filter_ne_zero R).symm
  have key (σ : Prop → Prop) (hσ : σ = id ∨ σ = Not) :
      ∑ e ∈ R'.filter (fun e => σ (e.1.2.val < e.2.1.2.val)), f e ≤ 4*ρ*(2/(q^2*τ^3)) := by
    refine h.noise_class (s:=s) hρ hΔ (fun e he => ?_) fun e he e' he' => ?_
    · obtain ⟨h2, -⟩ := mem_filter.1 he
      obtain ⟨h3, h4⟩ := mem_filter.1 h2
      obtain ⟨r1, r2, r3, r4⟩ := hR e h3
      exact ⟨r1, r2, r3, r4, h4⟩
    · obtain ⟨h2, o⟩ := mem_filter.1 he
      obtain ⟨h3, h4⟩ := mem_filter.1 h2
      obtain ⟨h2', o'⟩ := mem_filter.1 he'
      obtain ⟨h3', h4'⟩ := mem_filter.1 h2'
      obtain ⟨r, -, hs, -⟩ := hR e h3
      obtain ⟨r', -, hs', -⟩ := hR e' h3'
      have hp : pn (τ^3) m J e.1.2.val e.2.1.2.val ≠ 0 := fun hp =>
        h4 (by simp only [f]; unfold no; rw [hp]; simp)
      have hp' : pn (τ^3) m J e'.1.2.val e'.2.1.2.val ≠ 0 := fun hp =>
        h4' (by simp only [f]; unfold no; rw [hp]; simp)
      obtain ⟨p1, p2, -, p3, -⟩ := pn_nat h.law h.m1 hp
      obtain ⟨p1', p2', -, p3', -⟩ := pn_nat h.law h.m1 hp'
      rw [gap_row r] at p1 p2 p3
      rw [gap_row r'] at p1' p2' p3'
      have g1 := gap_row r
      have g2 := gap_row r'
      unfold gap at g1 g2
      have l1 := e.1.2.isLt
      have l2 := e.2.1.2.isLt
      have l1' := e'.1.2.isLt
      have l2' := e'.2.1.2.isLt
      have ho : (e.1.2.val < e.2.1.2.val ↔ e'.1.2.val < e'.2.1.2.val) := by
        rcases hσ with rfl | rfl
        · exact ⟨fun _ => o', fun _ => o⟩
        · exact ⟨fun h => absurd h o, fun h => absurd h o'⟩
      rcases tri_part r hs with ⟨p, u⟩ | ⟨p, u⟩ | ⟨p, u⟩ <;>
      rcases tri_part r' hs' with ⟨p', u'⟩ | ⟨p', u'⟩ | ⟨p', u'⟩ <;>
      first
      | (rw [p] at p'; exact absurd p' (by decide))
      | (have h1 := congrArg (fun v : Nm m => v.2.val) (u.symm.trans u')
         dsimp only at h1
         by_cases h2 : e.1.2.val < e.2.1.2.val
         · have h3 := ho.1 h2
           omega
         · have h3 := fun h => h2 (ho.2 h)
           omega)
  have h2 := key id (Or.inl rfl)
  have h3 := key Not (Or.inr rfl)
  show ∑ e ∈ R, f e ≤ _
  rw [h1, ← sum_filter_add_sum_filter_not R' fun e => e.1.2.val < e.2.1.2.val]
  have h4 : ∑ e ∈ R'.filter (fun e => e.1.2.val < e.2.1.2.val), f e ≤ 4*ρ*(2/(q^2*τ^3)) := by
    convert h2
  have h5 : ∑ e ∈ R'.filter (fun e => ¬ e.1.2.val < e.2.1.2.val), f e ≤ 4*ρ*(2/(q^2*τ^3)) := by
    convert h3
  linarith only [h4, h5]

/-- **Cost of edits**, coincidences and deletions at one object. -/
theorem bad {s : Nm m} {Δ W : Finset (Nm m)} (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hJ : ξ*m ≤ J)
    (hΔ : ∀ k, J ≤ k → k ≤ m → ((Δ.filter fun v => dp v ≤ k).card : ℝ) ≤ ρ*k) :
    ∑ e : Nm m × Nm m × Nm m, (if s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ Δ ∪ W, v ≠ s ∧ v ∈ tri e) then
      wt m J q τ Z pd e else 0) ≤
      (2 + 2*(W.card:ℝ))*((2/q^2 + 2/(q^2*τ^3*ξ))/m) + 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) := by
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  set B := (2/q^2 + 2/(q^2*τ^3*ξ))/m with hB
  have hB0 : 0 ≤ B := by positivity
  let ok : Nm m × Nm m × Nm m → Prop := fun e =>
    (num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e
  obtain ⟨R₁, m1⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔ ok e ∧ ¬ nc e :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  obtain ⟨R₂, m2⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔ ok e ∧
      ∃ v ∈ W, v ≠ s ∧ v ∈ tri e :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  obtain ⟨R₃, m3⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔ ok e ∧
      ∃ v ∈ Δ, v ≠ s ∧ v ∈ tri e :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  let f : Nm m × Nm m × Nm m → ℝ := fun e => un m q τ Z pd e.1.2.val e.2.1.2.val
  let f' : Nm m × Nm m × Nm m → ℝ := fun e => no m J q τ Z pd e.1.2.val e.2.1.2.val
  have hw (e) := h.wt_bd hξ hJ e
  have key (e : Nm m × Nm m × Nm m) : (if s ∈ tri e ∧ (¬ nc e ∨ ∃ v ∈ Δ ∪ W, v ≠ s ∧ v ∈ tri e) then
      wt m J q τ Z pd e else 0) ≤ (if e ∈ R₁ then B else 0) + (if e ∈ R₂ then B else 0) +
      if e ∈ R₃ then f e + f' e else 0 := by
    have n1 : 0 ≤ if e ∈ R₁ then B else 0 := by split; exacts [hB0, le_rfl]
    have n2 : 0 ≤ if e ∈ R₂ then B else 0 := by split; exacts [hB0, le_rfl]
    have n3 : 0 ≤ if e ∈ R₃ then f e + f' e else 0 := by
      split
      · next h1 =>
          have h2 := ((m3 e).1 h1).1
          have h3 := (hw e).1
          unfold wt lift at h3
          rwa [if_pos ⟨h2.1, h2.2.1⟩] at h3
      · exact le_rfl
    by_cases h1 : wt m J q τ Z pd e = 0
    · rw [h1, ite_self]; exact add_nonneg (add_nonneg n1 n2) n3
    · obtain ⟨r1, r2⟩ := lift_row h1
      split
      · next h2 =>
          obtain ⟨hs, h3 | ⟨v, h3, h4, h5⟩⟩ := h2
          · rw [if_pos ((m1 e).2 ⟨⟨r1, r2, hs⟩, h3⟩)]
            linarith only [(hw e).2, n2, n3]
          · rcases mem_union.1 h3 with h3 | h3
            · have : wt m J q τ Z pd e = f e + f' e := if_pos ⟨r1, r2⟩
              rw [if_pos ((m3 e).2 ⟨⟨r1, r2, hs⟩, v, h3, h4, h5⟩),
                this]
              linarith only [n1, n2]
            · rw [if_pos ((m2 e).2 ⟨⟨r1, r2, hs⟩, v, h3, h4, h5⟩)]
              linarith only [(hw e).2, n1, n3]
      · exact add_nonneg (add_nonneg n1 n2) n3
  refine (sum_le_sum fun e _ => key e).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_ite_mem, univ_inter,
    univ_inter, univ_inter, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1 : (R₁.card : ℝ) ≤ 2 := by
    exact_mod_cast coin_rows (J:=J) (s:=s) (R:=R₁) fun e he => by
      obtain ⟨⟨r1, r2, r3⟩, r4⟩ := (m1 e).1 he
      exact ⟨r1, r2, r3, r4⟩
  have c2 : (R₂.card : ℝ) ≤ 2*W.card := by
    exact_mod_cast touch (s:=s) (Z:=W) (R:=R₂) fun e he => by
      obtain ⟨⟨r1, -, r3⟩, r4⟩ := (m2 e).1 he
      exact ⟨r1, r3, r4⟩
  have c3 : (R₃.card : ℝ) ≤ 2*Δ.card := by
    exact_mod_cast touch (s:=s) (Z:=Δ) (R:=R₃) fun e he => by
      obtain ⟨⟨r1, -, r3⟩, r4⟩ := (m3 e).1 he
      exact ⟨r1, r3, r4⟩
  have c4 : (Δ.card : ℝ) ≤ ρ*m := by
    have h1 := hΔ m h.Jm le_rfl
    rwa [filter_true_of_mem fun v _ => by
      unfold dp; have := v.2.isLt; split <;> omega] at h1
  have c5 : ∑ e ∈ R₃, f e ≤ 4*ρ/q^2 := by
    refine (sum_le_card_nsmul _ _ (2/q^2/m) fun e he => ?_).trans ?_
    · exact (h.un_bd ((m3 e).1 he).1.2.1).2
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (c3.trans (mul_le_mul_of_nonneg_left c4 zero_le_two))
        (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
  have c6 := h.noise (s:=s) hρ hΔ (R:=R₃) fun e he => by
    obtain ⟨⟨r1, r2, r3⟩, r4⟩ := (m3 e).1 he
    exact ⟨r1, r2, r3, r4⟩
  have c7 := mul_le_mul_of_nonneg_right c1 hB0
  have c8 := mul_le_mul_of_nonneg_right c2 hB0
  have c9 : ∑ e ∈ R₃, f' e ≤ 8*ρ*(2/(q^2*τ^3)) := c6
  linarith only [c5, c7, c8, c9]

end Cfg

end LargeTrees.Rows

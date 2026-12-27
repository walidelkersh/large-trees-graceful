import LargeTrees.Rows.Draw
import LargeTrees.Rows.Weight

/-!
# Rows: expected loads

`avg_label`: the expected load of a label is at most `(1 + 4τ³)/Z`. `avg_len`: that of a length `d`
is `N q / (pd d Z)` up to coincidences, `N = 1 + τ(1 - 2d/m)`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m J : ℕ} {q τ Z ξ : ℝ} {pd : ℕ → ℝ} {p : Nm m → ℝ}

theorem prod_tri {e : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2) (f : Nm m → ℝ) :
    ∏ v ∈ (tri e).erase e.1, f v = f e.2.1 * f e.2.2 ∧
    ∏ v ∈ (tri e).erase e.2.1, f v = f e.1 * f e.2.2 ∧
    ∏ v ∈ (tri e).erase e.2.2, f v = f e.1 * f e.2.1 := by
  obtain ⟨p0, p1, p2, -⟩ := h
  have p0 : e.1.1 = 0 := p0
  have p1 : e.2.1.1 = 1 := p1
  have p2 : e.2.2.1 = 2 := p2
  have n1 : e.1 ≠ e.2.1 := fun h => by rw [h, p1] at p0; exact absurd p0 (by decide)
  have n2 : e.1 ≠ e.2.2 := fun h => by rw [h, p2] at p0; exact absurd p0 (by decide)
  have n3 : e.2.1 ≠ e.2.2 := fun h => by rw [h, p2] at p1; exact absurd p1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have : (tri e).erase e.1 = {e.2.1, e.2.2} := by
      ext v; simp only [tri, mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl); exacts [⟨n1.symm, by simp⟩, ⟨n2.symm, by simp⟩]
    rw [this, prod_pair n3]
  · have : (tri e).erase e.2.1 = {e.1, e.2.2} := by
      ext v; simp only [tri, mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl); exacts [⟨n1, by simp⟩, ⟨n3.symm, by simp⟩]
    rw [this, prod_pair n2]
  · have : (tri e).erase e.2.2 = {e.1, e.2.1} := by
      ext v; simp only [tri, mem_erase, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl); exacts [⟨n2, by simp⟩, ⟨n3, by simp⟩]
    rw [this, prod_pair n1]

/-- Expected load. -/
def EL (w : Nm m × Nm m × Nm m → ℝ) (p : Nm m → ℝ) (s : Nm m) : ℝ :=
  avg (fun e : Nm m × Nm m × Nm m => (tri e).erase s) (fun e => if s ∈ tri e ∧ nc e then w e else 0) p

theorem pairs_card {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ((range (m+1) ×ˢ range (m+1)).filter fun z : ℕ × ℕ =>
      1 ≤ z.1 ∧ 1 ≤ z.2 ∧ gap z.1 z.2 = d).card = 2*(m-d) := by
  have h1 : ((range (m+1) ×ˢ range (m+1)).filter fun z : ℕ × ℕ =>
      1 ≤ z.1 ∧ 1 ≤ z.2 ∧ gap z.1 z.2 = d) =
      (Icc 1 (m-d)).image (fun a => (a, a+d)) ∪ (Icc 1 (m-d)).image fun a => (a+d, a) := by
    ext ⟨a, y⟩
    simp only [mem_filter, mem_product, mem_range, mem_union, mem_image, mem_Icc, Prod.mk.injEq]
    unfold gap
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      by_cases h6 : a < y
      · exact Or.inl ⟨a, by omega, rfl, by omega⟩
      · exact Or.inr ⟨y, by omega, by omega, rfl⟩
    · rintro (⟨k, h1, rfl, rfl⟩ | ⟨k, h1, rfl, rfl⟩) <;> omega
  rw [h1, card_union_of_disjoint, card_image_of_injective, card_image_of_injective, Nat.card_Icc]
  · omega
  · intro a a' h; exact (Prod.mk.inj h).2
  · intro a a' h; exact (Prod.mk.inj h).1
  · rw [disjoint_left]
    rintro z h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨a', -, h3⟩ := mem_image.1 h2
    have := Prod.mk.inj h3
    omega

namespace Cfg
variable (h : Cfg m J q τ Z pd) (hl : ∀ i, i ≠ 2 → ∀ x, 1 ≤ x → x ≤ m → p (ob i x) = q)
  (hd : ∀ d, 1 ≤ d → d + J ≤ m → p (ob 2 d) = pd d)
include h

theorem Jpos : 1 ≤ J := by
  have ht := h.t0
  have hJ : (0:ℝ) < J := (by positivity : (0:ℝ) < 2/(τ^3)^2).trans_le h.law.big
  exact_mod_cast hJ

theorem pd_pos {d : ℕ} (h1 : 1 ≤ d) (h2 : d + J ≤ m) : 0 < pd d :=
  (by have := h.q0; positivity : 0 < q/2).trans_le (h.lo d h1 h2)

include hl hd

omit h in
theorem at_row {e : Nm m × Nm m × Nm m} (r : (num m).IsRow e.1 e.2.1 e.2.2)
    (a : Adm m J e.1.2.val e.2.1.2.val) : p e.1 = q ∧ p e.2.1 = q ∧
      p e.2.2 = pd (gap e.1.2.val e.2.1.2.val) := by
  have g := gap_row r
  obtain ⟨p0, p1, p2, -⟩ := r
  have p0 : e.1.1 = 0 := p0
  have p1 : e.2.1.1 = 1 := p1
  have p2 : e.2.2.1 = 2 := p2
  have l0 := e.1.2.isLt
  have l1 := e.2.1.2.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [← ob_eta e.1, p0]; exact hl 0 (by decide) _ a.1 (by omega)
  · rw [← ob_eta e.2.1, p1]; exact hl 1 (by decide) _ a.2.1 (by omega)
  · rw [← ob_eta e.2.2, p2, ← g]; exact hd _ a.2.2.1 a.2.2.2

/-- **Expected load of a label.** -/
theorem avg_label {s : Nm m} (hs : s.1 ≠ 2) : EL (wt m J q τ Z pd) p s ≤ (1 + 4*τ^3)/Z := by
  have hq := h.q0
  have ht := h.t0
  have ht1 := h.t1
  have hm := h.mp
  have hZ : 0 < Z := one_pos.trans_le h.z1
  let φ : ℕ → ℝ := fun y => ((if 1 ≤ y then τ/m else 0) + (1-τ)*(m*pn (τ^3) m J s.2.val y))/Z
  have h1τ : 0 ≤ 1 - τ := by linarith only [ht1]
  have hφ (y) : 0 ≤ φ y := by
    have := pn_nn (θ:=τ^3) (m:=m) (J:=J) s.2.val y
    have h2 : 0 ≤ if 1 ≤ y then τ/m else 0 := by split <;> positivity
    simp only [φ]
    positivity
  let o : Nm m × Nm m × Nm m → ℕ := fun e => if s.1 = 0 then e.2.1.2.val else e.1.2.val
  obtain ⟨R, hR⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔
      ((num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e) :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  have hcase {e : Nm m × Nm m × Nm m} (r : (num m).IsRow e.1 e.2.1 e.2.2) (hse : s ∈ tri e) :
      (s = e.1 ∧ o e = e.2.1.2.val) ∨ (s = e.2.1 ∧ o e = e.1.2.val) := by
    rcases tri_part r hse with ⟨p1, u⟩ | ⟨p1, u⟩ | ⟨p1, u⟩
    · exact Or.inl ⟨u, if_pos p1⟩
    · exact Or.inr ⟨u, if_neg (by rw [p1]; decide)⟩
    · exact absurd p1 hs
  have key (e : Nm m × Nm m × Nm m) : (if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) *
      ∏ v ∈ (tri e).erase s, p v ≤ if e ∈ R then φ (o e) else 0 := by
    have h0 : 0 ≤ if e ∈ R then φ (o e) else 0 := by split; exacts [hφ _, le_rfl]
    by_cases h1 : s ∈ tri e ∧ nc e
    · by_cases h2 : wt m J q τ Z pd e = 0
      · rw [h2, ite_self, zero_mul]; exact h0
      · obtain ⟨r, a⟩ := lift_row h2
        obtain ⟨q1, q2, q3⟩ := at_row hl hd r a
        have hpd := h.pd_pos a.2.2.1 a.2.2.2
        rw [if_pos h1, if_pos ((hR e).2 ⟨r, a, h1.1⟩)]
        have hw : wt m J q τ Z pd e = un m q τ Z pd e.1.2.val e.2.1.2.val +
          no m J q τ Z pd e.1.2.val e.2.1.2.val := if_pos ⟨r, a⟩
        have hval : wt m J q τ Z pd e * (q * pd (gap e.1.2.val e.2.1.2.val)) =
            (τ/m + (1-τ)*(m*pn (τ^3) m J e.1.2.val e.2.1.2.val))/Z := by
          rw [hw]
          unfold un no
          field_simp
          ring
        rcases hcase r h1.1 with ⟨u, v⟩ | ⟨u, v⟩
        · have h3 := (prod_tri r p).1
          rw [← u] at h3
          rw [h3, q2, q3, hval, v]
          simp only [φ]
          rw [if_pos a.2.1, u]
        · have h3 := (prod_tri r p).2.1
          rw [← u] at h3
          rw [h3, q1, q3, hval, v]
          simp only [φ]
          rw [if_pos a.1, u, pn_symm]
    · rw [if_neg h1, zero_mul]; exact h0
  unfold EL avg
  refine (sum_le_sum fun e _ => key e).trans ?_
  rw [sum_ite_mem, univ_inter]
  have hinj : Set.InjOn o R := fun e he e' he' ho => by
    obtain ⟨r, -, hse⟩ := (hR e).1 he
    obtain ⟨r', -, hse'⟩ := (hR e').1 he'
    rcases hcase r hse with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases hcase r' hse' with ⟨u', v'⟩ | ⟨u', v'⟩
    · exact row_eq r r' (by rw [← u, ← u']) (by rw [← v, ← v', ho])
    · have h1 : s.1 = 0 := (congrArg Prod.fst u).trans r.1
      have h2 : s.1 = 1 := (congrArg Prod.fst u').trans r'.2.1
      rw [h1] at h2; exact absurd h2 (by decide)
    · have h1 : s.1 = 1 := (congrArg Prod.fst u).trans r.2.1
      have h2 : s.1 = 0 := (congrArg Prod.fst u').trans r'.1
      rw [h1] at h2; exact absurd h2 (by decide)
    · exact row_eq r r' (by rw [← v, ← v', ho]) (by rw [← u, ← u'])
  rw [← sum_image (f:=φ) hinj]
  refine (sum_le_sum_of_subset_of_nonneg (t:=range (m+1)) (fun y hy => ?_) fun y _ _ => hφ y).trans ?_
  · obtain ⟨e, -, rfl⟩ := mem_image.1 hy
    simp only [o]
    split
    · exact mem_range.2 e.2.1.2.isLt
    · exact mem_range.2 e.1.2.isLt
  · simp only [φ]
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have h1 : ((range (m+1)).filter fun y => 1 ≤ y).card ≤ m := by
      refine (card_le_card (t:=Icc 1 m) fun y hy => ?_).trans (by simp)
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      have := mem_range.1 h1
      exact mem_Icc.2 ⟨h2, by omega⟩
    have h2 : (((range (m+1)).filter fun y => 1 ≤ y).card : ℝ) * (τ/m) ≤ τ := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h3 := h.law.label h.m1 (a:=s.2.val) (by have := s.2.isLt; omega)
    have h4 : m * ∑ y ∈ range (m+1), pn (τ^3) m J s.2.val y ≤ 1 + 4*τ^3 := by
      refine (mul_le_mul_of_nonneg_left h3 hm.le).trans (le_of_eq ?_)
      field_simp
    have h5 := mul_le_mul_of_nonneg_left h4 h1τ
    have h6 : 0 ≤ τ*τ^3 := by positivity
    nlinarith only [h2, h5, h6]

/-- **Expected load of a length.** -/
theorem avg_len (hξ : 0 < ξ) (hJ : ξ*m ≤ J) {d : ℕ} (hd1 : 1 ≤ d) (hdJ : d + J ≤ m) :
    EL (wt m J q τ Z pd) p (ob 2 d) ≤ (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) ∧
    (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) - 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) ≤
      EL (wt m J q τ Z pd) p (ob 2 d) := by
  have hq := h.q0
  have ht := h.t0
  have hm := h.mp
  have hZ : 0 < Z := one_pos.trans_le h.z1
  have hpd := h.pd_pos hd1 hdJ
  have hdm : d ≤ m := by omega
  set s : Nm m := ob 2 d with hs
  have hs2 : s.2.val = d := ob_val hdm
  set B := (2/q^2 + 2/(q^2*τ^3*ξ))/m with hB
  let ψ : ℕ × ℕ → ℝ := fun z => (τ/m + (1-τ)*(m*pn (τ^3) m J z.1 z.2))*(q/(pd d*Z))
  obtain ⟨R, hR⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔
      ((num m).IsRow e.1 e.2.1 e.2.2 ∧ Adm m J e.1.2.val e.2.1.2.val ∧ s ∈ tri e) :=
    ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
  have hgap {e : Nm m × Nm m × Nm m} (r : (num m).IsRow e.1 e.2.1 e.2.2) (hse : s ∈ tri e) :
      s = e.2.2 ∧ gap e.1.2.val e.2.1.2.val = d := by
    rcases tri_part r hse with ⟨p1, u⟩ | ⟨p1, u⟩ | ⟨p1, u⟩
    · exact absurd p1 (by rw [hs]; show (2 : Fin 3) ≠ 0; decide)
    · exact absurd p1 (by rw [hs]; show (2 : Fin 3) ≠ 1; decide)
    · exact ⟨u, by rw [gap_row r, ← u, hs2]⟩
  have hval {e} (he : e ∈ R) : wt m J q τ Z pd e * ∏ v ∈ (tri e).erase s, p v =
      ψ (e.1.2.val, e.2.1.2.val) := by
    obtain ⟨r, a, hse⟩ := (hR e).1 he
    obtain ⟨u, g⟩ := hgap r hse
    obtain ⟨q1, q2, -⟩ := at_row hl hd r a
    have h3 := (prod_tri r p).2.2
    rw [← u] at h3
    have hw : wt m J q τ Z pd e = un m q τ Z pd e.1.2.val e.2.1.2.val +
      no m J q τ Z pd e.1.2.val e.2.1.2.val := if_pos ⟨r, a⟩
    rw [h3, q1, q2, hw]
    unfold un no
    rw [g]
    simp only [ψ]
    field_simp
    ring
  have hfull : ∑ e ∈ R, ψ (e.1.2.val, e.2.1.2.val) = (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) := by
    have h1 : ∑ e ∈ R, ψ (e.1.2.val, e.2.1.2.val) =
        ∑ z ∈ (range (m+1) ×ˢ range (m+1)).filter (fun z : ℕ × ℕ =>
          1 ≤ z.1 ∧ 1 ≤ z.2 ∧ gap z.1 z.2 = d), ψ z := by
      refine sum_nbij (fun e => (e.1.2.val, e.2.1.2.val)) (fun e he => ?_) (fun e he e' he' h => ?_)
        (fun z hz => ?_) fun _ _ => rfl
      · obtain ⟨r, a, hse⟩ := (hR e).1 he
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 e.1.2.isLt, mem_range.2 e.2.1.2.isLt⟩,
          a.1, a.2.1, (hgap r hse).2⟩
      · exact row_eq ((hR e).1 he).1 ((hR e').1 he').1 (Prod.mk.inj h).1 (Prod.mk.inj h).2
      · obtain ⟨z1, z2, z3, z4⟩ := mem_filter.1 (mem_coe.1 hz)
        obtain ⟨z5, z6⟩ := mem_product.1 z1
        have z5 : z.1 ≤ m := Nat.lt_succ_iff.1 (mem_range.1 z5)
        have z6 : z.2 ≤ m := Nat.lt_succ_iff.1 (mem_range.1 z6)
        refine ⟨(ob 0 z.1, ob 1 z.2, ob 2 d), mem_coe.2 ((hR _).2 ⟨isRow_ob z5 z6 z4, ?_, ?_⟩), ?_⟩
        · show Adm m J (ob 0 z.1 : Nm m).2.val (ob 1 z.2 : Nm m).2.val
          rw [ob_val z5, ob_val z6]
          exact ⟨z2, z3, by rw [z4]; exact ⟨hd1, hdJ⟩⟩
        · simp [tri, hs]
        · exact Prod.ext (ob_val (i:=0) z5) (ob_val (i:=1) z6)
    rw [h1]
    simp only [ψ]
    rw [← sum_mul, sum_add_distrib, sum_const, pairs_card hd1 hdm, nsmul_eq_mul, ← mul_sum,
      ← mul_sum]
    have h2 : ∑ z ∈ (range (m+1) ×ˢ range (m+1)).filter (fun z : ℕ × ℕ =>
        1 ≤ z.1 ∧ 1 ≤ z.2 ∧ gap z.1 z.2 = d), pn (τ^3) m J z.1 z.2 = 1/m := by
      rw [← h.law.length hd1 hdJ, sum_filter, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
      by_cases h3 : gap a y = d
      · rw [if_pos h3]
        by_cases h4 : pn (τ^3) m J a y = 0
        · rw [h4, ite_self]
        · obtain ⟨h5, -, h6, -⟩ := pn_nat h.law h.m1 h4
          have h7 := h.Jpos
          exact if_pos ⟨by dsimp only; omega, by dsimp only; omega, h3⟩
      · rw [if_neg h3, if_neg fun h => h3 h.2.2]
    rw [h2]
    congr 1
    push_cast [Nat.cast_sub hdm]
    field_simp
    ring
  have hEL : EL (wt m J q τ Z pd) p s = ∑ e ∈ R.filter (fun e => nc e), ψ (e.1.2.val, e.2.1.2.val) := by
    unfold EL avg
    refine (sum_subset (subset_univ _) fun e _ he => ?_).symm.trans (sum_congr rfl fun e he => ?_)
    · dsimp only
      by_cases h1 : s ∈ tri e ∧ nc e
      · by_cases h2 : wt m J q τ Z pd e = 0
        · rw [h2, ite_self, zero_mul]
        · obtain ⟨r, a⟩ := lift_row h2
          exact absurd (mem_filter.2 ⟨(hR e).2 ⟨r, a, h1.1⟩, h1.2⟩) he
      · rw [if_neg h1, zero_mul]
    · obtain ⟨h1, h2⟩ := mem_filter.1 he
      dsimp only
      rw [if_pos ⟨((hR e).1 h1).2.2, h2⟩]
      exact hval h1
  have hbound {e} (he : e ∈ R) : 0 ≤ ψ (e.1.2.val, e.2.1.2.val) ∧ ψ (e.1.2.val, e.2.1.2.val) ≤ B := by
    obtain ⟨r, a, hse⟩ := (hR e).1 he
    obtain ⟨u, -⟩ := hgap r hse
    obtain ⟨q1, q2, -⟩ := at_row hl hd r a
    have h3 := (prod_tri r p).2.2
    rw [← u, q1, q2] at h3
    obtain ⟨w1, w2⟩ := h.wt_bd hξ hJ e
    rw [← hval he, h3]
    have hq2 : q*q ≤ 1 := mul_le_one₀ h.q1 hq.le h.q1
    exact ⟨by positivity, (mul_le_of_le_one_right w1 hq2).trans w2⟩
  have hsplit := sum_filter_add_sum_filter_not R (fun e => nc e)
    fun e => ψ (e.1.2.val, e.2.1.2.val)
  have h1 : 0 ≤ ∑ e ∈ R.filter (fun e => ¬ nc e), ψ (e.1.2.val, e.2.1.2.val) :=
    sum_nonneg fun e he => (hbound (mem_filter.1 he).1).1
  have h2 : ∑ e ∈ R.filter (fun e => ¬ nc e), ψ (e.1.2.val, e.2.1.2.val) ≤ 2*B := by
    refine (sum_le_card_nsmul _ _ B fun e he => (hbound (mem_filter.1 he).1).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast coin_rows (J:=J) (s:=s) fun e he => by
      obtain ⟨h3, h4⟩ := mem_filter.1 he
      obtain ⟨r, a, hse⟩ := (hR e).1 h3
      exact ⟨r, a, hse, h4⟩
  rw [hEL, ← hfull]
  constructor <;> linarith only [hsplit, h1, h2]

omit h hl hd in
/-- Lengths outside the window carry no load. -/
theorem avg_out {s : Nm m} (hs : s.1 = 2) (ho : ¬ (1 ≤ s.2.val ∧ s.2.val + J ≤ m)) :
    EL (wt m J q τ Z pd) p s = 0 := by
  unfold EL avg
  refine sum_eq_zero fun e _ => ?_
  dsimp only
  by_cases h1 : s ∈ tri e ∧ nc e
  · by_cases h2 : wt m J q τ Z pd e = 0
    · rw [h2, ite_self, zero_mul]
    · obtain ⟨r, a⟩ := lift_row h2
      have g := gap_row r
      rcases tri_part r h1.1 with ⟨p1, u⟩ | ⟨p1, u⟩ | ⟨p1, u⟩
      · rw [hs] at p1; exact absurd p1 (by decide)
      · rw [hs] at p1; exact absurd p1 (by decide)
      · rw [← u] at g
        exact absurd (g ▸ a.2.2) ho
  · rw [if_neg h1, zero_mul]

end Cfg

end LargeTrees.Rows

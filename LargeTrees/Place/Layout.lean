import LargeTrees.Place.BulkLengths
import LargeTrees.Place.Sums
import LargeTrees.Place.Tiles

/-!
# Bulk, ends and start together

`Layout`: conditions on the bulk `S`, the tiles `R` and the start in `E`. `Layout.sums` derives all load inequalities.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m n H w : ℕ} {Kx Cx Tx V : Type} [Fintype Kx] [DecidableEq Kx] [Fintype Cx] [DecidableEq Cx] [Fintype Tx]

/-- Lengths used by distinguished parents. -/
def qc (E : Env m H) (S : Slab m n Kx) : ℝ := if E.C.dep = true then E.C.q else S.Nc E/m

/-- Reserve for hub tokens. -/
def Env.th (E : Env m H) : ℝ := (H+1)*E.C.θ

/-- Length load of the ends at the deficit `h`. -/
def endp (E : Env m H) (S : Slab m n Kx) (J : ℕ) (τ : ℝ) (h : ℕ) : ℝ :=
  if h < J then 1 - qc E S - E.th else (1 - E.C.q + E.C.q*τ - qc E S - E.th)*(1 - prof S.b S.l h)

/-- All pieces. -/
def Env.all (E : Env m H) (S : Slab m n Kx) (R : Tiles m Cx Tx V) (w : ℕ) :
    Fam m H n w ((Kx × Bool) ⊕ (Cx × Tx)) (Kx ⊕ Cx) := E.fam w ((S.part E.PI).join (R.part n w))

/-- Conditions on bulk, tiles and start. -/
structure Layout (E : Env m H) (S : Slab m n Kx) (R : Tiles m Cx Tx V) (w L r A J₀ Jc s₀ hm J J₂ : ℕ)
    (e : ℝ) (ε₁ ε₂ : ℕ → ℝ) (τ K ρ₁ η κ lam b₂ : ℝ) : Prop where
  hS : S.Good E w L A J₀ s₀ e ε₁ ε₂
  hR : R.Good E w L r A J₀ s₀ hm
  hE : E.Good J₀ s₀
  cross : ∀ k c v, R.e c v ∉ S.Z k ∧ ∀ u ∈ S.Z k, ¬ E.G.Adj u (R.e c v)
  kx : Fintype.card Kx ≤ m
  c0 : 0 < Fintype.card Cx
  cm : Fintype.card Cx ≤ m
  g1 : ∀ τ k, R.g τ k ≤ 1
  gs : ∑ τ, ∑ k ∈ range n, R.g τ k ≤ Fintype.card Cx
  ctj : ∀ v, v ∉ E.PI → ∀ j, E.ct v = some j → ∃ y ∈ E.Y₀, E.G.Adj v y ∧ (E.f₀ y).val = E.C.a j
  dep0 : E.C.dep = true → ∀ k, ∀ v ∈ S.Z k ∩ E.PI, (∀ y ∈ E.nbs v, (E.f₀ y).val = 0) ∧ (E.nbs v).card = 1
  pi1 : E.C.q*m - 1 ≤ ∑ k, ((S.Z k ∩ E.PI).card : ℝ)
  pi2 : ∑ k, ((S.Z k ∩ E.PI).card : ℝ) ≤ E.C.q*m
  no : ∑ k, (((S.Z k).filter fun v => v ∉ E.PI).card : ℝ) ≤ (1 - 2*E.C.q - b₂)*m
  nl : ∑ j, ∑ k, (((S.Z k).filter fun v => v ∉ E.PI ∧ E.ct v = some j).card : ℝ) ≤ (1 - 5*E.C.q)*m
  mo : S.Mo E ≤ m
  t1 : ∀ x ≤ m, (E.fam w (R.part n w)).LV (fun v => v ∉ E.PI) x ≤ (1 - 5*E.C.q)*(1 - prof S.b S.l (min x (m-x)))
  t2 : ∃ tq : Fin H → ℝ, (∀ j, 0 ≤ tq j) ∧ ∑ j, tq j ≤ 1 - 5*E.C.q ∧ ∀ j, ∀ x ≤ m,
    (E.fam w (R.part n w)).LV (fun v => v ∉ E.PI ∧ E.ct v = some j) x ≤ tq j*(1 - prof S.b S.l (min x (m-x)))
  t3 : ∀ d, 1 ≤ d → d ≤ m → (E.fam w (R.part n w)).LD hR.hw (E.fam w (R.part n w)).new d ≤ endp E S J τ (m-d)
  t4 : ∑ d ∈ (Icc 1 m).filter (fun d => d + J₂ ≤ m), (endp E S J τ (m-d) -
    (E.fam w (R.part n w)).LD hR.hw (E.fam w (R.part n w)).new d) ≤ lam
  s1 : ∀ d, 1 ≤ d → d + J ≤ m → 0 ≤ S.tot E w ε₁ ε₂ (40/w + 200*e^2) d ∧
    S.tot E w ε₁ ε₂ (40/w + 200*e^2) d ≤ 2*m ∧
    S.tot E w ε₁ ε₂ (40/w + 200*e^2) d ≤ (goal m E.C.q τ d - qc E S + κ)*m
  s2 : ∀ d, 1 ≤ d → d + J ≤ m → S.tot E w ε₁ ε₂ (-(40/w + 200*e^2)) d ≤ 2*m ∧
    (goal m E.C.q τ d - qc E S - E.C.q*(K*τ^2)/2)*m ≤ S.tot E w ε₁ ε₂ (-(40/w + 200*e^2)) d
  y0 : (E.Y₀.card : ℝ) ≤ ρ₁/4*J
  la : (E.Λ.card : ℝ) ≤ E.C.q*m + ρ₁/2*m
  lf : ((E.Λᶜ \ E.Y₀).card : ℝ) ≤ ∑ k, ((S.Z k).card : ℝ) + ρ₁/8*m
  cov₀ : ∀ d, 1 ≤ d → d ≤ m → m < d + Jc → d ∈ lengths E.G E.Y₀ E.f₀
  hw3 : 100 ≤ w
  hwn : 1000*w^2 ≤ n
  bB : E.C.B ≤ S.b
  j1 : J + 5 ≤ S.b
  j2 : S.J₁ + A + 2*w ≤ J₂
  j3 : J₂ ≤ J
  j4 : Jc ≤ J₂
  j5 : 0 < J
  dm : 2*(2^(S.l+2)*S.b) ≤ m
  q8 : E.C.q ≤ 1/8
  τ0 : 0 ≤ τ
  K0 : 0 ≤ K
  τ1 : τ + K*τ^2 ≤ 1/4
  a0 : 3/S.l + E.th ≤ b₂ ∧ 3/S.l + E.th ≤ 3*E.C.q
  aT : 14/S.l + 2*e + 4/w + H*E.C.θ ≤ E.C.q/2
  a1 : 2*E.C.q*τ*(2^S.l*S.b) ≤ κ*m
  a2 : 2*κ + 6/S.l + E.th ≤ E.C.q*(K*τ^2)
  a3 : 6/S.l + 1/m + E.th ≤ E.C.q*(K*τ^2)/2
  a4 : J₂ + 25*(4*S.s+4) + lam + (E.th + 1/m) ≤ ρ₁/32*J
  a4' : E.th + 1/m ≤ ρ₁/32
  a4'' : (2^(S.l+2)*S.b : ℕ) ≤ ρ₁/64*m
  a5 : J₂ + (E.th + 1/m)*J + lam ≤ Jc + η/2*m
  a6 : w + 2*(2^S.l*S.b) + 25*(4*S.s+4) ≤ ρ₁/8*m
  a7 : 1 + 2*S.J₁ + w ≤ ρ₁/4*J

namespace Slab
variable {S : Slab m n Kx} {E : Env m H} {L A J₀ s₀ : ℕ} {e : ℝ} {ε₁ ε₂ : ℕ → ℝ}

omit [DecidableEq Kx] in
theorem part_sum (Q : Finset (Fin (m+1))) (g : Kx × Bool → ℝ) : ∑ z, ∑ U, (S.part Q).φ z U * g z =
    (∑ k, ((∑ U ∈ range n, S.full U)*g (k, true) + (∑ U ∈ range n, S.rest U)*g (k, false)))/m := by
  have h1 (f : ℕ → ℝ) (c : ℝ) : ∑ U : Fin n, f U/m * c = (∑ U ∈ range n, f U)*c/m := by
    rw [← Fin.sum_univ_eq_sum_range f n, sum_mul, sum_div]
    exact sum_congr rfl fun U _ => by ring
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, add_div]
  exact congrArg₂ (· + ·) (h1 S.full _) (h1 S.rest _)

theorem depth_card (c : ℕ) : ((range n).filter fun U => min U (n-1-U) < c).card ≤ 2*c := by
  have h1 : ((range n).filter fun U => min U (n-1-U) < c) ⊆ range c ∪ Ico (n-c) n := fun U hU => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hU
    have h1 := mem_range.1 h1
    rw [mem_union, mem_range, mem_Ico]
    omega
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [card_range, Nat.card_Ico]; omega

omit [Fintype Kx] [DecidableEq Kx] in
theorem full_sum (hl : 0 < S.l) (hb : 0 < S.b) :
    (n:ℝ) - 2*(2^S.l*S.b) - 25*(4*S.s+4) ≤ ∑ U ∈ range n, S.full U := by
  let P (U : ℕ) : Prop := min U (n-1-U) < 2^S.l*S.b
  have h1 : ∑ U ∈ range n, ((1:ℝ) - (if P U then 1 else 0) - (if Bad S.tilts S.s U then 1 else 0)) ≤
      ∑ U ∈ range n, S.full U := by
    refine sum_le_sum fun U _ => ?_
    have h2 := full_nn (S:=S) U
    by_cases h3 : P U
    · rw [if_pos h3]; split <;> linarith only [h2]
    · by_cases h4 : Bad S.tilts S.s U
      · rw [if_neg h3, if_pos h4]; linarith only [h2]
      · rw [if_neg h3, if_neg h4]
        unfold full wgt
        rw [if_neg h4, prof_one hl hb (not_lt.1 h3)]
        norm_num
  refine le_trans ?_ h1
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  have h2 : (((range n).filter P).card : ℝ) ≤ 2*(2^S.l*S.b) := by exact_mod_cast depth_card (n:=n) (2^S.l*S.b)
  have h3 : (((range n).filter (Bad S.tilts S.s)).card : ℝ) ≤ 25*(4*S.s+4) := by
    exact_mod_cast bad_card (𝒯:=S.tilts) (s:=S.s) ((card_le_three).trans (by norm_num))
  linarith only [h2, h3]

omit [Fintype Kx] [DecidableEq Kx] in
theorem both_sum (hb : S.J₁ ≤ 2*S.b) : (n:ℝ) - 2*S.J₁ ≤ ∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U ∧
    ∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U ≤ n := by
  rw [← sum_add_distrib]
  constructor
  · have h1 : ∑ U ∈ range n, ((1:ℝ) - (if min U (n-1-U) < S.J₁ then 1 else 0)) ≤
        ∑ U ∈ range n, (S.full U + S.rest U) := by
      refine sum_le_sum fun U _ => ?_
      have h2 := both_eq hb U
      unfold both at h2
      rw [h2]
      by_cases h3 : min U (n-1-U) < S.J₁
      · rw [if_pos h3, if_neg (not_le.2 h3)]; norm_num
      · rw [if_neg h3, if_pos (not_lt.1 h3)]; norm_num
    refine le_trans ?_ h1
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h2 : (((range n).filter fun U => min U (n-1-U) < S.J₁).card : ℝ) ≤ 2*S.J₁ := by
      exact_mod_cast depth_card (n:=n) S.J₁
    linarith only [h2]
  · refine (sum_le_sum fun U _ => both_le U).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]

end Slab

omit [DecidableEq Cx] in
theorem Tiles.part_sum {R : Tiles m Cx Tx V} (g : Cx × Tx → ℝ) : ∑ z, ∑ U, (R.part n w).φ z U * g z =
    (∑ c, ∑ τ, (∑ k ∈ range n, R.g τ k)*g (c, τ))/Fintype.card Cx := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun τ _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (R.g τ) n, sum_mul, sum_div]
  refine sum_congr rfl fun U _ => ?_
  show R.g τ U/Fintype.card Cx * _ = _
  ring

namespace Layout
variable {E : Env m H} {S : Slab m n Kx} {R : Tiles m Cx Tx V} {L r A J₀ Jc s₀ hm J J₂ : ℕ}
    {e : ℝ} {ε₁ ε₂ : ℕ → ℝ} {τ K ρ₁ η κ lam b₂ : ℝ}

theorem fit (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) : (E.all S R w).Fit r := by
  have h1 := h.hS.fit h.hE
  have h2 := h.hR.fit (n:=n) h.hE
  refine join_fit ?_ h2 fun z z' => ?_
  · exact ⟨h1.base, h1.sub₀, h1.zero, h1.par₀, h1.sub, h1.out, fun i => (h1.rk i).trans h.hR.hL,
      fun i => ⟨(h1.stp i).1, (h1.stp i).2.trans h.hR.hL⟩, h1.one, h1.fit, h1.awayL, h1.awayD, h1.gap, h1.sep, h1.nn⟩
  · refine ⟨disjoint_left.2 fun u hu hu' => ?_, fun u hu u' hu' => ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_image.1 hu'
      exact (h.cross z.1 z'.1 v).1 (Slab.part_sub hu).1
    · obtain ⟨v, _, rfl⟩ := mem_image.1 hu'
      exact (h.cross z.1 z'.1 v).2 u (Slab.part_sub hu).1

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem m0 (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) : (0:ℝ) < m := by
  exact_mod_cast h.c0.trans_le h.cm

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem nm (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) : (n:ℝ) = m + 2 - w := by
  have h1 := h.hS.hn
  have h2 : (m:ℝ) + 2 = n + w := by exact_mod_cast h1
  linarith only [h2]

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem j1b (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) : S.J₁ ≤ 2*S.b := by
  have := h.hS.c₂; omega

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem weight
    (g : (Kx × Bool) ⊕ (Cx × Tx) → ℝ) : ∑ i, ∑ U, (E.all S R w).φ i U * g i =
    (∑ k, ((∑ U ∈ range n, S.full U)*g (.inl (k, true)) + (∑ U ∈ range n, S.rest U)*g (.inl (k, false))))/m +
      (∑ c, ∑ τ, (∑ k ∈ range n, R.g τ k)*g (.inr (c, τ)))/Fintype.card Cx := by
  have h1 := join_sum (S:=S.part E.PI) (S':=R.part n w) g
  rw [Slab.part_sum, Tiles.part_sum] at h1
  exact h1

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem tot (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) :
    ∑ i, ∑ U, (E.all S R w).φ i U ≤ 2*m := by
  have h1 := Layout.weight (E:=E) (S:=S) (R:=R) (w:=w) fun _ => 1
  simp only [mul_one] at h1
  rw [h1]
  have hm := h.m0
  have hC : (0:ℝ) < Fintype.card Cx := by exact_mod_cast h.c0
  have hw : (100:ℝ) ≤ w := by exact_mod_cast h.hw3
  have h2 : (∑ _k : Kx, (∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U))/m ≤ m := by
    rw [div_le_iff₀ hm, sum_const, card_univ, nsmul_eq_mul]
    have h3 : (Fintype.card Kx : ℝ) ≤ m := by exact_mod_cast h.kx
    have h4 := (Slab.both_sum (S:=S) h.j1b).2
    have h5 := h.nm
    exact mul_le_mul h3 (by linarith only [h4, h5, hw])
      (add_nonneg (sum_nonneg fun U _ => Slab.full_nn U) (sum_nonneg fun U _ => Slab.rest_nn U)) hm.le
  have h3 : (∑ _c : Cx, ∑ τ, ∑ k ∈ range n, R.g τ k)/Fintype.card Cx ≤ m := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hC.ne']
    exact h.gs.trans (by exact_mod_cast h.cm)
  linarith only [h2, h3]

theorem lI (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) (k : Kx ⊕ Cx) :
    ∑ i ∈ univ.filter (fun i => (E.all S R w).κ i = k), ∑ U, (E.all S R w).φ i U ≤ 1 := by
  have h1 := Layout.weight (E:=E) (S:=S) (R:=R) (w:=w) fun i => if (E.all S R w).κ i = k then 1 else 0
  have h2 : ∑ i ∈ univ.filter (fun i => (E.all S R w).κ i = k), ∑ U, (E.all S R w).φ i U =
      ∑ i, ∑ U, (E.all S R w).φ i U * (if (E.all S R w).κ i = k then 1 else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · simp only [mul_one]
    · simp only [mul_zero, sum_const_zero]
  rw [h2, h1]
  have hm := h.m0
  have hC : (0:ℝ) < Fintype.card Cx := by exact_mod_cast h.c0
  have hw : (100:ℝ) ≤ w := by exact_mod_cast h.hw3
  rcases k with k | c
  · have e1 (k' : Kx) (o : Bool) : (if (E.all S R w).κ (.inl (k', o)) = .inl k then (1:ℝ) else 0) = if k' = k then 1 else 0 := by
      by_cases hk : k' = k
      · rw [if_pos hk]; exact if_pos (congrArg Sum.inl hk)
      · rw [if_neg hk]; exact if_neg fun h3 => hk (Sum.inl.inj h3)
    have e2 (z : Cx × Tx) : (if (E.all S R w).κ (.inr z) = .inl k then (1:ℝ) else 0) = 0 :=
      if_neg fun h3 => Sum.inr_ne_inl h3
    simp only [e1, e2, mul_zero, sum_const_zero, zero_div, add_zero, mul_ite, mul_one]
    have h3 : ∑ k' : Kx, ((if k' = k then ∑ U ∈ range n, S.full U else 0) +
        (if k' = k then ∑ U ∈ range n, S.rest U else 0)) = ∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U := by
      rw [sum_add_distrib, sum_ite_eq' univ k, sum_ite_eq' univ k, if_pos (mem_univ _), if_pos (mem_univ _)]
    rw [h3, div_le_one hm]
    have h4 := (Slab.both_sum (S:=S) h.j1b).2
    have h5 := h.nm
    linarith only [h4, h5, hw]
  · have e1 (z : Kx × Bool) : (if (E.all S R w).κ (.inl z) = .inr c then (1:ℝ) else 0) = 0 :=
      if_neg fun h3 => Sum.inl_ne_inr h3
    have e2 (c' : Cx) (τ : Tx) : (if (E.all S R w).κ (.inr (c', τ)) = .inr c then (1:ℝ) else 0) = if c' = c then 1 else 0 := by
      by_cases hk : c' = c
      · rw [if_pos hk]; exact if_pos (congrArg Sum.inr hk)
      · rw [if_neg hk]; exact if_neg fun h3 => hk (Sum.inr.inj h3)
    simp only [e1, e2, mul_zero, add_zero, sum_const_zero, zero_div, zero_add]
    have h3 : ∑ c' : Cx, ∑ τ, (∑ k ∈ range n, R.g τ k)*(if c' = c then (1:ℝ) else 0) = ∑ τ, ∑ k ∈ range n, R.g τ k := by
      rw [sum_eq_single_of_mem c (mem_univ _)]
      · simp only [if_true, mul_one]
      · intro c' _ hc
        simp only [if_neg hc, mul_zero, sum_const_zero]
    rw [h3, div_le_one hC]
    exact h.gs

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem anch (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) :
    E.C.q*m ≤ ∑ i, ∑ U, (E.all S R w).φ i U*(((E.all S R w).Z i).filter fun u => u ∈ E.Λ.image E.par).card + ρ₁/4*J := by
  have hm := h.m0
  rw [Layout.weight fun i => ((((E.all S R w).Z i).filter fun u => u ∈ E.Λ.image E.par).card : ℝ)]
  have h2 : 0 ≤ (∑ c, ∑ τ, (∑ k ∈ range n, R.g τ k)*
      ((((E.all S R w).Z (.inr (c, τ))).filter fun u => u ∈ E.Λ.image E.par).card : ℝ))/Fintype.card Cx :=
    div_nonneg (sum_nonneg fun c _ => sum_nonneg fun τ _ => mul_nonneg (sum_nonneg fun k _ => h.hR.g0 _ _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h3 (A : Finset (Fin (m+1))) {_ : DecidablePred fun v => v ∈ E.Λ.image E.par} :
      A.filter (fun v => v ∈ E.Λ.image E.par) = A ∩ E.PI := filter_mem_eq_inter
  have h4 (k : Kx) : (∑ U ∈ range n, S.full U)*
      ((((E.all S R w).Z (.inl (k, true))).filter fun u => u ∈ E.Λ.image E.par).card : ℝ) +
      (∑ U ∈ range n, S.rest U)*((((E.all S R w).Z (.inl (k, false))).filter fun u => u ∈ E.Λ.image E.par).card : ℝ) =
      (∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U)*((S.Z k ∩ E.PI).card : ℝ) := by
    rw [h3, h3]
    show _*(((S.Z k) ∩ E.PI).card : ℝ) + _*(((S.Z k ∩ E.PI) ∩ E.PI).card : ℝ) = _
    rw [inter_assoc, inter_self]; ring
  have h5 := (Slab.both_sum (S:=S) h.j1b).1
  have h6 := h.nm
  have h7 : (n - 2*S.J₁)*(E.C.q*m - 1)/m ≤ (∑ k, (∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U)*((S.Z k ∩ E.PI).card : ℝ))/m := by
    refine div_le_div_of_nonneg_right ?_ hm.le
    rw [← mul_sum]
    by_cases h8 : (n:ℝ) - 2*S.J₁ ≤ 0 ∨ E.C.q*m - 1 ≤ 0
    · have h9 : 0 ≤ (∑ U ∈ range n, S.full U + ∑ U ∈ range n, S.rest U)*∑ k, ((S.Z k ∩ E.PI).card : ℝ) :=
        mul_nonneg (add_nonneg (sum_nonneg fun U _ => Slab.full_nn U) (sum_nonneg fun U _ => Slab.rest_nn U))
          (sum_nonneg fun k _ => Nat.cast_nonneg _)
      by_cases h10 : (n:ℝ) - 2*S.J₁ ≤ 0
      · by_cases h11 : E.C.q*m - 1 ≤ 0
        · -- both factors are negative: `q m ≤ 1` and few times; compare directly
          have h12 : 0 ≤ (S.J₁ : ℝ) := Nat.cast_nonneg _
          have h13 := h.hS.c₂
          have h14 := h.hS.c₃
          have h15 : (4*(2*S.J₁) : ℕ) ≤ 4*n := by omega
          have h16 : (4*(2*S.J₁) : ℝ) ≤ 4*n := by exact_mod_cast h15
          have h17 : (n:ℝ) - 2*S.J₁ = 0 := le_antisymm h10 (by linarith only [h16])
          rw [h17, zero_mul]; exact h9
        · exact (mul_nonpos_of_nonpos_of_nonneg h10 (not_le.1 h11).le).trans h9
      · have h11 := h8.resolve_left h10
        exact (mul_nonpos_of_nonneg_of_nonpos (not_le.1 h10).le h11).trans h9
    · push_neg at h8
      exact mul_le_mul h5 h.pi1 h8.2.le (h8.1.le.trans h5)
  rw [sum_congr rfl fun k _ => h4 k]
  have h8 : E.C.q*m - (1 + 2*S.J₁ + w) ≤ (n - 2*S.J₁)*(E.C.q*m - 1)/m := by
    rw [le_div_iff₀ hm, h6]
    have q0 := E.C.q0
    have q8 := h.q8
    have hJ : (0:ℝ) ≤ S.J₁ := Nat.cast_nonneg _
    have hw : (100:ℝ) ≤ w := by exact_mod_cast h.hw3
    have h9 : 0 ≤ (1 - E.C.q)*(m*(2*S.J₁ + w)) :=
      mul_nonneg (by linarith only [q8]) (mul_nonneg hm.le (by linarith only [hJ, hw]))
    have h10 : 0 ≤ E.C.q*m := mul_nonneg q0.le hm.le
    nlinarith only [h9, h10, hJ, hw]
  have h9 := h.a7
  linarith only [h2, h7, h8, h9]

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem free (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) :
    ((E.Λᶜ \ E.Y₀).card : ℝ) ≤ ∑ i, ∑ U, (E.all S R w).φ i U*((E.all S R w).Z i).card + ρ₁/4*m := by
  have hm := h.m0
  rw [Layout.weight fun i => (((E.all S R w).Z i).card : ℝ)]
  have h2 : 0 ≤ (∑ c, ∑ τ, (∑ k ∈ range n, R.g τ k)*
      (((E.all S R w).Z (.inr (c, τ))).card : ℝ))/Fintype.card Cx :=
    div_nonneg (sum_nonneg fun c _ => sum_nonneg fun τ _ => mul_nonneg (sum_nonneg fun k _ => h.hR.g0 _ _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h3 := Slab.full_sum (S:=S) h.hS.l0 (by have := h.hS.c₂; omega)
  have h4 : (∑ U ∈ range n, S.full U)*(∑ k, ((S.Z k).card : ℝ))/m ≤
      (∑ k, ((∑ U ∈ range n, S.full U)*(((E.all S R w).Z (.inl (k, true))).card : ℝ) +
        (∑ U ∈ range n, S.rest U)*(((E.all S R w).Z (.inl (k, false))).card : ℝ)))/m := by
    refine div_le_div_of_nonneg_right ?_ hm.le
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun U _ => Slab.rest_nn U) (Nat.cast_nonneg _))
  have h5 : ∑ k, ((S.Z k).card : ℝ) ≤ m := by
    have h6 := h.no
    have h7 := h.pi2
    have h8 (k : Kx) : ((S.Z k).card : ℝ) = (((S.Z k).filter fun v => v ∉ E.PI).card : ℝ) + ((S.Z k ∩ E.PI).card : ℝ) := by
      have h9 := filter_card_add_filter_neg_card_eq_card (s:=S.Z k) (fun v => v ∈ E.PI)
      rw [filter_mem_eq_inter] at h9
      have h10 : (S.Z k).card = ((S.Z k).filter fun v => v ∉ E.PI).card + (S.Z k ∩ E.PI).card := by
        rw [← h9, add_comm]
      exact_mod_cast h10
    rw [sum_congr rfl fun k _ => h8 k, sum_add_distrib]
    have h9 : 0 ≤ b₂ := le_trans (add_nonneg (by positivity) (mul_nonneg (by positivity) E.C.th0.le)) h.a0.1
    have h10 := mul_nonneg h9 hm.le
    have h11 := mul_nonneg E.C.q0.le hm.le
    nlinarith only [h6, h7, h10, h11]
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ U ∈ range n, S.full U := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k, ((S.Z k).card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact sum_nonneg fun k _ => Nat.cast_nonneg _
  rw [← hW] at h3 h4
  rw [← hN] at h4 h5
  have h6 := h.lf
  rw [← hN] at h6
  have h7 := h.a6
  have h8 := h.nm
  have h9 : N - ρ₁/8*m ≤ W*N/m := by
    rw [le_div_iff₀ hm]
    have h10 : m - ρ₁/8*m ≤ W := by linarith only [h3, h7, h8]
    have h11 := mul_le_mul_of_nonneg_right h10 hN0
    have h12 : 0 ≤ ρ₁/8*m := le_trans (by positivity) h7
    have h13 : ρ₁/8*m*N ≤ ρ₁/8*m*m := mul_le_mul_of_nonneg_left h5 h12
    linarith only [h11, h13]
  rw [← hW]
  linarith only [h2, h4, h6, h9]

end Layout
end LargeTrees.Place

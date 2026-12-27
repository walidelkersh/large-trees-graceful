import LargeTrees.Place.LayoutLoads

/-!
# A layout satisfies all conditions on loads
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m n H w : ℕ} {Kx Cx Tx V : Type} [Fintype Kx] [DecidableEq Kx] [Fintype Cx] [DecidableEq Cx] [Fintype Tx]
  {E : Env m H} {S : Slab m n Kx} {R : Tiles m Cx Tx V} {L r A J₀ Jc s₀ hm J J₂ : ℕ}
  {e : ℝ} {ε₁ ε₂ : ℕ → ℝ} {τ K ρ₁ η κ lam b₂ : ℝ}

omit [DecidableEq Cx] in
theorem Tiles.LV_zero {Q : Fin (m+1) → Prop} (hQ : ∀ c v, ¬ Q (R.e c v)) (x : ℕ) :
    (E.fam w (R.part n w)).LV Q x = 0 := by
  unfold Fam.LV
  refine sum_eq_zero fun i _ => sum_eq_zero fun U _ => ?_
  rw [sum_eq_zero, mul_zero]
  intro v hv
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  obtain ⟨u, _, rfl⟩ := mem_image.1 h1
  exact (hQ _ _ h2).elim

namespace Layout

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem rho (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) : 0 ≤ ρ₁ := by
  have h1 := h.a7
  have hJ : (0:ℝ) < J := by exact_mod_cast h.j5
  have h2 : (0:ℝ) ≤ 1 + 2*S.J₁ + w := by positivity
  by_contra h3
  have h4 := mul_neg_of_neg_of_pos (by linarith only [h3] : ρ₁/4 < 0) hJ
  linarith only [h1, h2, h4]

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem lam0 (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) (D : Finset ℕ) (hD : D ⊆ Icc 1 m) :
    ∑ d ∈ D, (if d + J₂ ≤ m then endp E S J τ (m-d) - tl E R n h.hS.hw d else 0) ≤ lam := by
  have nn (d) (hd : d ∈ Icc 1 m) : 0 ≤ (if d + J₂ ≤ m then endp E S J τ (m-d) - tl E R n h.hS.hw d else 0) := by
    split
    · obtain ⟨h1, h2⟩ := mem_Icc.1 hd
      exact sub_nonneg.2 (h.t3 d h1 h2)
    · exact le_rfl
  refine (sum_le_sum_of_subset_of_nonneg hD fun d hd _ => nn d hd).trans ?_
  rw [← sum_filter]
  exact h.t4

/-- **Total loss.** -/
theorem len (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {k : ℕ} (hk : J ≤ k) (hkm : k ≤ m) :
    ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k),
      (if m < d + J then 1 else max ((E.all S R w).dem h.hS.hw d) (goal m E.C.q τ d - E.C.q*(K*τ^2))) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), (E.all S R w).LD h.hS.hw (E.all S R w).new d + ρ₁/8*k := by
  obtain ⟨D, hD⟩ : ∃ D, D = (Icc 1 m).filter (fun d => m ≤ d + k) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = 2^(S.l+2)*S.b := ⟨_, rfl⟩
  rw [← hD]
  have hsub : D ⊆ Icc 1 m := by rw [hD]; exact filter_subset _ _
  have hm := h.m0
  have hi : (0:ℝ) ≤ 1/m := by positivity
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  have nn := h.fit.nn
  have key (d) (hd : d ∈ D) :
      (if m < d + J then 1 else max ((E.all S R w).dem h.hS.hw d) (goal m E.C.q τ d - E.C.q*(K*τ^2))) ≤
      (E.all S R w).LD h.hS.hw (E.all S R w).new d + ((E.th + 1/m) + S.lost E h.hS.hw d/m +
        (if d + J₂ ≤ m then endp E S J τ (m-d) - tl E R n h.hS.hw d else 0) +
        ((if m < d + J₂ then 1 else 0) + (if d < D₀ then 1 else 0))) := by
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hd)
    have h3 := h.le_one h1 h2
    have h4 := Fam.LD_nn h.hS.hw nn (E.all S R w).new d
    have h5 : 0 ≤ S.lost E h.hS.hw d/m := div_nonneg (Slab.lost_nn _ _) hm.le
    have h6 : 0 ≤ (if d + J₂ ≤ m then endp E S J τ (m-d) - tl E R n h.hS.hw d else 0) := by
      split
      · exact sub_nonneg.2 (h.t3 d h1 h2)
      · exact le_rfl
    by_cases h7 : m < d + J₂
    · rw [if_pos h7]
      have h8 : (0:ℝ) ≤ if d < D₀ then 1 else 0 := by split <;> norm_num
      linarith only [h3, h4, h5, h6, h8, hi, th0]
    by_cases h8 : d < D₀
    · rw [if_pos h8, if_neg h7]
      linarith only [h3, h4, h5, h6, hi, th0]
    rw [if_neg h7, if_neg h8, if_pos (not_lt.1 h7), new_eq]
    split
    next h9 =>
      have := h.lowS (d:=d) (by omega) (by omega) h9
      linarith only [this, h5]
    next h9 =>
      have := h.lowB (d:=d) (by omega) (by omega)
      linarith only [this]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_left ?_ _
  have hJ : (J:ℝ) ≤ k := by exact_mod_cast hk
  have hρ := h.rho
  have c1 : ∑ _d ∈ D, (E.th + 1/m) ≤ (k+1)*(E.th + 1/m) := by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg th0 hi)
    have h1 : D ⊆ Icc (m-k) m := fun d hd => by
      rw [hD] at hd
      obtain ⟨h1, h2⟩ := mem_filter.1 hd
      have := mem_Icc.1 h1
      exact mem_Icc.2 (by omega)
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    exact_mod_cast h2.trans (by omega : m + 1 - (m-k) ≤ k + 1)
  have c2 : ∑ d ∈ D, S.lost E h.hS.hw d/m ≤ 25*(4*S.s+4) := by
    rw [← sum_div, div_le_iff₀ hm]
    refine (Slab.lost_sum h.hS.hw D).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.mo) (by positivity)
  have c3 := h.lam0 D hsub
  have c4 : ∑ d ∈ D, (if m < d + J₂ then (1:ℝ) else 0) ≤ J₂ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h1 : D.filter (fun d => m < d + J₂) ⊆ Ioc (m-J₂) m := fun d hd => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hd
      have := mem_Icc.1 (hsub h1)
      exact mem_Ioc.2 (by omega)
    have h2 := card_le_card h1
    rw [Nat.card_Ioc] at h2
    exact_mod_cast h2.trans (by omega)
  have c5 : ∑ d ∈ D, (if d < D₀ then (1:ℝ) else 0) ≤ ρ₁/32*k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    by_cases h1 : m < k + D₀
    · have h2 : D.filter (fun d => d < D₀) ⊆ range D₀ := fun d hd => mem_range.2 (mem_filter.1 hd).2
      have h3 := card_le_card h2
      rw [card_range] at h3
      have h4 : ((D.filter fun d => d < D₀).card : ℝ) ≤ D₀ := by exact_mod_cast h3
      have h5 := h.a4''
      rw [← hD₀] at h5
      have h6 := h.dm
      have h7 : m ≤ 2*k := by rw [← hD₀] at h6; omega
      have h8 : (m:ℝ) ≤ 2*k := by exact_mod_cast h7
      have h9 := mul_le_mul_of_nonneg_left h8 (by linarith only [hρ] : 0 ≤ ρ₁/64)
      linarith only [h4, h5, h9]
    · have h2 : D.filter (fun d => d < D₀) = ∅ := by
        refine eq_empty_of_forall_not_mem fun d hd => ?_
        obtain ⟨h2, h3⟩ := mem_filter.1 hd
        rw [hD] at h2
        have := (mem_filter.1 h2).2
        omega
      rw [h2, card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith only [hρ]) hk0
  simp only [sum_add_distrib] at c1 ⊢
  have a4 := h.a4
  have a4' := mul_le_mul_of_nonneg_left h.a4' (Nat.cast_nonneg (α:=ℝ) k)
  have h1 := mul_le_mul_of_nonneg_left hJ (by linarith only [hρ] : 0 ≤ ρ₁/32)
  linarith only [c1, c2, c3, c4, c5, a4, a4', h1, mul_nonneg hρ (Nat.cast_nonneg (α:=ℝ) k)]

/-- **The longest lengths.** -/
theorem top (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) :
    ((((Icc 1 m).filter fun d => m < d + J) \ lengths E.G E.Y₀ E.f₀).card : ℝ) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m < d + J), (E.all S R w).LD h.hS.hw (E.all S R w).new d + η/2*m := by
  have hm := h.m0
  have hi : (0:ℝ) ≤ 1/m := by positivity
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  have j1 := h.j1
  have j3 := h.j3
  have j4 := h.j4
  have hD : S.b ≤ 2^(S.l+2)*S.b := Nat.le_mul_of_pos_left _ (by positivity)
  have dm := h.dm
  let A₂ := (Icc 1 m).filter fun d => m < d + J ∧ d + J₂ ≤ m
  have h1 : ((Icc 1 m).filter fun d => m < d + J) \ lengths E.G E.Y₀ E.f₀ ⊆ A₂ ∪ Ioc (m-J₂) (m-Jc) := fun d hd => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hd
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 := mem_Icc.1 h3
    have h6 : d + Jc ≤ m := not_lt.1 fun h6 => h2 (h.cov₀ d h5.1 h5.2 h6)
    by_cases h7 : d + J₂ ≤ m
    · exact mem_union_left _ (mem_filter.2 ⟨h3, h4, h7⟩)
    · exact mem_union_right _ (mem_Ioc.2 (by omega))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at h2
  have h3 : (((((Icc 1 m).filter fun d => m < d + J) \ lengths E.G E.Y₀ E.f₀).card : ℕ) : ℝ) ≤ A₂.card + (J₂ - Jc) := by
    have : ((((Icc 1 m).filter fun d => m < d + J) \ lengths E.G E.Y₀ E.f₀).card : ℕ) + Jc ≤ A₂.card + J₂ := by omega
    have : ((((((Icc 1 m).filter fun d => m < d + J) \ lengths E.G E.Y₀ E.f₀).card : ℕ) : ℝ) + Jc) ≤ A₂.card + J₂ := by
      exact_mod_cast this
    linarith only [this]
  have h4 : (A₂.card : ℝ) ≤ ∑ d ∈ A₂, ((E.all S R w).LD h.hS.hw (E.all S R w).new d + ((E.th + 1/m) +
      (if d + J₂ ≤ m then endp E S J τ (m-d) - tl E R n h.hS.hw d else 0))) := by
    rw [card_eq_sum_ones]; push_cast
    refine sum_le_sum fun d hd => ?_
    obtain ⟨h5, h6, h7⟩ := mem_filter.1 hd
    have := h.lowS (d:=d) (by omega) h7 h6
    rw [if_pos h7, new_eq]
    linarith only [this]
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h4
  have h5 := h.lam0 A₂ (filter_subset _ _)
  have h6 : (A₂.card : ℝ) ≤ J := by
    have h7 : A₂ ⊆ Ioc (m-J) m := fun d hd => by
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hd
      have := mem_Icc.1 h5
      exact mem_Ioc.2 (by omega)
    have h8 := card_le_card h7
    rw [Nat.card_Ioc] at h8
    exact_mod_cast h8.trans (by omega)
  have h7 : ∑ d ∈ A₂, (E.all S R w).LD h.hS.hw (E.all S R w).new d ≤
      ∑ d ∈ (Icc 1 m).filter (fun d => m < d + J), (E.all S R w).LD h.hS.hw (E.all S R w).new d := by
    refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => Fam.LD_nn _ h.fit.nn _ _
    obtain ⟨h5, h6, h7⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨h5, h6⟩
  have h8 := mul_le_mul_of_nonneg_right h6 (add_nonneg th0 hi)
  have a5 := h.a5
  linarith only [h3, h4, h5, h7, h8, a5]

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem lA (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) (x : ℕ) :
    (E.all S R w).LV (fun v => v ∈ E.PI) x ≤ E.C.q := by
  unfold Env.all
  rw [join_LV, Tiles.LV_zero fun c v => (h.hR.sub c v).2.2, add_zero]
  refine (h.hS.LV_PI x).trans ?_
  rw [div_le_iff₀ h.m0]
  exact h.pi2

omit [DecidableEq Kx] [DecidableEq Cx] in
theorem lN (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {x : ℕ} (hx : x ≤ m) :
    (E.all S R w).LV (fun v => v ∉ E.PI) x + E.th ≤ 1 - 2*E.C.q := by
  have hm := h.m0
  have hc : 0 ≤ (1 - 2*E.C.q - b₂)*m := (sum_nonneg fun k _ => Nat.cast_nonneg _).trans h.no
  have h1 := h.hS.LV_le (Q:=fun v => v ∉ E.PI) (fun _ hv => hv) hx hc fun h2 h3 =>
    le_trans (le_of_eq (sum_congr rfl fun k _ => by congr)) ((sum_le_sum fun k _ => h.hS.cv_sum k h2 h3).trans h.no)
  rw [mul_div_cancel_right₀ _ hm.ne'] at h1
  have h2 := h.t1 x hx
  unfold Env.all
  rw [join_LV]
  have P0 := prof_nn S.b S.l (min x (m-x))
  have P1 := prof_le_one S.b S.l (min x (m-x))
  obtain ⟨a1, a2⟩ := h.a0
  have a0 : (0:ℝ) ≤ 3/S.l := by positivity
  have q0 := E.C.q0
  have hc' : 0 ≤ 1 - 2*E.C.q - b₂ := le_of_mul_le_mul_right (by rwa [zero_mul]) hm
  have th0 : 0 ≤ E.th := mul_nonneg (by positivity) E.C.th0.le
  generalize prof S.b S.l (min x (m-x)) = P at *
  generalize (3:ℝ)/S.l = a at *
  have g1 := mul_le_of_le_one_right a0 (by linarith only [a0, a1, th0, q0] : 1 - 2*E.C.q - b₂ ≤ 1)
  have g2 := mul_nonneg P0 (sub_nonneg.2 a1)
  have g3 := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 a2)
  nlinarith only [h1, h2, g1, g2, g3]

theorem lT (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) :
    ∃ M : Fin H → ℕ → ℝ, (∀ j x, (E.all S R w).LQ j x + E.C.θ ≤ M j (x/E.C.B)) ∧
      ∀ b, ∑ j, M j b ≤ (1 - 2*E.C.q)*(1 - 2*E.C.q - E.C.q*(τ + K*τ^2)) := by
  have hm := h.m0
  have q0 := E.C.q0
  have q8 := h.q8
  have hw : (0:ℝ) < w := by exact_mod_cast h.hS.hw
  have hl : (0:ℝ) < S.l := by exact_mod_cast h.hS.l0
  have hb : 0 < S.b := by have := h.hS.c₂; omega
  have he0 : 0 ≤ e := (abs_nonneg _).trans (h.hS.sl₁.bound 0 (Nat.zero_le _))
  obtain ⟨tq, t0, t1, t2⟩ := h.t2
  let N (j : Fin H) : ℝ := ∑ k, (((S.Z k).filter fun v => v ∉ E.PI ∧ E.ct v = some j).card : ℝ)
  have N0 (j) : 0 ≤ N j := sum_nonneg fun k _ => Nat.cast_nonneg _
  have hu : 0 ≤ 1 + e + 2/(w:ℝ) := by positivity
  let P (b : ℕ) : ℝ := prof S.b S.l (min (b*E.C.B) (m - b*E.C.B))
  have P0 (b) : 0 ≤ P b := prof_nn _ _ _
  have P1 (b) : P b ≤ 1 := prof_le_one _ _ _
  have hθ := E.C.th0
  have i1 : (0:ℝ) ≤ 1/S.l := by positivity
  have i3 : (3:ℝ)/S.l = 3*(1/S.l) := by ring
  refine ⟨fun j b => (P b + 4*(1/S.l))*((1 + e + 2/w)*N j/m) + tq j*(1 - P b + 1/S.l) + E.C.θ, fun j x => ?_, fun b => ?_⟩
  · refine add_le_add_right ?_ _
    have g0 : 0 ≤ (1 + e + 2/w)*N j/m := div_nonneg (mul_nonneg hu (N0 j)) hm.le
    by_cases hx : x ≤ m
    · have h1 := h.hS.LV_le (Q:=fun v => v ∉ E.PI ∧ E.ct v = some j) (fun _ hv => hv.1) hx (mul_nonneg hu (N0 j))
        fun h2 h3 => by
          rw [mul_sum]
          refine sum_le_sum fun k _ => (sum_le_sum fun v _ => h.hS.cv_one h.hwn v h2 h3).trans (le_of_eq ?_)
          rw [sum_const, nsmul_eq_mul, mul_comm]
          congr
      have h2 := t2 j x hx
      show (E.all S R w).LV (fun v => v ∉ E.PI ∧ E.ct v = some j) x ≤ _
      unfold Env.all
      rw [join_LV]
      have hB := E.C.B0
      have hBb := h.bB
      have hx1 := Nat.div_add_mod x E.C.B
      have hx2 := Nat.mod_lt x hB
      rw [mul_comm] at hx1
      have c1 : prof S.b S.l (min x (m-x)) ≤ P (x/E.C.B) + 1/S.l := by
        have := prof_close h.hS.l0 hb (t:=min (x/E.C.B*E.C.B) (m - x/E.C.B*E.C.B)) (t':=min x (m-x)) 0
          (by rw [pow_zero, one_mul]; omega)
        simpa using this
      have c2 : P (x/E.C.B) ≤ prof S.b S.l (min x (m-x)) + 1/S.l := by
        have := prof_close h.hS.l0 hb (t':=min (x/E.C.B*E.C.B) (m - x/E.C.B*E.C.B)) (t:=min x (m-x)) 0
          (by rw [pow_zero, one_mul]; omega)
        simpa using this
      rw [i3] at h1
      have g1 := mul_le_mul_of_nonneg_right c1 g0
      have g2 := mul_le_mul_of_nonneg_left c2 (t0 j)
      nlinarith only [h1, h2, g1, g2]
    · have h1 : (E.all S R w).LQ j x = 0 := Fam.LV_big h.fit _ (by omega)
      rw [h1]
      have g1 := P0 (x/E.C.B)
      have g2 := P1 (x/E.C.B)
      exact add_nonneg (mul_nonneg (by linarith only [g1, i1]) g0) (mul_nonneg (t0 j) (by linarith only [g2, i1]))
  · have hN : ∑ j, N j ≤ (1 - 5*E.C.q)*m := h.nl
    have h1 : ∑ j, ((P b + 4*(1/S.l))*((1 + e + 2/w)*N j/m) + tq j*(1 - P b + 1/S.l) + E.C.θ) =
        (P b + 4*(1/S.l))*((1 + e + 2/w)*((∑ j, N j)/m)) + (∑ j, tq j)*(1 - P b + 1/S.l) + H*E.C.θ := by
      have g : ∑ j, (1 + e + 2/w)*N j/m = (1 + e + 2/w)*((∑ j, N j)/m) := by
        rw [← sum_div, ← mul_sum, mul_div_assoc]
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, g, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1]
    have h2 : (∑ j, N j)/m ≤ 1 - 5*E.C.q := by rw [div_le_iff₀ hm]; exact hN
    have h3 := P0 b
    have h4 := P1 b
    generalize P b = p at *
    have aT := h.aT
    have e14 : (14:ℝ)/S.l = 14*(1/S.l) := by ring
    have e4 : (4:ℝ)/w = 2*(2/w) := by ring
    rw [e14, e4] at aT
    have i2 : (0:ℝ) ≤ 2/w := by positivity
    have hH : 0 ≤ H*E.C.θ := mul_nonneg (Nat.cast_nonneg _) hθ.le
    generalize (1:ℝ)/S.l = a at *
    generalize (2:ℝ)/w = u at *
    generalize (∑ j, N j)/m = Y at *
    have s0 : 0 ≤ 1 - 5*E.C.q := by linarith only [q8]
    have g1 : (p + 4*a)*((1 + e + u)*Y) ≤ (p + 4*a)*((1 + e + u)*(1 - 5*E.C.q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu) (by linarith only [h3, i1])
    have g2 := mul_le_mul_of_nonneg_right t1 (by linarith only [h4, i1] : 0 ≤ 1 - p + a)
    have hv : e + u ≤ 1 := by linarith only [aT, i1, hH, q8, he0, i2]
    have g3 : (p + 4*a)*(e + u) ≤ (e + u) + 4*a := by
      have g4 := mul_le_of_le_one_left (add_nonneg he0 i2) h4
      have g5 := mul_le_of_le_one_right (by linarith only [i1] : 0 ≤ 4*a) hv
      linarith only [g4, g5]
    have g6 : ((p + 4*a)*(1 + e + u) + (1 - p + a))*(1 - 5*E.C.q) ≤ (1 + (e + u) + 9*a)*(1 - 5*E.C.q) :=
      mul_le_mul_of_nonneg_right (by linarith only [g3]) s0
    have g7 : ((e + u) + 9*a)*(1 - 5*E.C.q) ≤ (e + u) + 9*a :=
      mul_le_of_le_one_right (by linarith only [he0, i2, i1]) (by linarith only [q0])
    have g8 := mul_le_mul_of_nonneg_left h.τ1 (mul_nonneg q0.le (by linarith only [q8] : 0 ≤ 1 - 2*E.C.q))
    nlinarith only [g1, g2, g6, g7, g8, aT, i1, he0, i2, hH, q0, mul_nonneg q0.le q0.le]

/-- **A layout satisfies all conditions on loads.** -/
theorem sums (h : Layout E S R w L r A J₀ Jc s₀ hm J J₂ e ε₁ ε₂ τ K ρ₁ η κ lam b₂) {Rr : Finset (Fin (m+1))}
    {nb : Fin (m+1) → Fin (m+1)} {γ : ℝ}
    (rep : ∀ d, d ≤ m → m < d + J → d ∉ lengths E.G E.Y₀ E.f₀ → γ*m ≤ ((Rr.filter fun r =>
      ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ E.Y₀.image E.f₀ ∧ distLabel x (E.f₀ r) = d).card : ℝ))
    (ord : ∀ T : Finset ((Kx × Bool) ⊕ (Cx × Tx)), Set.InjOn (E.all S R w).κ ↑T → ∀ Q ⊆ Rr,
      ∀ v ∈ E.Λᶜ \ (E.Y₀ ∪ T.biUnion (E.all S R w).Z ∪ Q.image nb),
      (previous E.G (E.Y₀ ∪ T.biUnion (E.all S R w).Z ∪ Q.image nb) v).card ≤ 2)
    (parity : (∃ v ∈ E.Λᶜ, Even (E.G.degree v) ∧ v ∉ E.Y₀ ∧ (∀ i, v ∉ (E.all S R w).Z i) ∧ v ∉ Rr.image nb) ∨
      ((∀ v ∈ E.Λᶜ, Even (E.G.degree v) → v ∈ E.Y₀) ∧
        (∑ v ∈ E.Λᶜ.filter (fun v => Even (E.G.degree v)), (E.f₀ v).val) % 2 = 0)) :
    (E.all S R w).Sums h.hS.hw J Rr nb τ K ρ₁ η γ where
  tot := h.tot
  lA x _ := h.lA x
  lN x _ := h.lN (Nat.lt_succ_iff.1 x.isLt)
  lT := h.lT
  up _ hd hdm := h.up hd hdm
  lI := h.lI
  start := h.y0
  leaves := h.la
  free := h.free
  anch := h.anch
  len _ hk hkm := h.len hk hkm
  top := h.top
  rep := rep
  ord := ord
  parity := parity

end Layout
end LargeTrees.Place

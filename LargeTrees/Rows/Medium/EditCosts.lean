import LargeTrees.Rows.Jobs

/-!
# Cost of edits when parents are repeated

The rows through a label or a length are counted by copies. `cost_lb`, `cost_ln`: the rows that meet an edited number, a coincidence or a
rejected copy have small weight if at every depth few copies lead to edited numbers.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C : Type} [Fintype C] {m J : ℕ} {u : C → Fin (m+1)} {q τ Z ρ ν ξ O : ℝ} {pd : ℕ → ℝ}

/-- Numbers of the row of a position and a label. -/
def nr (a x : Fin (m+1)) : Nm m × Nm m × Nm m := ((0, a), (1, x), (2, dst x a))

theorem nr_row (a x : Fin (m+1)) : (num m).IsRow (nr a x).1 (nr a x).2.1 (nr a x).2.2 := ⟨rfl, rfl, rfl, rfl⟩

theorem row_nr {e : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2) : e = nr e.1.2 e.2.1.2 := row_eq h (nr_row _ _) rfl rfl

theorem wt_nr (a x : Fin (m+1)) : wt m J q τ Z pd (nr a x) = if Adm m J a.val x.val then un m q τ Z pd a.val x.val + no m J q τ Z pd a.val x.val else 0 := by
  unfold wt lift
  by_cases h : Adm m J a.val x.val
  · rw [if_pos h]; exact if_pos ⟨nr_row a x, h⟩
  · rw [if_neg h]; exact if_neg fun h1 => h h1.2

/-- Noisy rows of comparable depth, few at every depth. -/
theorem Cfg.noise_count (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) {ι : Type} {S : Finset ι} {a y : ι → ℕ} (ha : ∀ i ∈ S, Adm m J (a i) (y i))
    (hn : ∀ i ∈ S, no m J q τ Z pd (a i) (y i) ≠ 0) (hc : ∀ i ∈ S, ∀ j ∈ S, m - gap (a i) (y i) ≤ 2 * (m - gap (a j) (y j)))
    (hS : ∀ k, J ≤ k → k ≤ m → (∀ i ∈ S, m - gap (a i) (y i) ≤ k) → (S.card : ℝ) ≤ ρ * k) :
    ∑ i ∈ S, no m J q τ Z pd (a i) (y i) ≤ 2*ρ*(2/(q^2*τ^3)) := by
  have h0 := h.q0
  have ht := h.t0
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; positivity
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image S (fun i => m - gap (a i) (y i)) hne
  have hJ : J ≤ m - gap (a i₀) (y i₀) := by have := (ha i₀ hi₀).2.2.2; omega
  have hH0 := (h.no_bd (ha i₀ hi₀) (hn i₀ hi₀)).2
  obtain ⟨H, hH⟩ : ∃ H, H = m - gap (a i₀) (y i₀) := ⟨_, rfl⟩
  rw [← hH] at hJ hH0 hmax
  have h2 := hS H hJ (by omega) hmax
  have h3 (i) (hi : i ∈ S) : no m J q τ Z pd (a i) (y i) ≤ 2/(q^2*τ^3)*2/H := by
    obtain ⟨h4, h5⟩ := h.no_bd (ha i hi) (hn i hi)
    refine h4.trans ?_
    have h6 : (H:ℝ) ≤ 2*(m - gap (a i) (y i) : ℕ) := by rw [hH]; exact_mod_cast hc _ hi₀ _ hi
    rw [div_le_div_iff₀ h5 hH0, mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  refine (sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- **Weight of bad rows**, over any family of rows. -/
theorem Cfg.cost_gen (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hJ : ξ*m ≤ J) {ι : Type} [Fintype ι] {a x : ι → Fin (m+1)} {P Q R : ι → Prop}
    {n₁ n₂ n₃ : ℝ} (h1 : ((univ.filter fun i => P i ∧ Adm m J (a i).val (x i).val).card : ℝ) ≤ n₁)
    (h2 : ((univ.filter fun i => Q i ∧ Adm m J (a i).val (x i).val).card : ℝ) ≤ n₂) (h3 : ((univ.filter R).card : ℝ) ≤ n₃)
    (hc : ∀ i j, P i → P j → no m J q τ Z pd (a i).val (x i).val ≠ 0 → no m J q τ Z pd (a j).val (x j).val ≠ 0 → Adm m J (a i).val (x i).val →
      Adm m J (a j).val (x j).val → ((a i).val < (x i).val ↔ (a j).val < (x j).val) → m - gap (a i).val (x i).val ≤ 2 * (m - gap (a j).val (x j).val))
    (hS : ∀ (o : Prop) (k : ℕ), J ≤ k → k ≤ m → ((univ.filter fun i => P i ∧ m - gap (a i).val (x i).val ≤ k ∧ ((a i).val < (x i).val ↔ o)).card : ℝ) ≤ ρ * k) :
    ∑ i, (if P i ∨ Q i ∨ R i then wt m J q τ Z pd (nr (a i) (x i)) else 0) ≤
      n₁ * (2/q^2/m) + 4*ρ*(2/(q^2*τ^3)) + (n₂ + n₃) * ((2/q^2 + 2/(q^2*τ^3*ξ))/m) := by
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  set b := (2/q^2 + 2/(q^2*τ^3*ξ))/m with hb
  have hb0 : 0 ≤ b := by positivity
  have hw (e) := h.wt_bd hξ hJ e
  let f (i : ι) : ℝ := un m q τ Z pd (a i).val (x i).val
  let g (i : ι) : ℝ := no m J q τ Z pd (a i).val (x i).val
  let S₁ := univ.filter fun i => P i ∧ Adm m J (a i).val (x i).val
  let S₂ := univ.filter fun i => Q i ∧ Adm m J (a i).val (x i).val
  let S₃ := univ.filter R
  have hfg (i) (hi : i ∈ S₁) : 0 ≤ f i ∧ 0 ≤ g i := by
    have h4 := (mem_filter.1 hi).2.2
    exact ⟨(by positivity : 0 ≤ τ/(4*q^2)/m).trans (h.un_bd h4).1, h.no_nn h4⟩
  have key (i) : (if P i ∨ Q i ∨ R i then wt m J q τ Z pd (nr (a i) (x i)) else 0) ≤
      (if i ∈ S₁ then f i + g i else 0) + (if i ∈ S₂ then b else 0) + if i ∈ S₃ then b else 0 := by
    have n1 : 0 ≤ if i ∈ S₁ then f i + g i else 0 := by
      split
      · next h4 => exact add_nonneg (hfg i h4).1 (hfg i h4).2
      · exact le_rfl
    have n2 : 0 ≤ if i ∈ S₂ then b else 0 := by split; exacts [hb0, le_rfl]
    have n3 : 0 ≤ if i ∈ S₃ then b else 0 := by split; exacts [hb0, le_rfl]
    by_cases ha : Adm m J (a i).val (x i).val
    · split
      · next h4 =>
          rcases h4 with h4 | h4 | h4
          · rw [if_pos (show i ∈ S₁ from mem_filter.2 ⟨mem_univ _, h4, ha⟩), wt_nr, if_pos ha]; linarith only [n2, n3]
          · rw [if_pos (show i ∈ S₂ from mem_filter.2 ⟨mem_univ _, h4, ha⟩)]; linarith only [n1, n3, (hw (nr (a i) (x i))).2]
          · rw [if_pos (show i ∈ S₃ from mem_filter.2 ⟨mem_univ _, h4⟩)]; linarith only [n1, n2, (hw (nr (a i) (x i))).2]
      · linarith only [n1, n2, n3]
    · rw [wt_nr, if_neg ha, ite_self]; linarith only [n1, n2, n3]
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, univ_inter, sum_add_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have c1 : ∑ i ∈ S₁, f i ≤ n₁ * (2/q^2/m) := by
    refine (sum_le_card_nsmul _ _ (2/q^2/m) fun i hi => (h.un_bd (mem_filter.1 hi).2.2).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have c2 (o : Prop) : ∑ i ∈ (S₁.filter fun i => g i ≠ 0).filter (fun i => (a i).val < (x i).val ↔ o), g i ≤ 2*ρ*(2/(q^2*τ^3)) := by
    have hmem {i} (hi : i ∈ (S₁.filter fun i => g i ≠ 0).filter (fun i => (a i).val < (x i).val ↔ o)) :
        (P i ∧ Adm m J (a i).val (x i).val) ∧ g i ≠ 0 ∧ ((a i).val < (x i).val ↔ o) :=
      ⟨(mem_filter.1 (mem_filter.1 (mem_filter.1 hi).1).1).2, (mem_filter.1 (mem_filter.1 hi).1).2, (mem_filter.1 hi).2⟩
    refine h.noise_count hρ (a:=fun i => (a i).val) (y:=fun i => (x i).val) (fun i hi => (hmem hi).1.2) (fun i hi => (hmem hi).2.1)
      (fun i hi j hj => ?_) fun k hk hk' hall => ?_
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hmem hi
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hmem hj
      exact hc i j a1 b1 a3 b3 a2 b2 (a4.trans b4.symm)
    · refine le_trans (Nat.cast_le.2 (card_le_card fun i hi => ?_)) (hS o k hk hk')
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hmem hi
      exact mem_filter.2 ⟨mem_univ _, a1, hall i hi, a4⟩
  have c3 : ∑ i ∈ S₁, g i ≤ 4*ρ*(2/(q^2*τ^3)) := by
    rw [← sum_filter_ne_zero, ← sum_filter_add_sum_filter_not (S₁.filter fun i => g i ≠ 0) fun i => (a i).val < (x i).val]
    have d1 := c2 True
    have d2 := c2 False
    simp only [iff_true, iff_false] at d1 d2
    linarith only [d1, d2]
  have c4 := mul_le_mul_of_nonneg_right h2 hb0
  have c5 := mul_le_mul_of_nonneg_right h3 hb0
  linarith only [c1, c3, c4, c5]

/-- Total cost. -/
def kq (q τ ρ ν ξ O : ℝ) (m : ℕ) : ℝ := 4*ρ/q^2 + 4*ρ*(2/(q^2*τ^3)) + (2*O/m + 2*ν) * (2/q^2 + 2/(q^2*τ^3*ξ))

/-- Coincidences among the rows of a label. -/
theorem nc_lb (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) (y : Fin (m+1)) :
    ((univ.filter fun c => ¬ nc (nr (u c) y) ∧ Adm m J (u c).val y.val).card : ℝ) ≤ 2*O := by
  let y₁ : Fin (m+1) := ⟨y.val/2, by omega⟩
  let y₂ : Fin (m+1) := ⟨min (2*y.val) m, by omega⟩
  have h1 : (univ.filter fun c => ¬ nc (nr (u c) y) ∧ Adm m J (u c).val y.val) ⊆ (univ.filter fun c => u c = y₁) ∪ univ.filter fun c => u c = y₂ := by
    intro c hc
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hc
    have h4 : ¬ ((((u c).val : ℤ) - y.val).natAbs ≠ (u c).val ∧ (((u c).val : ℤ) - y.val).natAbs ≠ y.val) := h2
    have h5 := h3.1
    have h6 := h3.2.1
    have h7 := (u c).2
    by_cases h8 : u c = y₁
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h8⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩)
      have h9 : (u c).val ≠ y.val/2 := fun h => h8 (Fin.ext h)
      show (u c).val = min (2*y.val) m
      omega
  have h2 : ((univ.filter fun c => ¬ nc (nr (u c) y) ∧ Adm m J (u c).val y.val).card : ℝ) ≤ (univ.filter fun c => u c = y₁).card + (univ.filter fun c => u c = y₂).card := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  linarith only [h2, hO y₁, hO y₂]

variable {Uc : C → Prop}

/-- **Bad rows of a label.** -/
theorem Cfg.cost_lb (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) (hξ : 0 < ξ) (hJ : ξ*m ≤ J)
    (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) (hU : ((univ.filter Uc).card : ℝ) ≤ ν * m) {V : Finset (Nm m)} {y : Fin (m+1)}
    (hV : ∀ k, J ≤ k → k ≤ m → ((univ.filter fun c => ((2 : Fin 3), dst y (u c)) ∈ V ∧ m - (dst y (u c)).val ≤ k).card : ℝ) ≤ ρ * k) :
    ∑ c, (if ((2 : Fin 3), dst y (u c)) ∈ V ∨ ¬ nc (nr (u c) y) ∨ Uc c then wt m J q τ Z pd (nr (u c) y) else 0) ≤ kq q τ ρ ν ξ O m := by
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  obtain ⟨P, hP⟩ : ∃ P : C → Prop, ∀ c, P c ↔ ((2 : Fin 3), dst y (u c)) ∈ V := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : C → Prop, ∀ c, Q c ↔ ¬ nc (nr (u c) y) := ⟨_, fun _ => Iff.rfl⟩
  refine (sum_le_sum fun c _ => le_of_eq (if_congr (by rw [hP, hQ]) rfl rfl)).trans ((h.cost_gen hρ hξ hJ (a:=u) (x:=fun _ => y) (P:=P) (Q:=Q) (R:=Uc)
    (n₁:=ρ*m) (n₂:=2*O) ?_ ?_ hU ?_ ?_).trans ?_)
  · refine le_trans (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (hV m h.Jm le_rfl)
    exact mem_filter.2 ⟨mem_univ _, (hP c).1 (mem_filter.1 hc).2.1, Nat.sub_le _ _⟩
  · refine le_trans (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (nc_lb (J:=J) hO y)
    exact mem_filter.2 ⟨mem_univ _, (hQ c).1 (mem_filter.1 hc).2.1, (mem_filter.1 hc).2.2⟩
  · intro c c' _ _ n1 n2 a1 a2 ho
    obtain ⟨p1, p2, -, p3, -⟩ := pn_nat h.law h.m1 (fun hp => n1 (by unfold no; rw [hp]; simp) : pn (τ^3) m J (u c).val y.val ≠ 0)
    obtain ⟨p1', p2', -, p3', -⟩ := pn_nat h.law h.m1 (fun hp => n2 (by unfold no; rw [hp]; simp) : pn (τ^3) m J (u c').val y.val ≠ 0)
    have l1 := (u c).2
    have l2 := (u c').2
    have l3 := y.2
    beta_reduce at ho ⊢
    unfold gap at p1 p2 p3 p1' p2' p3' ⊢
    by_cases h2 : (u c).val < y.val
    · have h3 := ho.1 h2
      omega
    · have h3 := fun h => h2 (ho.2 h)
      omega
  · intro o k hk hk'
    refine le_trans (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (hV k hk hk')
    obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨mem_univ _, (hP c).1 h1, h2⟩
  · unfold kq
    have e1 : ρ*m * (2/q^2/m) = 2*ρ/q^2 := by field_simp; ring
    have e0 : (2*O + ν*m)/m = 2*O/m + ν := by rw [add_div, mul_div_cancel_right₀ _ hm.ne']
    have e2 (X : ℝ) : (2*O + ν*m) * (X/m) = (2*O/m + ν) * X := by rw [← e0]; ring
    have e3 : (2*O/m + ν) * (2/q^2 + 2/(q^2*τ^3*ξ)) ≤ (2*O/m + 2*ν) * (2/q^2 + 2/(q^2*τ^3*ξ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hν]) (by positivity)
    have e4 : 2*ρ/q^2 ≤ 4*ρ/q^2 := div_le_div_of_nonneg_right (by linarith only [hρ]) (by positivity)
    rw [e1, e2]
    linarith only [e3, e4]

theorem dst_cases {x a d : Fin (m+1)} (h : dst x a = d) : (a.val < x.val ∧ a.val + d.val ≤ m ∧ x = pl a d) ∨ (¬ a.val < x.val ∧ d.val ≤ a.val ∧ x = mi a d) := by
  have h1 : ((a.val : ℤ) - x.val).natAbs = d.val := congrArg Fin.val h
  have h2 := x.2
  by_cases h3 : a.val < x.val
  · exact .inl ⟨h3, by omega, Fin.ext (by simp only [pl]; omega)⟩
  · exact .inr ⟨h3, by omega, Fin.ext (by simp only [mi]; omega)⟩

theorem cls_len {V : Finset (Nm m)} {d : Fin (m+1)} (h1 : ((univ.filter fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ))
    (h2 : ((univ.filter fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ)) (o : Prop) : ((univ.filter fun z : C × Fin (m+1) => (dst z.2 (u z.1) = d ∧ ((1 : Fin 3), z.2) ∈ V) ∧ ((u z.1).val < z.2.val ↔ o)).card : ℝ) ≤
    ρ * (m - d.val : ℕ) := by
  by_cases ho : o
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.fst (fun z hz => ?_) fun z hz z' hz' he => ?_)) h1
    · obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 (mem_coe.1 hz)
      rcases dst_cases a1 with ⟨b1, b2, b3⟩ | ⟨b1, -⟩
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, b2, by rw [← b3]; exact a2⟩)
      · exact absurd (a3.2 ho) b1
    · obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨-, ⟨a1', a2'⟩, a3'⟩ := mem_filter.1 (mem_coe.1 hz')
      rcases dst_cases a1 with ⟨b1, b2, b3⟩ | ⟨b1, -⟩
      · rcases dst_cases a1' with ⟨b1', b2', b3'⟩ | ⟨b1', -⟩
        · exact Prod.ext he (by rw [b3, b3', he])
        · exact absurd (a3'.2 ho) b1'
      · exact absurd (a3.2 ho) b1
  · refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.fst (fun z hz => ?_) fun z hz z' hz' he => ?_)) h2
    · obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 (mem_coe.1 hz)
      rcases dst_cases a1 with ⟨b1, -⟩ | ⟨b1, b2, b3⟩
      · exact absurd (a3.1 b1) ho
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, b2, by rw [← b3]; exact a2⟩)
    · obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨-, ⟨a1', a2'⟩, a3'⟩ := mem_filter.1 (mem_coe.1 hz')
      rcases dst_cases a1 with ⟨b1, -⟩ | ⟨b1, b2, b3⟩
      · exact absurd (a3.1 b1) ho
      · rcases dst_cases a1' with ⟨b1', -⟩ | ⟨b1', b2', b3'⟩
        · exact absurd (a3'.1 b1') ho
        · exact Prod.ext he (by rw [b3, b3', he])

theorem rej_ln (hU : ((univ.filter Uc).card : ℝ) ≤ ν * m) (d : Fin (m+1)) : ((univ.filter fun z : C × Fin (m+1) => dst z.2 (u z.1) = d ∧ Uc z.1).card : ℝ) ≤ 2 * (ν * m) := by
  have h3 : (univ.filter fun z : C × Fin (m+1) => dst z.2 (u z.1) = d ∧ Uc z.1).card ≤ 2 * (univ.filter Uc).card := by
    refine card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.2⟩) 2 fun c _ => ?_
    refine (card_le_card_of_injOn (t:=({pl (u c) d, mi (u c) d} : Finset (Fin (m+1)))) Prod.snd (fun z hz => ?_) fun z hz z' hz' he => ?_).trans card_le_two
    · obtain ⟨a1, rfl⟩ := mem_filter.1 (mem_coe.1 hz)
      rcases dst_cases (mem_filter.1 a1).2.1 with ⟨-, -, b3⟩ | ⟨-, -, b3⟩ <;> simp [b3]
    · exact Prod.ext ((mem_filter.1 (mem_coe.1 hz)).2.trans (mem_filter.1 (mem_coe.1 hz')).2.symm) he
  have h4 : ((univ.filter fun z : C × Fin (m+1) => dst z.2 (u z.1) = d ∧ Uc z.1).card : ℝ) ≤ 2 * ((univ.filter Uc).card : ℝ) := by exact_mod_cast h3
  linarith only [h4, hU]

theorem nc_ln (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) (d : Fin (m+1)) : ((univ.filter fun z : C × Fin (m+1) => (dst z.2 (u z.1) = d ∧ ¬ nc (nr (u z.1) z.2)) ∧ Adm m J (u z.1).val z.2.val).card : ℝ) ≤ 2*O := by
  let d₂ : Fin (m+1) := ⟨min (2*d.val) m, by omega⟩
  have h3 : (univ.filter fun z : C × Fin (m+1) => (dst z.2 (u z.1) = d ∧ ¬ nc (nr (u z.1) z.2)) ∧ Adm m J (u z.1).val z.2.val) ⊆
      ((univ.filter fun c => u c = d).image fun c => (c, d₂)) ∪ (univ.filter fun c => u c = d₂).image fun c => (c, d) := by
    rintro ⟨c, x⟩ hz
    obtain ⟨-, ⟨a1, a2⟩, a3⟩ := mem_filter.1 hz
    have h4 : ¬ ((((u c).val : ℤ) - x.val).natAbs ≠ (u c).val ∧ (((u c).val : ℤ) - x.val).natAbs ≠ x.val) := a2
    have h5 : (((u c).val : ℤ) - x.val).natAbs = d.val := congrArg Fin.val a1
    have h6 := a3.1
    have h7 := a3.2.1
    have h8 := (u c).2
    have h9 := x.2
    simp only at h6 h7
    by_cases h10 : (u c).val = d.val
    · refine mem_union_left _ (mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, Fin.ext h10⟩, Prod.ext rfl (Fin.ext ?_)⟩)
      show min (2*d.val) m = x.val
      omega
    · refine mem_union_right _ (mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩, Prod.ext rfl (Fin.ext ?_)⟩)
      · show (u c).val = min (2*d.val) m
        omega
      · show d.val = x.val
        omega
  have h4 : ((univ.filter fun z : C × Fin (m+1) => (dst z.2 (u z.1) = d ∧ ¬ nc (nr (u z.1) z.2)) ∧ Adm m J (u z.1).val z.2.val).card : ℝ) ≤
      (univ.filter fun c => u c = d).card + (univ.filter fun c => u c = d₂).card := by
    exact_mod_cast (card_le_card h3).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  linarith only [h4, hO d, hO d₂]

/-- **Bad rows of a length.** -/
theorem Cfg.cost_ln (h : Cfg m J q τ Z pd) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hJ : ξ*m ≤ J)
    (hO : ∀ w : Fin (m+1), ((univ.filter fun c => u c = w).card : ℝ) ≤ O) (hU : ((univ.filter Uc).card : ℝ) ≤ ν * m) {V : Finset (Nm m)} {d : Fin (m+1)}
    (h1 : ((univ.filter fun c => (u c).val + d.val ≤ m ∧ ((1 : Fin 3), pl (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ))
    (h2 : ((univ.filter fun c => d.val ≤ (u c).val ∧ ((1 : Fin 3), mi (u c) d) ∈ V).card : ℝ) ≤ ρ * (m - d.val : ℕ)) :
    ∑ c, ∑ x, (if dst x (u c) = d ∧ (((1 : Fin 3), x) ∈ V ∨ ¬ nc (nr (u c) x) ∨ Uc c) then wt m J q τ Z pd (nr (u c) x) else 0) ≤ kq q τ ρ ν ξ O m := by
  have h0 := h.q0
  have hm := h.mp
  have ht := h.t0
  have cls := cls_len (u:=u) h1 h2
  obtain ⟨P, hP⟩ : ∃ P : C × Fin (m+1) → Prop, ∀ z, P z ↔ dst z.2 (u z.1) = d ∧ ((1 : Fin 3), z.2) ∈ V := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : C × Fin (m+1) → Prop, ∀ z, Q z ↔ dst z.2 (u z.1) = d ∧ ¬ nc (nr (u z.1) z.2) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : C × Fin (m+1) → Prop, ∀ z, R z ↔ dst z.2 (u z.1) = d ∧ Uc z.1 := ⟨_, fun _ => Iff.rfl⟩
  have hd : ((m - d.val : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (Nat.sub_le _ _)
  obtain ⟨S, hS⟩ : ∃ S : Prop → Finset (C × Fin (m+1)), ∀ o z, z ∈ S o ↔ P z ∧ ((u z.1).val < z.2.val ↔ o) :=
    ⟨fun o => univ.filter _, fun o z => mem_filter.trans (and_iff_right (mem_univ _))⟩
  have cls' (o : Prop) : ((S o).card : ℝ) ≤ ρ * (m - d.val : ℕ) := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (cls o)
    obtain ⟨a1, a2⟩ := (hS o z).1 hz
    exact mem_filter.2 ⟨mem_univ _, (hP z).1 a1, a2⟩
  have key := h.cost_gen hρ hξ hJ (ι:=C × Fin (m+1)) (a:=fun z => u z.1) (x:=fun z => z.2) (P:=P) (Q:=Q) (R:=R) (n₁:=2*(ρ*m)) (n₂:=2*O) (n₃:=2*(ν*m)) (by
      have c1 := cls' True
      have c2 := cls' False
      have c3 : (univ.filter P).card ≤ (S True).card + (S False).card := by
        refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
        by_cases h3 : (u z.1).val < z.2.val
        · exact mem_union_left _ ((hS _ _).2 ⟨(mem_filter.1 hz).2, iff_true_intro h3⟩)
        · exact mem_union_right _ ((hS _ _).2 ⟨(mem_filter.1 hz).2, iff_false_intro h3⟩)
      have c4 : ((univ.filter P).card : ℝ) ≤ _ := Nat.cast_le.2 c3
      rw [Nat.cast_add] at c4
      refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩)) (c4.trans ?_)
      linarith only [c1, c2, mul_le_mul_of_nonneg_left hd hρ]) (by
      refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (nc_ln (J:=J) hO d)
      obtain ⟨-, a1, a2⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨mem_univ _, (hQ z).1 a1, a2⟩) (by
      refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (rej_ln (u:=u) hU d)
      exact mem_filter.2 ⟨mem_univ _, (hR z).1 (mem_filter.1 hz).2⟩) (fun z z' hz hz' _ _ _ _ _ => by
      have e1 : gap (u z.1).val z.2.val = d.val := congrArg Fin.val ((hP z).1 hz).1
      have e2 : gap (u z'.1).val z'.2.val = d.val := congrArg Fin.val ((hP z').1 hz').1
      rw [e1, e2]; omega) fun o k hk hk' => by
      by_cases h3 : m - d.val ≤ k
      · refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) ((cls' o).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h3) hρ))
        obtain ⟨-, a1, -, a3⟩ := mem_filter.1 hz
        exact (hS _ _).2 ⟨a1, a3⟩
      · rw [filter_false_of_mem fun z _ hz => h3 ?_]
        · rw [card_empty, Nat.cast_zero]; positivity
        · have e1 : gap (u z.1).val z.2.val = d.val := congrArg Fin.val ((hP z).1 hz.1).1
          have := hz.2.1
          rwa [e1] at this
  rw [Fintype.sum_prod_type] at key
  refine (sum_le_sum fun c _ => sum_le_sum fun x _ => le_of_eq (if_congr ?_ rfl rfl)).trans (key.trans ?_)
  · rw [hP, hQ, hR]; tauto
  · unfold kq
    have e1 : 2*(ρ*m) * (2/q^2/m) = 4*ρ/q^2 := by field_simp; ring
    have e0 : (2*O + 2*(ν*m))/m = 2*O/m + 2*ν := by rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ hm.ne']
    have e2 (X : ℝ) : (2*O + 2*(ν*m)) * (X/m) = (2*O/m + 2*ν) * X := by rw [← e0]; ring
    rw [e1, e2]

end LargeTrees.Rows

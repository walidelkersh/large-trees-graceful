import LargeTrees.ManyLeaves.RowSchedule

/-!
# Class 2, large sites: row systems with a schedule

`Sched`: a row system with a schedule and the zone `Zn` of the section labels. `Ok.ord`, `Ok.sec`: which core labels are cells.
`card_class_range`, `sum_demand`: counts.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

theorem card_class_range {L m : ℕ} (hL : 0 < L) (S : Finset (ZMod L)) :
    ((range (L * m)).filter fun y : ℕ => (y : ZMod L) ∈ S).card = S.card * m := by
  haveI : NeZero L := ⟨hL.ne'⟩
  have h0 := card_eq_sum_card_fiberwise (s := (range (L * m)).filter fun y : ℕ => (y : ZMod L) ∈ S) (t := S) (f := fun y : ℕ => (y : ZMod L))
    fun y hy => (mem_filter.1 hy).2
  rw [h0]
  refine (sum_congr rfl fun s hs => ?_).trans (by rw [sum_const, smul_eq_mul])
  have h1 := Nat.count_modEq_card (L * m) hL s.val
  rw [Nat.mul_div_cancel_left _ hL, Nat.mul_mod_right, if_neg (Nat.not_lt_zero _), add_zero, Nat.count_eq_card_filter_range] at h1
  refine Eq.trans (congrArg card ?_) h1
  ext y
  simp only [mem_filter, mem_range, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.cast_id', id]
  exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, b ▸ hs⟩, b⟩⟩

theorem sum_demand {p : Fin n → Fin n} {C : Finset (Fin n)} (h : ∀ x, p x ∈ C) : ∑ x ∈ C, demand p C x + C.card = n := by
  have h1 := card_eq_sum_card_fiberwise (s := univ.filter fun y => y ∉ C) (t := C) (f := p) fun y _ => h y
  have h2 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin n))) (fun y => y ∈ C)
  rw [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at h2
  have h3 : ∑ x ∈ C, demand p C x = (univ.filter fun y => y ∉ C).card := by
    rw [h1]; exact sum_congr rfl fun x _ => by rw [demand, filter_filter]
  omega

namespace RowData

variable {L₁ q : ℕ} {D : RowData L₁ q}

/-- Residue of a cell modulo `L₁`. -/
theorem Ok.cell_L (h : D.Ok) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) : (y : ZMod L₁) = x ∨ (y : ZMod L₁) = -x := by
  have hP : (D.P : ZMod L₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left _ rfl).trans h.dP)
  obtain ⟨o, -, h1, h2⟩ := h.cell_form hx hy
  have h3 : (o : ZMod L₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left _ rfl).trans h1)
  rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · left; push_cast; rw [h3, add_zero]
  · right; push_cast; rw [h3, hP]; ring

theorem Ok.cell_DZ (h : D.Ok) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) : (y : ZMod L₁) ∈ D.D1 ∪ D.Z1 := by
  have h1 : (x : ZMod L₁) ∈ D.D1 ∪ D.Z1 := by
    rcases hy with ⟨h1, -⟩ | ⟨h1 | h1, -⟩ | ⟨h1, -⟩
    · exact mem_union_left _ h1.1
    · exact mem_union_left _ h1.1
    · exact mem_union_right _ h1.1
    · exact mem_union_right _ h1.1
  rcases h.cell_L hx hy with e | e <;> rw [e]
  · exact h1
  · exact (mem_union.1 h1).elim (fun h2 => mem_union_left _ (h.D1n _ h2)) fun h2 => mem_union_right _ (h.Z1n _ h2)

/-- An ordinary label is met only by the first two columns of a refill row. -/
theorem Ok.ord (h : D.Ok) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) (h1 : (y : ZMod L₁) ∈ D.D1) (h2 : (y : ZMod q) ∈ D.D2) :
    D.Ref x ∧ (y = x ∨ y = D.P - x) := by
  have hxD : (x : ZMod L₁) ∈ D.D1 := by
    rcases h.cell_L hx hy with e | e
    · rw [← e]; exact h1
    · rw [← neg_neg (x : ZMod L₁), ← e]; exact h.D1n _ h1
  have nZ : (x : ZMod L₁) ∉ D.Z1 := fun h3 => disjoint_left.1 h.disj hxD h3
  rcases hy with ⟨h3, i, rfl⟩ | ⟨h3, h4⟩ | ⟨h3, -⟩
  · refine ⟨h3, ?_⟩
    have h4 := h.cl_res h3 i
    have h5 : (x + jj i * D.τ x : ZMod q) ∈ D.D2 := by
      rw [← h4]; split_ifs
      · exact h2
      · exact h.D2n _ h2
    have h6 : jj i = 0 := by_contra fun h7 => h.τ1 _ h3.2 _ (jj_le i) h7 h5
    by_cases i0 : i = 0
    · left; rw [i0, cl_zero]
    by_cases i1 : i = 1
    · right; rw [i1, cl_one]
    exact absurd h6 (jj_ne i i0 i1)
  · rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
    · refine absurd (⟨x, ?_, 0, by simp, by simp⟩ : D.RefC x) h3
      rcases h4 with rfl | rfl
      · exact h2
      · have h5 := h.D2n _ h2
        push_cast at h5
        rwa [h.P0, (h.r3 _).1, sub_zero, zero_sub, neg_neg] at h5
    · exact absurd h3 nZ
  · exact absurd h3.1 nZ

/-- Labels of sections are not met. -/
theorem Ok.sec (h : D.Ok) (hOp : ∀ x, ¬ D.Op x) (hSc : ∀ x x', D.Far x → |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Su x' ↔ D.Su x)) {Zn : ℤ → Prop}
    (hSu : ∀ x, D.Su x ↔ ¬ Zn (D.P - x)) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) (h1 : (y : ZMod L₁) ∈ D.Z1) (h2 : (y : ZMod q) ≠ 0)
    (h3 : Zn y) : False := by
  have hxD : (x : ZMod L₁) ∈ D.Z1 := by
    rcases h.cell_L hx hy with e | e
    · rw [← e]; exact h1
    · rw [← neg_neg (x : ZMod L₁), ← e]; exact h.Z1n _ h1
  have nD : (x : ZMod L₁) ∉ D.D1 := fun h3 => disjoint_left.1 h.disj h3 hxD
  rcases hy with ⟨h4, -⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact nD h4.1
  · rcases h4 with ⟨h4, -⟩ | ⟨-, -, h4⟩
    · exact nD h4
    · have h4 := h4.resolve_right (hOp x)
      rcases h5 with rfl | rfl
      · exact h2 h4
      · refine h2 ?_; push_cast; rw [h.P0, (h.r3 _).1, h4]; ring
  · rcases h5 with rfl | ⟨i, hi, rfl⟩
    · exact h2 h4.2.1
    · obtain ⟨t1, t2⟩ := h.top_le (D.k x) hi
      have d4 : (4 : ℤ) ∣ D.s (D.k x) + i * D.p (D.k x) :=
        dvd_add ((Dvd.intro _ rfl).trans (h.d3 _).2.1) (((Dvd.intro _ rfl).trans (h.d3 _).2.2).mul_left _)
      have h6 := (hSc x (x + (D.s (D.k x) + i * D.p (D.k x))) hx (by rw [add_sub_cancel_left, abs_of_pos t1]; linarith)
        (by rw [add_sub_cancel_left]; exact d4)).2 h4.2.2
      refine (hSu _).1 h6 ?_
      convert h3 using 1; unfold tp; ring

/-- A row system with a schedule. -/
structure Sched (D : RowData L₁ q) (P g : ℕ) (A E : ℤ) (κ : ℕ → ℕ) (K : ℕ) (own : ℤ → ℕ × Option (Option (ZMod q))) (Zn : ℤ → Prop)
    (Ed : Finset ℤ) : Prop where
  ok : D.Ok
  cop : Nat.Coprime L₁ q
  P_eq : D.P = P
  G_eq : D.G = g
  A1 : 1 ≤ A
  E0 : 0 ≤ E
  K0 : 0 < K
  k_eq : D.k = batch A E κ K
  noOp : ∀ x, ¬ D.Op x
  q2 : 2 ≤ q
  zD1 : 0 ∈ D.D1
  m1 : 28 * D.D1.card * A ≤ L₁ * q
  m2 : 8 * D.D1.card * A ≤ L₁
  m3 : 8 * A ≤ q
  κ1 : ∀ k, 28 * (q + 1) * L₁ ≤ κ k
  o1 : ∀ k < K, ∀ ρ ∈ D.D2, ∀ j, own (site7 D.P (D.t ρ k) (D.s₁ ρ k) (D.s₂ ρ k) (D.ψ ρ k) j) = (k, some (some ρ))
  o2 : ∀ k < K, own (D.P - D.σ k) = (k, none)
  o3 : ∀ k < K, own (D.P - D.s k) = (k, some none) ∧ own (D.p k) = (k, some none) ∧ own (D.P - (D.s k + (q - 1) * D.p k)) = (k, some none)
  sum : cost A E P < A * ∑ i ∈ range K, (κ i : ℤ)
  far : ∀ x, D.G < x → 2 * x + 2 * D.G < D.P → (∀ x', |x' - x| ≤ D.G → D.k x' = D.k x) →
      (∀ x', |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Su x' ↔ D.Su x)) → D.Far x
  su : ∀ x, D.Su x ↔ ¬ Zn (D.P - x)
  ed : ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (D.Su x' ↔ D.Su x)
  zlow : ∀ y, 0 < y → 2 * y < D.P → Zn y
  zE : ∀ y, y < D.P - E → Zn y

end RowData

end LargeTrees.ManyLeaves

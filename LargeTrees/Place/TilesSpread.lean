import LargeTrees.Place.Tiles

/-!
# Tiles are spread out
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- Few times reach a given number. -/
theorem line_card {n p s e x W : ℕ} (hs : 1 ≤ s) (Q : Fin n → Prop) [DecidablePred Q]
    (h : ∀ U, Q U → ∃ i < W, p + s*U.val + e*i = x) : (univ.filter Q).card ≤ W := by
  choose f hf using h
  let F (U : Fin n) : ℕ := if hU : Q U then f U hU else 0
  rw [← card_range W]
  refine card_le_card_of_injOn F (fun U hU => ?_) fun U hU V hV he => ?_
  · have hU := (mem_filter.1 hU).2
    dsimp only [F]; rw [dif_pos hU]
    exact mem_coe.2 (mem_range.2 (hf U hU).1)
  · have hU := (mem_filter.1 hU).2
    have hV := (mem_filter.1 hV).2
    dsimp only [F] at he
    rw [dif_pos hU, dif_pos hV] at he
    have h1 := (hf U hU).2
    have h2 := (hf V hV).2
    rw [he] at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs (by omega))

namespace Tiles
variable {m n H w : ℕ} {Cx Tx V : Type} {R : Tiles m Cx Tx V} [Fintype Cx] [DecidableEq Cx] [Fintype Tx] {E : Env m H}
  {L r A₀ J₀ s₀ hm : ℕ}

theorem dp_eq (w : ℕ) (o : Bool) (st P j : ℕ) : dp w o st P j = P + st*(if o then j else w-1-j) := rfl

omit [DecidableEq Cx] [Fintype Tx] in
theorem Good.times (h : R.Good E w L r A₀ J₀ s₀ hm) (z : Cx × Tx) {a : Fin (m+1) ⊕ Sym2 (Fin (m+1))}
    (ha : a ∈ (E.fam w (R.part n w)).atoms z) (d : ℕ) : (univ.filter fun U : Fin n =>
      (E.fam w (R.part n w)).φ z U ≠ 0 ∧ ∃ X, (E.fam w (R.part n w)).num z U X a = d).card ≤ 2*w := by
  have hw := h.hw
  have hm' := h.hm
  have off (o : Bool) (x : Fin w) : (if o then x.val else w-1-x.val) < w := by have := x.isLt; split <;> omega
  rcases a with u | a
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 (inl_mem_disjSum.1 ha)
    refine le_trans (line_card (p:=R.p z.2 v) (e:=R.st z.2) (x:=atd m (R.lf z.2 v) d) (W:=w) (h.hs z.2 v hv) _
      fun U hU => ?_) (by omega)
    obtain ⟨hφ, X, hX⟩ := hU
    have hg := g_ne (w:=w) hφ
    have hX : ((E.fam w (R.part n w)).lb z U X (R.e z.1 v)).val = d := hX
    rw [h.lb hg X hv] at hX
    have d1 := (h.dle hg hv (X (R.e z.1 v)).isLt).2
    refine ⟨_, off (R.lf z.2 v) (X (R.e z.1 v)), ?_⟩
    show dp w (R.lf z.2 v) (R.st z.2) (R.at' z.2 v U) (X (R.e z.1 v)) = _
    unfold atd at hX ⊢
    split at hX
    next h1 => rw [if_pos h1]; exact hX
    next h1 => rw [if_neg h1]; omega
  · have ha := Fam.free_new (inr_mem_disjSum.1 ha)
    obtain ⟨u, hu, u', rfl, hadj, hu'⟩ := Fam.new_ends ha
    rcases hu' with hu' | hu'
    · have h1 : s(u, u') ∈ internal E.G ((R.part n w).Z z) := Fam.mem_internal.2 ⟨hadj, hu, hu'⟩
      rw [h.internal_eq z] at h1
      obtain ⟨f, hf, h2⟩ := mem_image.1 h1
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 hf
      rw [← h2]
      refine line_card (p:=R.p z.2 f.1 + R.p z.2 f.2) (s:=R.s z.2 f.1 + R.s z.2 f.2) (e:=R.st z.2) (x:=m-d) (W:=2*w)
        ((h.hs z.2 f.1 h5).trans (Nat.le_add_right _ _)) _ fun U hU => ?_
      obtain ⟨hφ, X, hX⟩ := hU
      have hg := g_ne (w:=w) hφ
      have hX : (E.fam w (R.part n w)).len z U X s(R.e z.1 f.1, R.e z.1 f.2) = d := hX
      have h8 := h.len_in hg X h4 h5 h6
      rw [hX, dp_eq, dp_eq] at h8
      have o1 := off (R.lf z.2 f.1) (X (R.e z.1 f.1))
      have o2 := off (R.lf z.2 f.2) (X (R.e z.1 f.2))
      refine ⟨(if R.lf z.2 f.1 then (X (R.e z.1 f.1)).val else w-1-(X (R.e z.1 f.1)).val) +
        (if R.lf z.2 f.2 then (X (R.e z.1 f.2)).val else w-1-(X (R.e z.1 f.2)).val), by omega, ?_⟩
      rw [Nat.mul_add, Nat.add_mul]
      unfold at' at h8
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      refine le_trans (line_card (p:=R.p z.2 v + (E.f₀ u').val) (e:=R.st z.2) (x:=m-d) (W:=w) (h.hs z.2 v hv) _
        fun U hU => ?_) (by omega)
      obtain ⟨hφ, X, hX⟩ := hU
      have hg := g_ne (w:=w) hφ
      have hX : (E.fam w (R.part n w)).len z U X s(R.e z.1 v, u') = d := hX
      have h8 := h.len_ct hg X hv hu' hadj
      rw [hX, dp_eq] at h8
      refine ⟨_, off (R.lf z.2 v) (X (R.e z.1 v)), ?_⟩
      unfold at' at h8
      omega

/-- **Tiles are spread out.** -/
theorem Good.spread (h : R.Good E w L r A₀ J₀ s₀ hm) (h1 : ∀ τ k, R.g τ k ≤ 1) (hC : 0 < Fintype.card Cx)
    (hCm : Fintype.card Cx ≤ m) {K₀ : ℝ} (hK : (m:ℝ) ≤ K₀*Fintype.card Cx) {ν : ℝ}
    (hν : ∀ y ∈ E.Y₀, ((univ.filter fun v => E.G.Adj v y ∧ (∃ c a, R.e c a = v) ∧ ¬ E.cov v y).card : ℝ) ≤ ν*m) :
    (E.fam w (R.part n w)).Spread K₀ (Fintype.card Tx) (Fintype.card Tx) 12 (Fintype.card Tx*ν) where
  phi z U := by
    have hC' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast hC
    have hm' : (0:ℝ) < m := by exact_mod_cast hC.trans_le hCm
    show R.g z.2 U/Fintype.card Cx ≤ K₀/m
    rw [div_le_div_iff₀ hC' hm']
    refine le_trans (mul_le_of_le_one_left hm'.le (h1 _ _)) hK
  card := by
    rw [Fintype.card_prod]
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCm) (Nat.cast_nonneg _)
  dup k := by
    have h2 : (univ.filter fun z : Cx × Tx => (E.fam w (R.part n w)).κ z = k) ⊆
        (univ : Finset Tx).image fun τ => (k, τ) := by
      rintro ⟨k', τ⟩ hz
      obtain rfl : k' = k := (mem_filter.1 hz).2
      exact mem_image_of_mem _ (mem_univ _)
    exact_mod_cast (card_le_card h2).trans (card_image_le.trans (le_of_eq card_univ))
  win z a ha d := by
    have h2 := h.times (n:=n) z ha d
    exact_mod_cast h2.trans (by omega)
  con y hy := by
    have h2 : (univ.filter fun z : (Cx × Tx) × Fin (m+1) => z.2 ∈ (E.fam w (R.part n w)).Z z.1 ∧
        s(z.2, y) ∈ (E.fam w (R.part n w)).free z.1).card ≤
        ((univ.filter fun v => E.G.Adj v y ∧ (∃ c a, R.e c a = v) ∧ ¬ E.cov v y) ×ˢ (univ : Finset Tx)).card := by
      refine card_le_card_of_injOn (fun z => (z.2, z.1.2)) (fun z hz => ?_) fun z hz z' hz' he => ?_
      · obtain ⟨_, h2, h3⟩ := mem_filter.1 hz
        obtain ⟨h4, h5⟩ := mem_filter.1 h3
        exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (Fam.mem_internal.1 (mem_sdiff.1 h4).1).1,
          (mem_image.1 h2).elim fun a ha => ⟨z.1.1, a, ha.2⟩, fun h6 => h5 ⟨_, h2, y, rfl, h6⟩⟩, mem_univ _⟩)
      · obtain ⟨v, _, h2⟩ := mem_image.1 (mem_filter.1 hz).2.1
        obtain ⟨v', _, h3⟩ := mem_image.1 (mem_filter.1 hz').2.1
        obtain ⟨h4, h5⟩ := Prod.mk.inj he
        have h6 : z.1.1 = z'.1.1 := by
          by_contra h6
          exact (h.sep _ _ h6 v v').1 (h2.trans (h4.trans h3.symm))
        exact Prod.ext (Prod.ext h6 h5) h4
    rw [card_product, card_univ] at h2
    have h3 := (Nat.cast_le (α:=ℝ)).2 h2
    push_cast at h3
    refine h3.trans ?_
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hν y hy) (Nat.cast_nonneg _)

end Tiles
end LargeTrees.Place

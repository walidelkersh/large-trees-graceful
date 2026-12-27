import LargeTrees.Rows.Numbers
import LargeTrees.Rows.Perfect

/-!
# Rows on numbers: the hypotheses of the correction

`Lists.solid`: the counts of `Lists` give everything `perfect` needs about ordinary rows.
`two_rows`: at most two rows contain two given objects.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m : ℕ} {Y : Fin 3 → Finset ℕ} {c : ℝ}

/-- Two entries and the order of the labels determine a row. -/
theorem row_ext {e e' : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2)
    (h' : (num m).IsRow e'.1 e'.2.1 e'.2.2)
    (ho : e.2.1.2.val < e.1.2.val ↔ e'.2.1.2.val < e'.1.2.val)
    (h2 : (e.1 = e'.1 ∧ e.2.1 = e'.2.1) ∨ (e.1 = e'.1 ∧ e.2.2 = e'.2.2) ∨
      (e.2.1 = e'.2.1 ∧ e.2.2 = e'.2.2)) : e = e' := by
  obtain ⟨a, y, d⟩ := e
  obtain ⟨a', y', d'⟩ := e'
  obtain ⟨p1, p2, p3, p4⟩ := h
  obtain ⟨q1, q2, q3, q4⟩ := h'
  have p1' : a.1 = 0 := p1
  have p2' : y.1 = 1 := p2
  have p3' : d.1 = 2 := p3
  have p4' : ((a.2.val : ℤ) - y.2.val).natAbs = d.2.val := p4
  have q1' : a'.1 = 0 := q1
  have q2' : y'.1 = 1 := q2
  have q3' : d'.1 = 2 := q3
  have q4' : ((a'.2.val : ℤ) - y'.2.val).natAbs = d'.2.val := q4
  dsimp only at ho h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : d = d' := Prod.ext (p3'.trans q3'.symm) (Fin.ext (by omega))
    rw [this]
  · have : y = y' := Prod.ext (p2'.trans q2'.symm) (Fin.ext (by omega))
    rw [this]
  · have : a = a' := Prod.ext (p1'.trans q1'.symm) (Fin.ext (by omega))
    rw [this]

theorem mem_rowsIn {I : Finset (Nm m)} {e : Nm m × Nm m × Nm m} :
    e ∈ rowsIn I ↔ (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I := by
  simp [rowsIn]

/-- An object of a row is the entry of its part. -/
theorem tri_part {e : Nm m × Nm m × Nm m} (h : (num m).IsRow e.1 e.2.1 e.2.2) {u : Nm m}
    (hu : u ∈ tri e) : (u.1 = 0 ∧ u = e.1) ∨ (u.1 = 1 ∧ u = e.2.1) ∨ (u.1 = 2 ∧ u = e.2.2) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  simp only [tri, mem_insert, mem_singleton] at hu
  rcases hu with hu | hu | hu
  · exact Or.inl ⟨(congrArg Prod.fst hu).trans h0, hu⟩
  · exact Or.inr (Or.inl ⟨(congrArg Prod.fst hu).trans h1, hu⟩)
  · exact Or.inr (Or.inr ⟨(congrArg Prod.fst hu).trans h2, hu⟩)

/-- At most two rows contain two given objects. -/
theorem two_rows {u v : Nm m} (huv : u ≠ v) {Z : Finset (Nm m × Nm m × Nm m)}
    (hZ : ∀ e ∈ Z, (num m).IsRow e.1 e.2.1 e.2.2 ∧ u ∈ tri e ∧ v ∈ tri e) : Z.card ≤ 2 := by
  have h := card_le_card_of_injOn (s:=Z) (t:=(univ : Finset Bool))
    (fun e => decide (e.2.1.2.val < e.1.2.val)) (fun _ _ => mem_coe.2 (mem_univ _))
    fun e he e' he' hd => by
      obtain ⟨r, hu, hv⟩ := hZ e he
      obtain ⟨r', hu', hv'⟩ := hZ e' he'
      refine row_ext r r' (decide_eq_decide.1 hd) ?_
      rcases tri_part r hu with ⟨p, a⟩ | ⟨p, a⟩ | ⟨p, a⟩ <;>
      rcases tri_part r' hu' with ⟨p', a'⟩ | ⟨p', a'⟩ | ⟨p', a'⟩ <;>
      first
      | (exfalso; rw [p] at p'; revert p'; decide)
      | (rcases tri_part r hv with ⟨q, b⟩ | ⟨q, b⟩ | ⟨q, b⟩ <;>
          first
          | exact absurd (a.trans b.symm) huv
          | (rcases tri_part r' hv' with ⟨q', b'⟩ | ⟨q', b'⟩ | ⟨q', b'⟩ <;>
              first
              | (exfalso; rw [q] at q'; revert q'; decide)
              | exact Or.inl ⟨a.symm.trans a', b.symm.trans b'⟩
              | exact Or.inl ⟨b.symm.trans b', a.symm.trans a'⟩
              | exact Or.inr (Or.inl ⟨a.symm.trans a', b.symm.trans b'⟩)
              | exact Or.inr (Or.inl ⟨b.symm.trans b', a.symm.trans a'⟩)
              | exact Or.inr (Or.inr ⟨a.symm.trans a', b.symm.trans b'⟩)
              | exact Or.inr (Or.inr ⟨b.symm.trans b', a.symm.trans a'⟩)))
  simpa using h
/-- Pair weights of bounded row weights. -/
theorem link_le {w : Nm m × Nm m × Nm m → ℝ} {B : ℝ} (hB : 0 ≤ B) (h1 : ∀ e, w e ≤ B)
    (hrow : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2) (u v : Nm m) (huv : u ≠ v) :
    link tri w u v ≤ 2 * B := by
  let Z : Finset (Nm m × Nm m × Nm m) := univ.filter fun e =>
    (num m).IsRow e.1 e.2.1 e.2.2 ∧ u ∈ tri e ∧ v ∈ tri e
  have h2 : link tri w u v ≤ ∑ e ∈ Z, B := by
    unfold link load
    rw [sum_filter]
    refine sum_le_sum fun e _ => ?_
    by_cases he : w e = 0
    · simp only [he, zero_mul]; split <;> simp [hB]
    · by_cases hu : u ∈ tri e <;> by_cases hv : v ∈ tri e <;> simp [inc, hu, hv, hrow e he, h1 e]
  refine h2.trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast two_rows huv fun e he =>
    (mem_filter.1 he).2) hB

theorem ob_part {i j : Fin 3} {x y : ℕ} (h : (ob i x : Nm m) = ob j y) : i = j :=
  congrArg Prod.fst h

theorem Lists.solid (h : Lists m Y c) (hc : 0 < c) (hc1 : c ≤ 1) (hm : 1 ≤ m) :
    (num m).Solid (objs m Y) (rowsIn (objs m Y)) c (40/c^2) m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hC : 40 ≤ 40/c^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hc, hc1]
  have hCm : 40 * (m:ℝ) ≤ 40/c^2 * m := mul_le_mul_of_nonneg_right hC (by positivity)
  refine ⟨fun e he => mem_rowsIn.1 he, ?_, fun j => ?_, fun p j => ?_, fun θ => ?_⟩
  · have h1 : (objs m Y).card ≤ 3*(m+1) := (card_le_univ _).trans (by simp [Nm])
    have h2 : ((objs m Y).card : ℝ) ≤ 3*(m+1) := by exact_mod_cast h1
    linarith only [h2, hCm, hm']
  · refine (h.cls j.1 j.2).trans (Nat.cast_le.2 (card_le_card_of_injOn (fun x => ob j.1 x)
      (fun x hx => ?_) fun x hx x' hx' he => ?_))
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      refine mem_coe.2 (mem_grp.2 ⟨?_, rfl, ?_⟩)
      · show (ob j.1 x : Nm m).2.val ∈ Y j.1
        rwa [ob_val (h.le _ _ h1)]
      · show par (ob j.1 x : Nm m).2.val = j.2
        rwa [ob_val (h.le _ _ h1)]
    · exact ob_inj (h.le _ _ (mem_filter.1 (mem_coe.1 hx)).1)
        (h.le _ _ (mem_filter.1 (mem_coe.1 hx')).1) he
  · obtain ⟨i, b⟩ := j
    by_cases hi : i = 2
    · subst hi
      exact h.spread_len hc hc1 hm b p
    · refine (h.spread_label hc hm hi b p).trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun _ _ => abs_nonneg _))
      rw [div_le_div_iff₀ hc (by positivity)]
      nlinarith only [hc, hc1, mul_pos hc hc]
  · let f : ℕ × ℕ → Nm m × Nm m × Nm m := fun z => (ob 0 z.1, ob 1 z.2, ob 2 (gap z.1 z.2))
    refine ⟨((Y 0 ×ˢ Y 1).filter fun z =>
      par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2).image f, ?_⟩
    have hz (e) (he : e ∈ ((Y 0 ×ˢ Y 1).filter fun z =>
        par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2).image f) :
        ∃ x y, x ≤ m ∧ y ≤ m ∧ x ∈ Y 0 ∧ y ∈ Y 1 ∧ par x = θ.1 ∧ par y = θ.2 ∧ gap x y ∈ Y 2 ∧
          e = (ob 0 x, ob 1 y, ob 2 (gap x y)) := by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hz
      obtain ⟨h5, h6⟩ := mem_product.1 h1
      exact ⟨z.1, z.2, h.le _ _ h5, h.le _ _ h6, h5, h6, h2, h3, h4, rfl⟩
    have hsub (e) (he : e ∈ ((Y 0 ×ˢ Y 1).filter fun z =>
        par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2).image f) : e ∈ rowsIn (objs m Y) := by
      obtain ⟨x, y, hx, hy, h1, h2, -, -, h3, rfl⟩ := hz e he
      exact row_mem hx hy rfl h1 h2 h3
    have hinc {g : Nm m × Nm m × Nm m → ℕ} {M : ℕ} {Z' : Finset (Nm m × Nm m × Nm m)}
        (hg : ∀ e, g e ≤ M) (hM : M ≤ 2*m+1) (hi : Set.InjOn g Z') :
        (Z'.card : ℝ) ≤ 40/c^2 * m := by
      have h1 := card_le_range (m:=M) (fun e _ => hg e) hi
      have h2 : (M:ℝ) ≤ 2*m+1 := by exact_mod_cast hM
      linarith only [h1, h2, hCm, hm']
    refine ⟨hsub, fun e he => ?_, ?_, fun s Z' hZ' hs => ?_, fun s Z' hZ' hs => ?_,
      fun s Z' hZ' hs => ?_⟩
    · obtain ⟨x, y, hx, hy, h1, h2, h3, h4, h5, rfl⟩ := hz e he
      have hd := h.le _ _ h5
      refine ⟨mem_grp.2 ⟨?_, rfl, ?_⟩, mem_grp.2 ⟨?_, rfl, ?_⟩, mem_grp.2 ⟨?_, rfl, ?_⟩⟩
      · show (ob 0 x : Nm m).2.val ∈ Y 0
        rwa [ob_val hx]
      · show par (ob 0 x : Nm m).2.val = θ.1
        rwa [ob_val hx]
      · show (ob 1 y : Nm m).2.val ∈ Y 1
        rwa [ob_val hy]
      · show par (ob 1 y : Nm m).2.val = θ.2
        rwa [ob_val hy]
      · show (ob 2 (gap x y) : Nm m).2.val ∈ Y 2
        rwa [ob_val hd]
      · show par (ob 2 (gap x y) : Nm m).2.val = xor θ.1 θ.2
        rw [ob_val hd, ← h3, ← h4]
        unfold par gap
        rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
        · have : ((x:ℤ) - y).natAbs % 2 = (x % 2 + y % 2) % 2 := by omega
          rw [this, a, b]; rfl
    · rw [card_image_of_injOn fun z hz' z' hz'' he => ?_]
      · exact h.row θ
      · obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hz')
        obtain ⟨h2, -⟩ := mem_filter.1 (mem_coe.1 hz'')
        obtain ⟨a1, a2⟩ := mem_product.1 h1
        obtain ⟨b1, b2⟩ := mem_product.1 h2
        exact Prod.ext (ob_inj (h.le _ _ a1) (h.le _ _ b1) (congrArg Prod.fst he))
          (ob_inj (h.le _ _ a2) (h.le _ _ b2) (congrArg (·.2.1) he))
    · refine hinc (g:=fun e => e.2.1.2.val) (M:=m) (fun e => Nat.le_of_lt_succ e.2.1.2.isLt)
        (by omega) fun e he e' he' hv => ?_
      have r := (mem_rowsIn.1 (hsub e (hZ' he))).1
      have r' := (mem_rowsIn.1 (hsub e' (hZ' he'))).1
      have h1 : e.1 = e'.1 := (hs e he).trans (hs e' he').symm
      have h2 : e.2.1 = e'.2.1 := Prod.ext (r.2.1.trans r'.2.1.symm) (Fin.ext hv)
      exact row_ext r r' (by rw [h1, h2]) (Or.inl ⟨h1, h2⟩)
    · refine hinc (g:=fun e => e.1.2.val) (M:=m) (fun e => Nat.le_of_lt_succ e.1.2.isLt)
        (by omega) fun e he e' he' hv => ?_
      have r := (mem_rowsIn.1 (hsub e (hZ' he))).1
      have r' := (mem_rowsIn.1 (hsub e' (hZ' he'))).1
      have h1 : e.2.1 = e'.2.1 := (hs e he).trans (hs e' he').symm
      have h2 : e.1 = e'.1 := Prod.ext (r.1.trans r'.1.symm) (Fin.ext hv)
      exact row_ext r r' (by rw [h1, h2]) (Or.inl ⟨h2, h1⟩)
    · refine hinc (g:=fun e => e.1.2.val + if e.2.1.2.val < e.1.2.val then m+1 else 0) (M:=2*m+1)
        (fun e => ?_) le_rfl fun e he e' he' hv => ?_
      · have := e.1.2.isLt
        dsimp only
        split <;> omega
      · have r := (mem_rowsIn.1 (hsub e (hZ' he))).1
        have r' := (mem_rowsIn.1 (hsub e' (hZ' he'))).1
        have l1 := e.1.2.isLt
        have l2 := e'.1.2.isLt
        have h1 : e.2.2 = e'.2.2 := (hs e he).trans (hs e' he').symm
        dsimp only at hv
        have h3 : e.1.2.val = e'.1.2.val ∧ (e.2.1.2.val < e.1.2.val ↔ e'.2.1.2.val < e'.1.2.val) := by
          split at hv <;> split at hv <;> constructor <;> (try constructor) <;> (try intro) <;> omega
        have h2 : e.1 = e'.1 := Prod.ext (r.1.trans r'.1.symm) (Fin.ext h3.1)
        exact row_ext r r' h3.2 (Or.inr (Or.inl ⟨h2, h1⟩))

end LargeTrees.Rows

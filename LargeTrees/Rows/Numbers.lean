import LargeTrees.Rows.Correct

/-!
# Rows on numbers

Objects are pairs (part, number ≤ m). `Lists m Y c` collects the counts used in `Lists and
switches` (`completion.tex`) for ordinary sets `Y 0` (parents), `Y 1` (labels), `Y 2` (lengths).
They give the hypotheses `Solid` of the fractional correction (`Lists.solid`).
-/

noncomputable section

namespace LargeTrees.Rows
open Finset
open scoped Classical

variable {m : ℕ}

abbrev Nm (m : ℕ) := Fin 3 × Fin (m + 1)

def num (m : ℕ) : Obj (Nm m) := ⟨Prod.fst, fun s => s.2.val⟩

def ob (i : Fin 3) (x : ℕ) : Nm m := (i, ⟨x % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

def gap (x y : ℕ) : ℕ := ((x : ℤ) - y).natAbs

/-- The other label part. -/
def oth (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- The objects with numbers in `Y`. -/
def objs (m : ℕ) (Y : Fin 3 → Finset ℕ) : Finset (Nm m) := univ.filter fun s => s.2.val ∈ Y s.1

def par (x : ℕ) : Bool := decide (x % 2 = 1)

theorem ob_val {i : Fin 3} {x : ℕ} (h : x ≤ m) : ((ob i x : Nm m).2.val) = x :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem ob_eta (s : Nm m) : ob s.1 s.2.val = s :=
  Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt s.2.isLt))

theorem mem_objs {Y : Fin 3 → Finset ℕ} {i : Fin 3} {x : ℕ} (h : x ≤ m) :
    (ob i x : Nm m) ∈ objs m Y ↔ x ∈ Y i := by
  rw [objs, mem_filter, ob_val h]
  simp [ob]

theorem cls_ob {i : Fin 3} {x : ℕ} (h : x ≤ m) : (num m).cls (ob i x) = (i, par x) := by
  show (i, decide ((ob i x : Nm m).2.val % 2 = 1)) = _
  rw [ob_val h]; rfl

theorem par_eq {x y : ℕ} : par x = par y ↔ x % 2 = y % 2 := by
  unfold par
  rw [decide_eq_decide]
  omega

/-- The row through label `x` of part `i` and label `y` of the other part. -/
def rowOf (m : ℕ) (i : Fin 3) (x y : ℕ) : Nm m × Nm m × Nm m :=
  if i = 0 then (ob 0 x, ob 1 y, ob 2 (gap x y)) else (ob 0 y, ob 1 x, ob 2 (gap x y))

theorem tot_rowOf {i : Fin 3} (hi : i ≠ 2) (p : Nm m → ℝ) (x y : ℕ) :
    tot p (rowOf m i x y) = p (ob i x) + p (ob (oth i) y) + p (ob 2 (gap x y)) := by
  fin_cases i
  · rfl
  · show p (ob 0 y) + p (ob 1 x) + p (ob 2 (gap x y)) = p (ob 1 x) + p (ob 0 y) + p (ob 2 (gap x y))
    ring
  · exact absurd rfl hi

/-- All rows inside a set of objects. -/
def rowsIn (I : Finset (Nm m)) : Finset (Nm m × Nm m × Nm m) :=
  univ.filter fun e => (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I

theorem gap_comm (x y : ℕ) : gap x y = gap y x := by unfold gap; omega

theorem isRow_ob {x y d : ℕ} (hx : x ≤ m) (hy : y ≤ m) (hd : gap x y = d) :
    (num m).IsRow (ob 0 x) (ob 1 y) (ob 2 d) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hd' : d ≤ m := by unfold gap at hd; omega
  show (((ob 0 x : Nm m).2.val : ℤ) - (ob 1 y : Nm m).2.val).natAbs = (ob 2 d : Nm m).2.val
  rw [ob_val hx, ob_val hy, ob_val hd', ← hd]
  rfl

variable {Y : Fin 3 → Finset ℕ}

theorem row_mem {x y d : ℕ} (hx : x ≤ m) (hy : y ≤ m) (hd : gap x y = d) (h0 : x ∈ Y 0)
    (h1 : y ∈ Y 1) (h2 : d ∈ Y 2) : (ob 0 x, ob 1 y, ob 2 d) ∈ rowsIn (objs m Y) := by
  have hd' : d ≤ m := by unfold gap at hd; omega
  refine mem_filter.2 ⟨mem_univ _, isRow_ob hx hy hd, ?_⟩
  intro s hs
  simp only [tri, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact (mem_objs hx).2 h0
  · exact (mem_objs hy).2 h1
  · exact (mem_objs hd').2 h2

theorem rowOf_mem {i : Fin 3} (hi : i ≠ 2) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) (h0 : x ∈ Y i)
    (h1 : y ∈ Y (oth i)) (h2 : gap x y ∈ Y 2) : rowOf m i x y ∈ rowsIn (objs m Y) := by
  fin_cases i
  · exact row_mem hx hy rfl h0 h1 h2
  · exact row_mem hy hx (gap_comm _ _) h1 h0 h2
  · exact absurd rfl hi

theorem ob_inj {i : Fin 3} {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) (h : (ob i x : Nm m) = ob i y) :
    x = y := by rw [← ob_val (m:=m) (i:=i) hx, h, ob_val hy]

theorem rowOf_inj {i : Fin 3} {x y x' y' : ℕ} (hx : x ≤ m) (hy : y ≤ m) (hx' : x' ≤ m)
    (hy' : y' ≤ m) (h : rowOf m i x y = rowOf m i x' y') : x = x' ∧ y = y' := by
  unfold rowOf at h
  split at h
  · exact ⟨ob_inj hx hx' (congrArg Prod.fst h), ob_inj hy hy' (congrArg (·.2.1) h)⟩
  · exact ⟨ob_inj hx hx' (congrArg (·.2.1) h), ob_inj hy hy' (congrArg Prod.fst h)⟩

/-- Pivots for exchanging the labels `s` and `t` of part `i`. -/
def piv (Y : Fin 3 → Finset ℕ) (i : Fin 3) (s t : ℕ) : Finset ℕ :=
  (Y i).filter fun u => u % 2 = s % 2 ∧ (s + u) / 2 ∈ Y (oth i) ∧ (t + u) / 2 ∈ Y (oth i) ∧
    gap s u / 2 ∈ Y 2 ∧ gap t u / 2 ∈ Y 2

/-- Counts on the ordinary sets. -/
structure Lists (m : ℕ) (Y : Fin 3 → Finset ℕ) (c : ℝ) : Prop where
  le : ∀ i, ∀ x ∈ Y i, x ≤ m
  pos : 0 ∉ Y 2
  cls : ∀ i b, c * m ≤ (((Y i).filter fun x => par x = b).card : ℝ)
  lab : ∀ i, i ≠ 2 → ∀ s ∈ Y i, ∀ t ∈ Y i, s ≠ t → s % 2 = t % 2 → c * m ≤ ((piv Y i s t).card : ℝ)
  len : ∀ s ∈ Y 2, ∀ t ∈ Y 2, s ≠ t → s % 2 = t % 2 →
    c * m ≤ (((Y 0).filter fun a => a + s ∈ Y 1 ∧ a + t ∈ Y 1).card : ℝ)
  row : ∀ θ : Bool × Bool, c * (m:ℝ)^2 ≤ (((Y 0 ×ˢ Y 1).filter fun z =>
    par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2).card : ℝ)

theorem card_le_range {K : Type} {A : Finset K} {f : K → ℕ} (hf : ∀ k ∈ A, f k ≤ m)
    (hi : Set.InjOn f A) : (A.card : ℝ) ≤ m + 1 := by
  have h := card_le_card_of_injOn f (t:=range (m+1)) (fun k hk =>
    mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (hf k hk)))) hi
  rw [card_range] at h
  exact_mod_cast h

theorem mem_grp {j : Cls} {s : Nm m} : s ∈ (num m).grp (objs m Y) j ↔
    s.2.val ∈ Y s.1 ∧ s.1 = j.1 ∧ par s.2.val = j.2 := by
  simp only [Obj.grp, objs, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  show (s.1, par s.2.val) = j ↔ _
  rw [Prod.ext_iff]

variable {c : ℝ}

/-- Spread on a label class. -/
theorem Lists.spread_label (h : Lists m Y c) (hc : 0 < c) (hm : 1 ≤ m) {i : Fin 3} (hi : i ≠ 2)
    (b : Bool) (p : Nm m → ℝ) :
    ∑ s ∈ (num m).grp (objs m Y) (i, b), ∑ t ∈ (num m).grp (objs m Y) (i, b), |p s - p t| ≤
      8/c * ∑ e ∈ rowsIn (objs m Y), |tot p e| := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  set G := (num m).grp (objs m Y) (i, b) with hG
  set R := rowsIn (objs m Y)
  set V := ∑ e ∈ R, |tot p e| with hV
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => abs_nonneg _
  let A : Finset (Nm m × Nm m × ℕ) := (G ×ˢ G ×ˢ range (m+1)).filter fun k =>
    k.1 ≠ k.2.1 ∧ k.2.2 ∈ piv Y i k.1.2.val k.2.1.2.val
  let r1 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    rowOf m i k.1.2.val ((k.1.2.val + k.2.2)/2)
  let r2 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    rowOf m i k.2.2 ((k.2.1.2.val + k.2.2)/2)
  let r3 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    rowOf m i k.2.1.2.val ((k.2.1.2.val + k.2.2)/2)
  let r4 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    rowOf m i k.2.2 ((k.1.2.val + k.2.2)/2)
  -- unpack a test
  have hA (k) (hk : k ∈ A) : k.1.1 = i ∧ k.2.1.1 = i ∧ k.1.2.val ∈ Y i ∧ k.2.1.2.val ∈ Y i ∧
      k.2.2 ∈ Y i ∧ k.2.2 % 2 = k.1.2.val % 2 ∧ k.2.2 % 2 = k.2.1.2.val % 2 ∧ k.1.2.val ≤ m ∧
      k.2.1.2.val ≤ m ∧ k.2.2 ≤ m ∧ (k.1.2.val + k.2.2)/2 ∈ Y (oth i) ∧
      (k.2.1.2.val + k.2.2)/2 ∈ Y (oth i) ∧ gap k.1.2.val k.2.2 / 2 ∈ Y 2 ∧
      gap k.2.1.2.val k.2.2 / 2 ∈ Y 2 := by
    obtain ⟨h1, _, h3⟩ := mem_filter.1 hk
    obtain ⟨hs, h1⟩ := mem_product.1 h1
    obtain ⟨ht, _⟩ := mem_product.1 h1
    obtain ⟨s1, s2, s3⟩ := mem_grp.1 hs
    obtain ⟨t1, t2, t3⟩ := mem_grp.1 ht
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := mem_filter.1 h3
    have s2' : k.1.1 = i := s2
    have t2' : k.2.1.1 = i := t2
    rw [s2'] at s1
    rw [t2'] at t1
    exact ⟨s2', t2', s1, t1, u1, u2, u2.trans (par_eq.1 (s3.trans t3.symm)), h.le _ _ s1,
      h.le _ _ t1, h.le _ _ u1, u3, u4, u5, u6⟩
  have hg1 {x u : ℕ} (hp : u % 2 = x % 2) : gap x ((x+u)/2) = gap x u / 2 := by
    unfold gap; omega
  have hg2 {x u : ℕ} (hp : u % 2 = x % 2) : gap u ((x+u)/2) = gap x u / 2 := by
    unfold gap; omega
  have hext (k) (hk : k ∈ A) (k') (hk' : k' ∈ A) (h1 : k.1.2.val = k'.1.2.val)
      (h2 : k.2.1.2.val = k'.2.1.2.val) (h3 : k.2.2 = k'.2.2) : k = k' := by
    obtain ⟨a1, a2, _⟩ := hA k hk
    obtain ⟨b1, b2, _⟩ := hA k' hk'
    exact Prod.ext (Prod.ext (a1.trans b1.symm) (Fin.ext h1))
      (Prod.ext (Prod.ext (a2.trans b2.symm) (Fin.ext h2)) h3)
  have hfib {f : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m} {g : Nm m × Nm m × ℕ → ℕ}
      (hg : ∀ k ∈ A, g k ≤ m)
      (hf : ∀ k ∈ A, ∀ k' ∈ A, f k = f k' → g k = g k' → k = k') (hR : ∀ k ∈ A, f k ∈ R) :
      ∑ k ∈ A, |tot p (f k)| ≤ (m+1) * V := by
    refine sum_fibre (F:=fun e => |tot p e|) hR (fun _ _ => abs_nonneg _) fun e _ A' hA' he => ?_
    exact card_le_range (f:=g) (fun k hk => hg k (hA' hk)) fun k hk k' hk' hg' =>
      hf k (hA' hk) k' (hA' hk') ((he k hk).trans (he k' hk').symm) hg'
  have s1 := hfib (f:=r1) (g:=fun k => k.2.1.2.val) (fun k hk => (hA k hk).2.2.2.2.2.2.2.2.1)
    (fun k hk k' hk' he ht => by
      obtain ⟨-, -, -, -, -, p1, p2, l1, l2, l3, -⟩ := hA k hk
      obtain ⟨-, -, -, -, -, q1, q2, n1, n2, n3, -⟩ := hA k' hk'
      obtain ⟨e1, e2⟩ := rowOf_inj l1 (by omega) n1 (by omega) he
      exact hext k hk k' hk' e1 ht (by omega))
    (fun k hk => by
      obtain ⟨-, -, a1, a2, a3, p1, p2, l1, l2, l3, m1, m2, d1, d2⟩ := hA k hk
      exact rowOf_mem hi l1 (by omega) a1 m1 (by rwa [hg1 p1]))
  have s2 := hfib (f:=r2) (g:=fun k => k.1.2.val) (fun k hk => (hA k hk).2.2.2.2.2.2.2.1)
    (fun k hk k' hk' he ht => by
      obtain ⟨-, -, -, -, -, p1, p2, l1, l2, l3, -⟩ := hA k hk
      obtain ⟨-, -, -, -, -, q1, q2, n1, n2, n3, -⟩ := hA k' hk'
      obtain ⟨e1, e2⟩ := rowOf_inj l3 (by omega) n3 (by omega) he
      exact hext k hk k' hk' ht (by omega) e1)
    (fun k hk => by
      obtain ⟨-, -, a1, a2, a3, p1, p2, l1, l2, l3, m1, m2, d1, d2⟩ := hA k hk
      exact rowOf_mem hi l3 (by omega) a3 m2 (by rwa [hg2 p2]))
  have s3 := hfib (f:=r3) (g:=fun k => k.1.2.val) (fun k hk => (hA k hk).2.2.2.2.2.2.2.1)
    (fun k hk k' hk' he ht => by
      obtain ⟨-, -, -, -, -, p1, p2, l1, l2, l3, -⟩ := hA k hk
      obtain ⟨-, -, -, -, -, q1, q2, n1, n2, n3, -⟩ := hA k' hk'
      obtain ⟨e1, e2⟩ := rowOf_inj l2 (by omega) n2 (by omega) he
      exact hext k hk k' hk' ht e1 (by omega))
    (fun k hk => by
      obtain ⟨-, -, a1, a2, a3, p1, p2, l1, l2, l3, m1, m2, d1, d2⟩ := hA k hk
      exact rowOf_mem hi l2 (by omega) a2 m2 (by rwa [hg1 p2]))
  have s4 := hfib (f:=r4) (g:=fun k => k.2.1.2.val) (fun k hk => (hA k hk).2.2.2.2.2.2.2.2.1)
    (fun k hk k' hk' he ht => by
      obtain ⟨-, -, -, -, -, p1, p2, l1, l2, l3, -⟩ := hA k hk
      obtain ⟨-, -, -, -, -, q1, q2, n1, n2, n3, -⟩ := hA k' hk'
      obtain ⟨e1, e2⟩ := rowOf_inj l3 (by omega) n3 (by omega) he
      exact hext k hk k' hk' (by omega) ht e1)
    (fun k hk => by
      obtain ⟨-, -, a1, a2, a3, p1, p2, l1, l2, l3, m1, m2, d1, d2⟩ := hA k hk
      exact rowOf_mem hi l3 (by omega) a3 m1 (by rwa [hg2 p1]))
  have hcm : 0 < c * m := by positivity
  refine (spread_of (A:=A) (st:=fun k => (k.1, k.2.1)) (G:=G) (p:=p) (g:=c*m)
    (cost:=fun k => |tot p (r1 k)| + |tot p (r2 k)| + |tot p (r3 k)| + |tot p (r4 k)|)
    (X:=4*((m+1)*V)) hcm (fun s hs t ht hne => ?_) (fun k hk => ?_) ?_).trans ?_
  · obtain ⟨a1, a2, a3⟩ := mem_grp.1 hs
    obtain ⟨b1, b2, b3⟩ := mem_grp.1 ht
    have a2' : s.1 = i := a2
    have b2' : t.1 = i := b2
    rw [a2'] at a1
    rw [b2'] at b1
    refine ⟨(piv Y i s.2.val t.2.val).image fun u => (s, t, u), fun k hk => ?_, fun k hk => ?_,
      (h.lab i hi _ a1 _ b1 (fun he => hne (Prod.ext (a2'.trans b2'.symm) (Fin.ext he)))
      (par_eq.1 (a3.trans b3.symm))).trans ?_⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hk
      have hu' := h.le _ _ (mem_filter.1 hu).1
      exact mem_filter.2 ⟨mem_product.2 ⟨hs, mem_product.2 ⟨ht,
        mem_range.2 (Nat.lt_succ_of_le hu')⟩⟩, hne, hu⟩
    · obtain ⟨u, _, rfl⟩ := mem_image.1 hk
      rfl
    rw [card_image_of_injective _ fun u u' he => congrArg (·.2.2) he]
  · obtain ⟨i1, i2, a1, a2, a3, p1, p2, l1, l2, l3, m1, m2, d1, d2⟩ := hA k hk
    have e1 : tot p (r1 k) = p k.1 + p (ob (oth i) ((k.1.2.val + k.2.2)/2)) +
        p (ob 2 (gap k.1.2.val k.2.2 / 2)) := by
      simp only [r1]
      rw [tot_rowOf hi, hg1 p1]
      nth_rewrite 1 [← i1]
      rw [ob_eta]
    have e2 : tot p (r2 k) = p (ob i k.2.2) + p (ob (oth i) ((k.2.1.2.val + k.2.2)/2)) +
        p (ob 2 (gap k.2.1.2.val k.2.2 / 2)) := by
      simp only [r2]
      rw [tot_rowOf hi, hg2 p2]
    have e3 : tot p (r3 k) = p k.2.1 + p (ob (oth i) ((k.2.1.2.val + k.2.2)/2)) +
        p (ob 2 (gap k.2.1.2.val k.2.2 / 2)) := by
      simp only [r3]
      rw [tot_rowOf hi, hg1 p2]
      nth_rewrite 1 [← i2]
      rw [ob_eta]
    have e4 : tot p (r4 k) = p (ob i k.2.2) + p (ob (oth i) ((k.1.2.val + k.2.2)/2)) +
        p (ob 2 (gap k.1.2.val k.2.2 / 2)) := by
      simp only [r4]
      rw [tot_rowOf hi, hg2 p1]
    show |p k.1 - p k.2.1| ≤ _
    have h5 : p k.1 - p k.2.1 = tot p (r1 k) + tot p (r2 k) + -tot p (r3 k) + -tot p (r4 k) := by
      rw [e1, e2, e3, e4]; ring
    rw [h5]
    refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add (abs_add _ _) ?_)) ?_)
      <;> rw [abs_neg]
  · simp only [sum_add_distrib]
    linarith only [s1, s2, s3, s4]
  · rw [div_le_iff₀ hcm]
    have h6 : 8/c*V*(c*m) = 8*m*V := by field_simp; ring
    rw [h6]
    nlinarith only [mul_nonneg hV0 (sub_nonneg.2 hm')]

/-- Spread on a length class. -/
theorem Lists.spread_len (h : Lists m Y c) (hc : 0 < c) (hc1 : c ≤ 1) (hm : 1 ≤ m)
    (b : Bool) (p : Nm m → ℝ) :
    ∑ s ∈ (num m).grp (objs m Y) (2, b), ∑ t ∈ (num m).grp (objs m Y) (2, b), |p s - p t| ≤
      40/c^2 * ∑ e ∈ rowsIn (objs m Y), |tot p e| := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  set G := (num m).grp (objs m Y) (2, b) with hG
  set R := rowsIn (objs m Y)
  set V := ∑ e ∈ R, |tot p e| with hV
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => abs_nonneg _
  let A : Finset (Nm m × Nm m × ℕ) := (G ×ˢ G ×ˢ range (m+1)).filter fun k =>
    k.1 ≠ k.2.1 ∧ k.2.2 ∈ Y 0 ∧ k.2.2 + k.1.2.val ∈ Y 1 ∧ k.2.2 + k.2.1.2.val ∈ Y 1
  let r1 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    (ob 0 k.2.2, ob 1 (k.2.2 + k.1.2.val), ob 2 k.1.2.val)
  let r2 : Nm m × Nm m × ℕ → Nm m × Nm m × Nm m := fun k =>
    (ob 0 k.2.2, ob 1 (k.2.2 + k.2.1.2.val), ob 2 k.2.1.2.val)
  let y12 : Nm m × Nm m × ℕ → Nm m × Nm m := fun k =>
    (ob 1 (k.2.2 + k.1.2.val), ob 1 (k.2.2 + k.2.1.2.val))
  have hA (k) (hk : k ∈ A) : k.1.1 = 2 ∧ k.2.1.1 = 2 ∧ k.1.2.val ∈ Y 2 ∧ k.2.1.2.val ∈ Y 2 ∧
      k.1.2.val % 2 = k.2.1.2.val % 2 ∧ k.2.2 ∈ Y 0 ∧ k.2.2 + k.1.2.val ∈ Y 1 ∧
      k.2.2 + k.2.1.2.val ∈ Y 1 ∧ k.2.2 + k.1.2.val ≤ m ∧ k.2.2 + k.2.1.2.val ≤ m := by
    obtain ⟨h1, _, h3, h4, h5⟩ := mem_filter.1 hk
    obtain ⟨hs, h1⟩ := mem_product.1 h1
    obtain ⟨ht, _⟩ := mem_product.1 h1
    obtain ⟨s1, s2, s3⟩ := mem_grp.1 hs
    obtain ⟨t1, t2, t3⟩ := mem_grp.1 ht
    have s2' : k.1.1 = 2 := s2
    have t2' : k.2.1.1 = 2 := t2
    rw [s2'] at s1
    rw [t2'] at t1
    exact ⟨s2', t2', s1, t1, par_eq.1 (s3.trans t3.symm), h3, h4, h5, h.le _ _ h4, h.le _ _ h5⟩
  have hext (k) (hk : k ∈ A) (k') (hk' : k' ∈ A) (h1 : k.1.2.val = k'.1.2.val)
      (h2 : k.2.1.2.val = k'.2.1.2.val) (h3 : k.2.2 = k'.2.2) : k = k' := by
    obtain ⟨a1, a2, _⟩ := hA k hk
    obtain ⟨b1, b2, _⟩ := hA k' hk'
    exact Prod.ext (Prod.ext (a1.trans b1.symm) (Fin.ext h1))
      (Prod.ext (Prod.ext (a2.trans b2.symm) (Fin.ext h2)) h3)
  have s1 : ∑ k ∈ A, |tot p (r1 k)| ≤ (m+1) * V := by
    refine sum_fibre (F:=fun e => |tot p e|) (fun k hk => ?_) (fun _ _ => abs_nonneg _)
      fun e _ A' hA' hf => card_le_range (f:=fun k => k.2.1.2.val) (fun k hk => ?_)
        fun k hk k' hk' he => ?_
    · obtain ⟨-, -, a1, a2, _, a3, a4, a5, l1, l2⟩ := hA k hk
      exact row_mem (by omega) l1 (by unfold gap; omega) a3 a4 a1
    · have := (hA k (hA' hk)).2.2.2.2.2.2.2.2.2
      show k.2.1.2.val ≤ m
      omega
    · have h1 := hA' hk
      have h1' := hA' hk'
      have h3 := (hf k hk).trans (hf k' hk').symm
      have l1 := (hA k h1).2.2.2.2.2.2.2.2.1
      have l2 := (hA k' h1').2.2.2.2.2.2.2.2.1
      exact hext k h1 k' h1' (ob_inj (by omega) (by omega) (congrArg (·.2.2) h3)) he
        (ob_inj (by omega) (by omega) (congrArg Prod.fst h3))
  have s2 : ∑ k ∈ A, |tot p (r2 k)| ≤ (m+1) * V := by
    refine sum_fibre (F:=fun e => |tot p e|) (fun k hk => ?_) (fun _ _ => abs_nonneg _)
      fun e _ A' hA' hf => card_le_range (f:=fun k => k.1.2.val) (fun k hk => ?_)
        fun k hk k' hk' he => ?_
    · obtain ⟨-, -, a1, a2, _, a3, a4, a5, l1, l2⟩ := hA k hk
      exact row_mem (by omega) l2 (by unfold gap; omega) a3 a5 a2
    · have := (hA k (hA' hk)).2.2.2.2.2.2.2.2.1
      show k.1.2.val ≤ m
      omega
    · have h1 := hA' hk
      have h1' := hA' hk'
      have h3 := (hf k hk).trans (hf k' hk').symm
      have l1 := (hA k h1).2.2.2.2.2.2.2.2.2
      have l2 := (hA k' h1').2.2.2.2.2.2.2.2.2
      exact hext k h1 k' h1' he (ob_inj (by omega) (by omega) (congrArg (·.2.2) h3))
        (ob_inj (by omega) (by omega) (congrArg Prod.fst h3))
  have s3 : ∑ k ∈ A, |p (y12 k).1 - p (y12 k).2| ≤ (m+1) * (2*(8/c*V)) := by
    rw [← sum_fiberwise A fun k => par (k.2.2 + k.1.2.val)]
    have h1 (b' : Bool) : ∑ k ∈ A.filter (fun k => par (k.2.2 + k.1.2.val) = b'),
        |p (y12 k).1 - p (y12 k).2| ≤ (m+1) * (8/c*V) := by
      refine (sum_fibre (F:=fun z : Nm m × Nm m => |p z.1 - p z.2|) (D:=m+1)
        (B:=(num m).grp (objs m Y) (1, b') ×ˢ (num m).grp (objs m Y) (1, b')) (fun k hk => ?_)
        (fun _ _ => abs_nonneg _) fun e _ A' hA' hf =>
          card_le_range (f:=fun k => k.2.2) (fun k hk => ?_) fun k hk k' hk' he => ?_).trans ?_
      · obtain ⟨hk, hb⟩ := mem_filter.1 hk
        obtain ⟨-, -, a1, a2, a6, a3, a4, a5, l1, l2⟩ := hA k hk
        refine mem_product.2 ⟨mem_grp.2 ⟨?_, rfl, ?_⟩, mem_grp.2 ⟨?_, rfl, ?_⟩⟩
        · show (ob 1 (k.2.2 + k.1.2.val) : Nm m).2.val ∈ Y 1
          rwa [ob_val l1]
        · show par (ob 1 (k.2.2 + k.1.2.val) : Nm m).2.val = b'
          rwa [ob_val l1]
        · show (ob 1 (k.2.2 + k.2.1.2.val) : Nm m).2.val ∈ Y 1
          rwa [ob_val l2]
        · show par (ob 1 (k.2.2 + k.2.1.2.val) : Nm m).2.val = b'
          rw [ob_val l2, ← hb, par_eq]
          omega
      · have := (hA k (mem_filter.1 (hA' hk)).1).2.2.2.2.2.2.2.2.1
        show k.2.2 ≤ m
        omega
      · have h1 := (mem_filter.1 (hA' hk)).1
        have h1' := (mem_filter.1 (hA' hk')).1
        have h3 := (hf k hk).trans (hf k' hk').symm
        obtain ⟨-, -, -, -, -, -, -, -, l1, l2⟩ := hA k h1
        obtain ⟨-, -, -, -, -, -, -, -, l3, l4⟩ := hA k' h1'
        have e1 := ob_inj l1 l3 (congrArg Prod.fst h3)
        have e2 := ob_inj l2 l4 (congrArg Prod.snd h3)
        have he' : k.2.2 = k'.2.2 := he
        exact hext k h1 k' h1' (by omega) (by omega) he'
      · rw [sum_product]
        exact mul_le_mul_of_nonneg_left (h.spread_label hc hm (by decide) b' p) (by positivity)
    refine (sum_le_sum fun b' _ => h1 b').trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hcm : 0 < c * m := by positivity
  refine (spread_of (A:=A) (st:=fun k => (k.1, k.2.1)) (G:=G) (p:=p) (g:=c*m)
    (cost:=fun k => |tot p (r1 k)| + |tot p (r2 k)| + |p (y12 k).1 - p (y12 k).2|)
    (X:=(m+1)*V + (m+1)*V + (m+1)*(2*(8/c*V))) hcm (fun s hs t ht hne => ?_)
    (fun k hk => ?_) ?_).trans ?_
  · obtain ⟨a1, a2, a3⟩ := mem_grp.1 hs
    obtain ⟨b1, b2, b3⟩ := mem_grp.1 ht
    have a2' : s.1 = 2 := a2
    have b2' : t.1 = 2 := b2
    rw [a2'] at a1
    rw [b2'] at b1
    refine ⟨((Y 0).filter fun a => a + s.2.val ∈ Y 1 ∧ a + t.2.val ∈ Y 1).image fun u => (s, t, u),
      fun k hk => ?_, fun k hk => ?_,
      (h.len _ a1 _ b1 (fun he => hne (Prod.ext (a2'.trans b2'.symm) (Fin.ext he)))
      (par_eq.1 (a3.trans b3.symm))).trans ?_⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hk
      obtain ⟨u1, u2, u3⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨mem_product.2 ⟨hs, mem_product.2 ⟨ht,
        mem_range.2 (Nat.lt_succ_of_le (h.le _ _ u1))⟩⟩, hne, u1, u2, u3⟩
    · obtain ⟨u, _, rfl⟩ := mem_image.1 hk
      rfl
    rw [card_image_of_injective _ fun u u' he => congrArg (·.2.2) he]
  · obtain ⟨i1, i2, _⟩ := hA k hk
    have e1 : (ob 2 k.1.2.val : Nm m) = k.1 := by rw [← i1, ob_eta]
    have e2 : (ob 2 k.2.1.2.val : Nm m) = k.2.1 := by rw [← i2, ob_eta]
    have h5 : p k.1 - p k.2.1 = tot p (r1 k) + -tot p (r2 k) +
        -(p (y12 k).1 - p (y12 k).2) := by
      simp only [tot, r1, r2, y12, e1, e2]; ring
    show |p k.1 - p k.2.1| ≤ _
    rw [h5]
    refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add le_rfl ?_)) ?_)
      <;> rw [abs_neg]
  · simp only [sum_add_distrib]
    exact add_le_add (add_le_add s1 s2) s3
  · rw [div_le_iff₀ hcm]
    have h6 : 40/c^2*V*(c*m) = 40*m*(V/c) := by field_simp; ring
    have h7 : 8/c*V = 8*(V/c) := by ring
    have h8 : V ≤ V/c := by rw [le_div_iff₀ hc]; exact mul_le_of_le_one_right hV0 hc1
    rw [h6, h7]
    have h9 : 0 ≤ V/c := hV0.trans h8
    nlinarith only [mul_nonneg h9 (sub_nonneg.2 hm'), mul_le_mul_of_nonneg_left h8
      (by positivity : (0:ℝ) ≤ m+1), h9]

end LargeTrees.Rows

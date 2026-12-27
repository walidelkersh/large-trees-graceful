import LargeTrees.Rows.Choose
import LargeTrees.Rows.Stock

/-!
# Lemma `rows`, deterministic half

`tile`: number sets `X` (parents, labels, lengths) of equal size and even combined sum split into
rows `(a, y, |a - y|)`, once their ordinary parts have the counts of `Lists`, every object has
linearly many completions, and near-perfect row weights exist after deleting any few objects.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m : ℕ} {X Y : Fin 3 → Finset ℕ} {c : ℝ}

/-- Few tests are hit by a small set. -/
theorem survivors {K S : Type} [DecidableEq S] {A : Finset K} {f : K → Finset S} {D : ℕ}
    (hD : ∀ s, ∀ A' ⊆ A, (∀ k ∈ A', s ∈ f k) → A'.card ≤ D) (W : Finset S) :
    (A.card : ℝ) - W.card * D ≤ ((A.filter fun k => Disjoint W (f k)).card : ℝ) := by
  have h1 : A ⊆ (A.filter fun k => Disjoint W (f k)) ∪
      W.biUnion fun s => A.filter fun k => s ∈ f k := fun k hk => by
    by_cases h : Disjoint W (f k)
    · exact mem_union_left _ (mem_filter.2 ⟨hk, h⟩)
    · obtain ⟨s, hs, hs'⟩ := not_disjoint_iff.1 h
      exact mem_union_right _ (mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨hk, hs'⟩⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ D fun s _ =>
      hD s _ (filter_subset _ _) fun k hk => (mem_filter.1 hk).2)) _))
  rw [smul_eq_mul] at h2
  have h3 : (A.card : ℝ) ≤ (A.filter fun k => Disjoint W (f k)).card + W.card * D := by
    exact_mod_cast h2
  linarith only [h3]

/-- Numbers left after deleting the objects in `W`. -/
def del (m : ℕ) (Y : Fin 3 → Finset ℕ) (W : Finset (Nm m)) (i : Fin 3) : Finset ℕ :=
  (Y i).filter fun x => (ob i x : Nm m) ∉ W

theorem objs_del (W : Finset (Nm m)) : objs m (del m Y W) = objs m Y \ W := by
  ext s
  simp only [objs, del, mem_filter, mem_univ, true_and, mem_sdiff, ob_eta]

/-- The counts survive small deletions. -/
theorem Lists.del (h : Lists m Y c) {W : Finset (Nm m)} (hm : 1 ≤ m)
    (hW : 8 * (W.card : ℝ) ≤ c * m) : Lists m (del m Y W) (c/2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hW0 : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
  have hsub (i) : Rows.del m Y W i ⊆ Y i := filter_subset _ _
  refine ⟨fun i x hx => h.le i x (hsub i hx), fun h0 => h.pos (hsub _ h0), fun i b => ?_,
    fun i hi s hs t ht hne hp => ?_, fun s hs t ht hne hp => ?_, fun θ => ?_⟩
  · have h1 := survivors (A:=(Y i).filter fun x => par x = b) (f:=fun x => {(ob i x : Nm m)}) (D:=1)
      (fun s A' hA' hs => by
        refine (card_le_card (t:={s.2.val}) fun x hx => ?_).trans (by simp)
        have hx' := h.le _ _ (mem_filter.1 (hA' hx)).1
        exact mem_singleton.2 (ob_eq hx' (mem_singleton.1 (hs x hx))).2.symm) W
    have h2 : (((Y i).filter fun x => par x = b).filter fun x => Disjoint W {(ob i x : Nm m)}) ⊆
        (Rows.del m Y W i).filter fun x => par x = b := fun x hx => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      obtain ⟨h5, h6⟩ := mem_filter.1 h3
      exact mem_filter.2 ⟨mem_filter.2 ⟨h5, disjoint_singleton_right.1 h4⟩, h6⟩
    have h3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h2)
    have h4 := h.cls i b
    push_cast at h1
    linarith only [h1, h3, h4, hW, hW0]
  · have hs' := h.le _ _ (hsub _ hs)
    have ht' := h.le _ _ (hsub _ ht)
    have h1 := survivors (A:=piv Y i s t) (f:=fun u => (swL m i s t u).toFinset) (D:=4)
      (fun v A' hA' hv => piv_deg hi hs' ht' hp (fun u hu =>
        ⟨h.le _ _ (mem_filter.1 (hA' hu)).1, (mem_filter.1 (hA' hu)).2.1⟩) hv) W
    have h2 : ((piv Y i s t).filter fun u => Disjoint W (swL m i s t u).toFinset) ⊆
        piv (Rows.del m Y W) i s t := fun u hu => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hu
      obtain ⟨u1, u2, u3, u4, u5, u6⟩ := mem_filter.1 h3
      have h5 (v : Nm m) (hv : v ∈ swL m i s t u) : v ∉ W := fun hW =>
        disjoint_left.1 h4 hW (List.mem_toFinset.2 hv)
      exact mem_filter.2 ⟨mem_filter.2 ⟨u1, h5 _ (by simp [swL])⟩, u2,
        mem_filter.2 ⟨u3, h5 _ (by simp [swL])⟩, mem_filter.2 ⟨u4, h5 _ (by simp [swL])⟩,
        mem_filter.2 ⟨u5, h5 _ (by simp [swL])⟩, mem_filter.2 ⟨u6, h5 _ (by simp [swL])⟩⟩
    have h3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h2)
    have h4 := h.lab i hi s (hsub _ hs) t (hsub _ ht) hne hp
    push_cast at h1
    linarith only [h1, h3, h4, hW, hW0]
  · have h1 := survivors (A:=(Y 0).filter fun a => a + s ∈ Y 1 ∧ a + t ∈ Y 1)
      (f:=fun a => ({ob 0 a, ob 1 (a+s), ob 1 (a+t)} : Finset (Nm m))) (D:=3)
      (fun v A' hA' hv => by
        refine (card_le_card (t:={v.2.val, v.2.val - s, v.2.val - t}) fun a ha => ?_).trans
          card_le_three
        have h1 := hv a ha
        obtain ⟨-, l1, l2⟩ := mem_filter.1 (hA' ha)
        have l1 := h.le _ _ l1
        have l2 := h.le _ _ l2
        simp only [mem_insert, mem_singleton] at h1 ⊢
        rcases h1 with h1 | h1 | h1
        · have := (ob_eq (by omega) h1).2; omega
        · have := (ob_eq l1 h1).2; omega
        · have := (ob_eq l2 h1).2; omega) W
    have h2 : (((Y 0).filter fun a => a + s ∈ Y 1 ∧ a + t ∈ Y 1).filter fun a =>
        Disjoint W ({ob 0 a, ob 1 (a+s), ob 1 (a+t)} : Finset (Nm m))) ⊆
        (Rows.del m Y W 0).filter fun a => a + s ∈ Rows.del m Y W 1 ∧ a + t ∈ Rows.del m Y W 1 :=
      fun a ha => by
        obtain ⟨h3, h4⟩ := mem_filter.1 ha
        obtain ⟨u1, u2, u3⟩ := mem_filter.1 h3
        have h5 (v : Nm m) (hv : v ∈ ({ob 0 a, ob 1 (a+s), ob 1 (a+t)} : Finset (Nm m))) :
          v ∉ W := fun hW => disjoint_left.1 h4 hW hv
        exact mem_filter.2 ⟨mem_filter.2 ⟨u1, h5 _ (by simp)⟩, mem_filter.2 ⟨u2, h5 _ (by simp)⟩,
          mem_filter.2 ⟨u3, h5 _ (by simp)⟩⟩
    have h3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h2)
    have h4 := h.len s (hsub _ hs) t (hsub _ ht) hne hp
    push_cast at h1
    linarith only [h1, h3, h4, hW, hW0]
  · have h1 := survivors (A:=(Y 0 ×ˢ Y 1).filter fun z =>
      par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2) (f:=rw2 m) (D:=2*m+2)
      (fun v A' hA' hv => row_deg (fun z hz => by
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 (hA' hz)).1
        exact ⟨h.le _ _ h1, h.le _ _ h2⟩) hv) W
    have h2 : (((Y 0 ×ˢ Y 1).filter fun z => par z.1 = θ.1 ∧ par z.2 = θ.2 ∧
        gap z.1 z.2 ∈ Y 2).filter fun z => Disjoint W (rw2 m z)) ⊆
        (Rows.del m Y W 0 ×ˢ Rows.del m Y W 1).filter fun z =>
          par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Rows.del m Y W 2 := fun z hz => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hz
      obtain ⟨h5, u1, u2, u3⟩ := mem_filter.1 h3
      obtain ⟨h6, h7⟩ := mem_product.1 h5
      have h5 (v : Nm m) (hv : v ∈ rw2 m z) : v ∉ W := fun hW => disjoint_left.1 h4 hW hv
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨h6, h5 _ (by simp [rw2, tri])⟩,
        mem_filter.2 ⟨h7, h5 _ (by simp [rw2, tri])⟩⟩, u1, u2,
        mem_filter.2 ⟨u3, h5 _ (by simp [rw2, tri])⟩⟩
    have h3 : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_le_card h2)
    have h4 := h.row θ
    push_cast at h1
    have h5 := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α:=ℝ) m)
    have h6 : (W.card:ℝ) * (2*m+2) ≤ W.card * (4*m) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm']) hW0
    nlinarith only [h1, h3, h4, h5, h6]

theorem objs_grp_card (i : Fin 3) (hX : ∀ i, ∀ x ∈ X i, x ≤ m) (p : ℕ → Prop)
    [DecidablePred p] :
    ((objs m X).filter fun s => s.1 = i ∧ p s.2.val).card = ((X i).filter p).card := by
  symm
  refine card_bij (fun x _ => ob i x) (fun x hx => ?_) (fun x hx y hy he => ?_) fun s hs => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨(mem_objs (hX _ _ h1)).2 h1, rfl, ?_⟩
    rwa [ob_val (hX _ _ h1)]
  · exact ob_inj (hX _ _ (mem_filter.1 hx).1) (hX _ _ (mem_filter.1 hy).1) he
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hs
    have h4 : s.2.val ∈ X s.1 := (mem_filter.1 h1).2
    rw [h2] at h4
    exact ⟨s.2.val, mem_filter.2 ⟨h4, h3⟩, by subst h2; exact ob_eta s⟩

/-- Equal sizes and even combined sum are the balance condition. -/
theorem balanced_objs (hX : ∀ i, ∀ x ∈ X i, x ≤ m) (size : ∀ i, (X i).card = (X 0).card)
    (even : (∑ i, ∑ x ∈ X i, x) % 2 = 0) : Balanced ((num m).cnt (objs m X).val) := by
  have h1 (i : Fin 3) (b : Bool) : (num m).cnt (objs m X).val (i, b) =
      ((X i).filter fun x => par x = b).card := by
    rw [cnt_finset]
    refine Eq.trans ?_ (objs_grp_card i hX fun x => par x = b)
    refine congrArg card (filter_congr fun s _ => ?_)
    show ((s.1, par s.2.val) : Cls) = (i, b) ↔ _
    rw [Prod.ext_iff]
  have h2 (i : Fin 3) : ((X i).filter fun x => par x = false).card +
      ((X i).filter fun x => par x = true).card = (X i).card := by
    rw [add_comm, ← filter_card_add_filter_neg_card_eq_card (s:=X i) (fun x => par x = true)]
    congr 2
    exact filter_congr fun x _ => by simp
  have h3 (i : Fin 3) : (∑ x ∈ X i, x) % 2 = ((X i).filter fun x => par x = true).card % 2 := by
    rw [sum_nat_mod, card_filter]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold par
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  rw [Fin.sum_univ_three] at even
  have e0 := h3 0
  have e1 := h3 1
  have e2 := h3 2
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h1, h1, h1, h2, h2, size 1]
  · rw [h1, h1, h1, h1, h2, h2, size 2]
  · rw [h1, h1, h1]
    omega

theorem Obj.Frac.mono {S : Type} [DecidableEq S] [Fintype S] {O : Obj S} {E : Finset S}
    {w : S × S × S → ℝ} {q q' : ℝ} (h : O.Frac E w q) (hq : q ≤ q') : O.Frac E w q' :=
  ⟨h.nn, h.row, h.load, fun u v huv => (h.link u v huv).trans hq⟩

/-- Near-perfect row weights after deleting the objects in `W`. -/
structure Near (m : ℕ) (X Y : Fin 3 → Finset ℕ) (W : Finset (Nm m)) (w : Nm m × Nm m × Nm m → ℝ)
    (r B δ : ℝ) : Prop where
  nn : ∀ e, 0 ≤ w e
  le : ∀ e, w e ≤ B/m
  row : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ objs m X \ W
  floor : ∀ e ∈ rowsIn (objs m Y \ W), r/m ≤ w e
  exact_ : ∀ s ∈ objs m X \ W, s ∉ objs m Y → load tri w s = 1
  near : ∀ s ∈ objs m Y \ W, |1 - load tri w s| ≤ δ

/-- Constant of the correction for lists of density `c`. -/
def stabL (c : ℝ) : ℝ := stab (c/2) (40/(c/2)^2)

/-- **Lemma `rows`, deterministic half.** The deletion budget `g` is as small as the caller wants. -/
theorem tile {c c' r B g : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 0 < c') (hr : 0 < r) (hB : 0 ≤ B)
    (hg : 0 < g) (hgc : g ≤ c/8) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ X Y : Fin 3 → Finset ℕ, Lists m Y c → (∀ i, Y i ⊆ X i) →
      (∀ i, i ≠ 2 → Y i = X i) → (∀ x ∈ X 2, x ≤ m) → (∀ i, (X i).card = (X 0).card) →
      (∑ i, ∑ x ∈ X i, x) % 2 = 0 →
      (∀ i, i ≠ 2 → ∀ x ∈ Y i, c' * m ≤ (((Y (oth i)).filter fun y => gap x y ∈ Y 2).card : ℝ)) →
      (∀ d ∈ X 2, c' * m ≤ (((Y 0).filter fun x => x + d ∈ Y 1).card : ℝ)) →
      (∀ W ⊆ objs m Y, (W.card : ℝ) ≤ g * m →
        ∃ w δ, 0 ≤ δ ∧ δ * stabL c ≤ r ∧ Near m X Y W w r B δ) →
      (objs m X).val ∈ (num m).T := by
  obtain ⟨a, ha, ha1, ha2, ha3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ c'/2 ∧ a ≤ c/4 :=
    ⟨min (c'/2) (c/4), lt_min (by positivity) (by positivity),
      (min_le_right _ _).trans (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨γ, hγ, hγ1, hγc⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ γ * 1000000 = g :=
    ⟨g/1000000, by positivity, by linarith, by ring⟩
  obtain ⟨b, hb, hbd⟩ : ∃ b : ℝ, 0 < b ∧ γ^3*a/2 = b := ⟨_, by positivity, rfl⟩
  obtain ⟨q, hq, n₀, hcomp⟩ := complete (c:=b/1200) (by positivity)
  obtain ⟨m₁, hQ⟩ := exists_Q hγ hγ1 ha ha1
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (200/b + 64/c + (2*B + 2*r)/q + 2*n₀/c)
  refine ⟨max m₁ (max m₂ 1), fun m hm X Y hL hYX hXY hX2 size even lab len near => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right m₂ 1).trans ((le_max_right _ _).trans hm)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := one_pos.trans_le hm'
  have hmm : 200/b + 64/c + (2*B + 2*r)/q + 2*n₀/c ≤ m :=
    hm₂.trans (by exact_mod_cast (le_max_left m₂ 1).trans ((le_max_right _ _).trans hm))
  have t1 : 0 ≤ 200/b := by positivity
  have t2 : 0 ≤ 64/c := by positivity
  have t3 : 0 ≤ (2*B + 2*r)/q := by positivity
  have t4 : 0 ≤ 2*n₀/c := by positivity
  have hbm : 200 ≤ b*m := by
    rw [mul_comm]; exact (div_le_iff₀ hb).1 (by linarith only [hmm, t2, t3, t4])
  have hcm : 64 ≤ c*m := by
    rw [mul_comm]; exact (div_le_iff₀ hc).1 (by linarith only [hmm, t1, t3, t4])
  have hqm : 2*B + 2*r ≤ m*q := (div_le_iff₀ hq).1 (by linarith only [hmm, t1, t2, t4])
  have hnm : 2*n₀ ≤ m*c := (div_le_iff₀ hc).1 (by linarith only [hmm, t1, t2, t3])
  have hX (i) (x) (hx : x ∈ X i) : x ≤ m := by
    by_cases hi : i = 2
    · subst hi; exact hX2 x hx
    · exact hL.le i x (hXY i hi ▸ hx)
  have hIE : objs m Y ⊆ objs m X := fun s hs =>
    mem_filter.2 ⟨mem_univ _, hYX _ (mem_filter.1 hs).2⟩
  -- the families of completions
  have hth (s : ↥(objs m X)) : ∃ 𝓐, Fam (objs m Y) 𝓐 2 (Done m s.val) ∧ c' * m ≤ 𝓐.card := by
    obtain ⟨⟨i, x⟩, hs⟩ := s
    have hx : x.val ∈ X i := (mem_filter.1 hs).2
    have he : (ob i x.val : Nm m) = (i, x) := ob_eta (i, x)
    by_cases hi : i = 2
    · subst hi
      have h1 := len_fam (d:=x.val) hL.le (len _ hx)
      rwa [he] at h1
    · have h1 := label_fam hL.le hi (hX _ _ hx) (lab i hi _ (hXY i hi ▸ hx))
      rwa [he] at h1
  choose Ft hFt hFt' using hth
  choose Fr hFr hFr' using hL.row_fam
  let Fc : Cls → Finset (Finset (Nm m)) := fun j =>
    ((num m).grp (objs m Y) j).image fun s => {s}
  let 𝓐 : ↥(objs m X) ⊕ (Bool × Bool) ⊕ Cls → Finset (Finset (Nm m)) :=
    Sum.elim Ft (Sum.elim Fr Fc)
  let D : ↥(objs m X) ⊕ (Bool × Bool) ⊕ Cls → ℕ :=
    Sum.elim (fun _ => 2) (Sum.elim (fun _ => 2*m+2) fun _ => 1)
  have hNm : Fintype.card (Nm m) = 3*(m+1) := by simp [Nm]
  have hcardX : (objs m X).card ≤ 3*(m+1) := (card_le_univ _).trans hNm.le
  have hcardX' : ((objs m X).card : ℝ) ≤ 3*(m+1) := by exact_mod_cast hcardX
  obtain ⟨Q₀, hQ₀, hsurv⟩ := hQ m ((le_max_left _ _).trans hm) (Nm m)
    (↥(objs m X) ⊕ (Bool × Bool) ⊕ Cls) (by rw [hNm]; push_cast; linarith only [hm'])
    (by
      simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      push_cast
      linarith only [hcardX', hm']) 𝓐 D
    (by
      rintro (s | θ | j) X hX
      · exact (hFt s).small X hX
      · exact (hFr θ).small X hX
      · obtain ⟨s, _, rfl⟩ := mem_image.1 hX
        simp)
    (by
      rintro (s | θ | j)
      · exact (hFt s).deg
      · exact (hFr θ).deg
      · intro s 𝓑 hB hs
        refine (card_le_card (t:={{s}}) fun X hX => ?_).trans (by simp [D])
        obtain ⟨t, _, rfl⟩ := mem_image.1 (hB hX)
        rw [mem_singleton.1 (hs _ hX)]
        exact mem_singleton_self _)
    (by rintro (s | θ | j) <;> simp [D])
    (by
      rintro (s | θ | j)
      · have h1 := mul_le_mul_of_nonneg_right ha2 hm0.le
        have h2 : c' * m ≤ ((𝓐 (.inl s)).card : ℝ) := hFt' s
        show a*m*((2:ℕ):ℝ) ≤ _
        push_cast
        linarith only [h1, h2]
      · have h2 : c * (m:ℝ)^2 ≤ ((𝓐 (.inr (.inl θ))).card : ℝ) := hFr' θ
        show a*m*((2*m+2:ℕ):ℝ) ≤ _
        push_cast
        have h3 : a*m*(2*m+2) ≤ a*m*(4*m) :=
          mul_le_mul_of_nonneg_left (by linarith only [hm']) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right ha3 (sq_nonneg (m:ℝ))
        nlinarith only [h2, h3, h4]
      · have h2 : c * m ≤ ((𝓐 (.inr (.inr j))).card : ℝ) := by
          show c * m ≤ ((((num m).grp (objs m Y) j).image fun s => ({s} : Finset (Nm m))).card : ℝ)
          rw [card_image_of_injective _ singleton_injective]
          exact (hL.solid hc hc1 hm1).cls j
        show a*m*((1:ℕ):ℝ) ≤ _
        push_cast
        have h3 := mul_le_mul_of_nonneg_right ha3 hm0.le
        nlinarith only [h2, h3, hcm])
  rw [hbd] at hsurv
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : ℕ, (κ:ℝ) ≤ b*m/2 ∧ b*m/2 < κ + 1 :=
    ⟨⌊b*m/2⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, (l:ℝ) ≤ b*m/100 ∧ b*m/100 < l + 1 :=
    ⟨⌊b*m/100⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hκl : 30*l ≤ κ := by
    have : (30*l:ℝ) ≤ κ := by linarith only [hl1, hκ2, hbm]
    exact_mod_cast this
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = Q₀ ∩ objs m Y := ⟨_, rfl⟩
  have hQI : Q ⊆ objs m Y := hQd ▸ inter_subset_right
  have hQc : (Q.card : ℝ) ≤ 7*γ*m :=
    (Nat.cast_le.2 (card_le_card (hQd ▸ inter_subset_left))).trans hQ₀
  have hsup {𝓑 : Finset (Finset (Nm m))} {d : ℕ} {Φ : Finset (Nm m) → Prop} (hd : 1 ≤ d)
      (hF : Fam (Q₀ ∩ objs m Y) 𝓑 d Φ) (hc : b*m*d ≤ 𝓑.card) : Supply Q κ Φ := by
    have h1 := hF.supply (W:=∅) (k:=κ) (by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      have h2 : ((κ * d : ℕ) : ℝ) < 𝓑.card := by
        push_cast
        have h3 := mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg (α:=ℝ) d)
        have h4 : 0 < b*m*d := by positivity
        linarith only [h3, h4, hc]
      simpa using (by exact_mod_cast h2 : κ * d < 𝓑.card))
    rwa [sdiff_empty, ← hQd] at h1
  have thrQ (s) (hs : s ∈ objs m X) : Supply Q κ fun X => X.card = 2 ∧ {s} + X.val ∈ (num m).T := by
    obtain ⟨𝓑, h1, h2, h3⟩ := hsurv (.inl ⟨s, hs⟩)
    exact hsup (d:=2) (by norm_num) ((hFt ⟨s, hs⟩).restrict h1 h2) h3
  have rowQ (θ) : Supply Q κ ((num m).Typed θ) := by
    obtain ⟨𝓑, h1, h2, h3⟩ := hsurv (.inr (.inl θ))
    exact hsup (d:=2*m+2) (by omega) ((hFr θ).restrict h1 h2) h3
  have clsQ (j) : b*m ≤ (((num m).grp Q j).card : ℝ) := by
    obtain ⟨𝓑, h1, h2, h3⟩ := hsurv (.inr (.inr j))
    have h3' : b*m ≤ 𝓑.card := by simpa [D] using h3
    refine h3'.trans (Nat.cast_le.2 ?_)
    refine (card_le_card (t:=((num m).grp Q j).image fun s => {s}) fun X hX => ?_).trans
      card_image_le
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (h1 hX)
    obtain ⟨h4, h5⟩ := mem_filter.1 hs
    refine mem_image_of_mem _ (mem_filter.2 ⟨?_, h5⟩)
    rw [hQd]
    exact mem_inter.2 ⟨singleton_subset_iff.1 (h2 _ hX), h4⟩
  -- the other reserve class
  have hRj (j : Cls) : ∃ Z ⊆ (num m).grp (objs m Y) j \ Q, Z.card = 2*((num m).grp Q j).card := by
    refine exists_subset_card_eq ?_
    have h1 := le_card_sdiff Q ((num m).grp (objs m Y) j)
    have h2 := (hL.solid hc hc1 hm1).cls j
    have h3 : (((num m).grp Q j).card : ℝ) ≤ Q.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have h4 : ((3 * Q.card : ℕ) : ℝ) ≤ ((num m).grp (objs m Y) j).card := by
      push_cast
      nlinarith only [h2, hQc, hγc, hm0, mul_pos hγ hm0, mul_le_mul_of_nonneg_right hgc hm0.le,
        mul_pos hc hm0]
    have h5 : 3 * Q.card ≤ ((num m).grp (objs m Y) j).card := by exact_mod_cast h4
    have h6 : ((num m).grp Q j).card ≤ Q.card := by exact_mod_cast h3
    omega
  choose Rj hRj1 hRj2 using hRj
  obtain ⟨R, hRd⟩ : ∃ R, R = univ.biUnion Rj := ⟨_, rfl⟩
  have hRgrp (j) : (num m).grp R j = Rj j := by
    ext s
    simp only [Obj.grp, hRd, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', hj'⟩, h⟩
      have h1 : (num m).cls s = j' := (mem_filter.1 (mem_sdiff.1 (hRj1 j' hj')).1).2
      rwa [← h, h1]
    · intro h
      exact ⟨⟨j, h⟩, (mem_filter.1 (mem_sdiff.1 (hRj1 j h)).1).2⟩
  have hRI : R ⊆ objs m Y := by
    rw [hRd]
    exact biUnion_subset.2 fun j _ => (hRj1 j).trans (sdiff_subset.trans (filter_subset _ _))
  have hRQ : Disjoint R Q := by
    rw [hRd, disjoint_biUnion_left]
    exact fun j _ => disjoint_of_subset_left (hRj1 j) sdiff_disjoint
  have hRc : R.card = 2*Q.card := by
    rw [← card_grp (O:=num m) R, ← card_grp (O:=num m) Q, mul_sum]
    exact sum_congr rfl fun j _ => by rw [hRgrp, hRj2]
  have hRQc : (((R ∪ Q).card : ℕ) : ℝ) ≤ 21*γ*m := by
    rw [card_union_of_disjoint hRQ, hRc]
    push_cast
    linarith only [hQc]
  have hkc : ((2600*(R.card + Q.card) : ℕ) : ℝ) ≤ 54600*γ*m := by
    rw [hRc]
    push_cast
    linarith only [hQc]
  have hγm : γ*m*1000000 = g*m := by rw [← hγc]; ring
  have hgm : g*m ≤ c*m/8 := by linarith only [mul_le_mul_of_nonneg_right hgc hm0.le]
  have hst := hL.stock (W:=R ∪ Q) (k:=2600*(R.card + Q.card)) hm1
    (by linarith only [hRQc, hkc, hγm, hcm, hgm])
  have hgrpl (j) : (4*l:ℝ) ≤ ((num m).grp Q j).card := by linarith only [clsQ j, hl1, hbm]
  obtain ⟨H, hH, hHc, -, ready⟩ := hst.ready (b:=2*l) hRQ (union_subset hRI hQI)
    (fun j => by rw [hRgrp, hRj2])
    (fun j => by
      have h1 : ((1:ℕ):ℝ) ≤ ((num m).grp Q j).card := by push_cast; linarith only [clsQ j, hbm]
      exact_mod_cast h1)
    (fun j => by
      have h1 := hgrpl j
      have h2 : 4*l ≤ ((num m).grp Q j).card := by exact_mod_cast h1
      omega) ∅ (by simp)
  obtain ⟨hHI, hHd⟩ := subset_sdiff.1 hH
  obtain ⟨W, hWd⟩ : ∃ W, W = H ∪ (R ∪ Q) := ⟨_, rfl⟩
  have hWI : W ⊆ objs m Y := hWd ▸ union_subset hHI (union_subset hRI hQI)
  have hWc : (W.card : ℝ) ≤ g*m := by
    have h1 : (W.card : ℝ) ≤ H.card + (R ∪ Q).card := by
      rw [hWd]; exact_mod_cast card_union_le _ _
    have h2 : (H.card : ℝ) ≤ ((2600*(R.card + Q.card) : ℕ) : ℝ) := Nat.cast_le.2 hHc
    linarith only [h1, h2, hRQc, hkc, hγm, mul_pos hg hm0]
  have hWT : W.val ∈ (num m).T := by
    rw [hWd, val_union hHd, val_union hRQ]
    exact whole ready rowQ hκl
  -- the fractional tiling of the rest
  obtain ⟨w, δ, hδ, hδr, hw⟩ := near W hWI hWc
  have hL' := hL.del (W:=W) hm1 (by linarith only [hWc, hgm])
  have hsol := hL'.solid (by positivity) (by linarith) hm1
  rw [objs_del] at hsol
  have hbal := balanced_objs hX size even
  have hbal' : Balanced ((num m).cnt (objs m X \ W).val) := by
    have h1 := hbal
    rw [← val_sdiff (hWI.trans hIE), add_comm] at h1
    rw [show (num m).cnt (W.val + (objs m X \ W).val) = fun j => (num m).cnt W.val j +
      (num m).cnt (objs m X \ W).val j from funext fun j => cnt_add _ _ j] at h1
    exact h1.cancel (T_balanced hWT)
  have hpartc (i : Fin 3) : ((objs m X \ W).filter fun s => (num m).part s = i).card =
      (num m).cnt (objs m X \ W).val (i, false) + (num m).cnt (objs m X \ W).val (i, true) := by
    rw [cnt_finset, cnt_finset, ← card_union_of_disjoint]
    · congr 1
      ext s
      simp only [mem_filter, mem_union, Obj.cls, Prod.ext_iff]
      cases decide ((num m).val s % 2 = 1) <;> simp
    · refine disjoint_left.2 fun s hs hs' => ?_
      have := (mem_filter.1 hs).2.symm.trans (mem_filter.1 hs').2
      simp at this
  have hfrac := perfect (E:=objs m X \ W) (r:=r/m) (δ:=δ) (q:=2*(B/m)) (q':=2*(r/m)) hsol
    (by positivity) (by positivity) hm0 (sdiff_subset_sdiff hIE Subset.rfl) (by positivity) hδ
    (by rw [div_mul_cancel₀ _ hm0.ne']; exact hδr) hw.nn hw.row hw.floor
    (fun s hs hs' => hw.exact_ s hs fun h => hs' (mem_sdiff.2 ⟨h, (mem_sdiff.1 hs).2⟩)) hw.near
    (fun i => by
      obtain ⟨b1, b2, -⟩ := hbal'
      rw [hpartc, hpartc]
      fin_cases i
      · rfl
      · exact b1.symm
      · exact b2.symm)
    (link_le (by positivity) hw.le fun e he => (hw.row e he).1)
    (fun u v huv => mul_le_mul_of_nonneg_right (by
      exact_mod_cast two_rows huv fun e he => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
        exact ⟨(mem_rowsIn.1 h1).1, h2, h3⟩) (by positivity))
  obtain ⟨w', hw'⟩ := hfrac
  have hq' : 2*(B/m) + 2*(r/m) ≤ q := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hm0, mul_comm q]
    exact hqm
  have hW2 : H ∪ (R ∪ Q) ⊆ objs m X := hWd ▸ hWI.trans hIE
  refine hcomp (Nm m) (num m) (objs m X) H R Q w' l κ hRQ hHd hW2 ready thrQ rowQ hκl hbal
    (hWd ▸ hw'.mono hq') ?_ ?_
  · have h1 := hsol.cls (0, false)
    have h2 : (((num m).grp (objs m Y \ W) (0, false)).card : ℝ) ≤ (objs m X \ W).card :=
      Nat.cast_le.2 (card_le_card ((filter_subset _ _).trans (sdiff_subset_sdiff hIE Subset.rfl)))
    have h3 : (n₀:ℝ) ≤ (objs m X \ W).card := by linarith only [h1, h2, hnm]
    rw [← hWd]
    exact_mod_cast h3
  · nlinarith only [hcardX', hl2, hbm, hm', hb, mul_le_mul_of_nonneg_left hcardX' hb.le]

end LargeTrees.Rows

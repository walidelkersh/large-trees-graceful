import LargeTrees.Rows.Medium.LoadsAfterEdits

/-!
# Restoring several leaves at each parent

`Λ` is a set of leaves whose parents lie outside `Λ`; a parent may have many of them. If the rest of the tree is labelled and the copies
`v ∈ Λ`, placed at the labels of their parents, the unused labels and the unused lengths split into rows, the tree is graceful
(`valid_of_copies`). `rest_bal`: these objects are balanced when the labels of the placed vertices of even degree have even sum.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {Λ : Finset (Fin (m+1))} {par g : Fin (m+1) → Fin (m+1)}

/-- `Λ` consists of leaves with parents outside `Λ`. -/
structure Hung (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (par : Fin (m+1) → Fin (m+1)) : Prop where
  adj : ∀ v ∈ Λ, G.Adj v (par v)
  only : ∀ v ∈ Λ, ∀ w, G.Adj v w → w = par v
  out : ∀ v ∈ Λ, par v ∉ Λ

/-- Labels and lengths not used outside `Λ`. -/
def rest (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) : Finset (Nm m) :=
  univ.filter fun v => (v.1 = 1 ∧ v.2 ∉ Λᶜ.image g) ∨ (v.1 = 2 ∧ 1 ≤ v.2.val ∧ v.2.val ∉ lengths G Λᶜ g)

theorem rest_lb {y : Fin (m+1)} : ((1 : Fin 3), y) ∈ rest G Λ g ↔ y ∉ Λᶜ.image g := by
  rw [rest, mem_filter]
  exact ⟨fun h => h.2.elim (fun h => h.2) fun h => absurd h.1 (show ¬ (1 : Fin 3) = 2 by decide), fun h => ⟨mem_univ _, .inl ⟨rfl, h⟩⟩⟩
theorem rest_ln {d : Fin (m+1)} : ((2 : Fin 3), d) ∈ rest G Λ g ↔ 1 ≤ d.val ∧ d.val ∉ lengths G Λᶜ g := by
  rw [rest, mem_filter]
  exact ⟨fun h => h.2.elim (fun h => absurd h.1 (show ¬ (2 : Fin 3) = 1 by decide)) fun h => h.2, fun h => ⟨mem_univ _, .inr ⟨rfl, h⟩⟩⟩

theorem valid_of_copies (hΛ : Hung G Λ par) (hg : Valid G Λᶜ g)
    (h : (ME (rest G Λ g) : Finset (Md {v // v ∈ Λ} m)).val ∈ (med fun v : {v // v ∈ Λ} => g (par v)).T) : ∃ f, Valid G univ f ∧ ∀ v ∉ Λ, f v = g v := by
  obtain ⟨R, hR, r0, r1, r2⟩ := rows_of_mem _ h
  have nd (i : Fin 3) := (ME (rest G Λ g) : Finset (Md {v // v ∈ Λ} m)).nodup.filter (fun s => (med fun v : {v // v ∈ Λ} => g (par v)).part s = i)
  have ex (v : {v // v ∈ Λ}) : ∃ y d : Fin (m+1), (pc v, lb y, ln d) ∈ R := by
    have h1 : pc v ∈ R.map fun e => e.1 := by
      rw [← r0]; exact Multiset.mem_filter.2 ⟨ME_pc v, rfl⟩
    obtain ⟨⟨a, y, d⟩, he, rfl⟩ := Multiset.mem_map.1 h1
    obtain ⟨-, h2, h3, -⟩ := hR _ he
    rcases y with y | y | y
    · exact absurd h2 (show ¬ (0 : Fin 3) = 1 by decide)
    · rcases d with d | d | d
      · exact absurd h3 (show ¬ (0 : Fin 3) = 2 by decide)
      · exact absurd h3 (show ¬ (1 : Fin 3) = 2 by decide)
      · exact ⟨y, d, he⟩
    · exact absurd h2 (show ¬ (2 : Fin 3) = 1 by decide)
  choose Y D hE using ex
  have hY (v) : Y v ∉ Λᶜ.image g := by
    have h1 : lb (Y v) ∈ (ME (rest G Λ g) : Finset (Md {v // v ∈ Λ} m)).val.filter fun s => (med fun v : {v // v ∈ Λ} => g (par v)).part s = 1 := by
      rw [r1]; exact Multiset.mem_map_of_mem (fun e => e.2.1) (hE v)
    exact rest_lb.1 (ME_lb.1 (Multiset.mem_filter.1 h1).1)
  have hD (v) : (D v).val ∉ lengths G Λᶜ g := by
    have h1 : ln (D v) ∈ (ME (rest G Λ g) : Finset (Md {v // v ∈ Λ} m)).val.filter fun s => (med fun v : {v // v ∈ Λ} => g (par v)).part s = 2 := by
      rw [r2]; exact Multiset.mem_map_of_mem (fun e => e.2.2) (hE v)
    exact (rest_ln.1 (ME_ln.1 (Multiset.mem_filter.1 h1).1)).2
  have iY (v w) (hh : Y v = Y w) : v = w := by
    have h1 := Multiset.inj_on_of_nodup_map (r1 ▸ nd 1) _ (hE v) _ (hE w) (congrArg lb hh)
    exact Sum.inl.inj (Prod.ext_iff.1 h1).1
  have iD (v w) (hh : D v = D w) : v = w := by
    have h1 := Multiset.inj_on_of_nodup_map (r2 ▸ nd 2) _ (hE v) _ (hE w) (congrArg ln hh)
    exact Sum.inl.inj (Prod.ext_iff.1 h1).1
  let f : Fin (m+1) → Fin (m+1) := fun v => if hv : v ∈ Λ then Y ⟨v, hv⟩ else g v
  have fin (v) (hv : v ∈ Λ) : f v = Y ⟨v, hv⟩ := dif_pos hv
  have fout (v) (hv : v ∉ Λ) : f v = g v := dif_neg hv
  have new (v) (hv : v ∈ Λ) (w) (hw : w ∉ Λ) : f v ≠ f w := by
    rw [fin v hv, fout w hw]
    exact fun hh => hY ⟨v, hv⟩ (hh ▸ mem_image_of_mem _ (mem_compl.2 hw))
  have len (v) (hv : v ∈ Λ) : distLabel (f v) (g (par v)) = (D ⟨v, hv⟩).val := by
    have h1 : (((g (par v)).val : ℤ) - (Y ⟨v, hv⟩).val).natAbs = (D ⟨v, hv⟩).val := (hR _ (hE ⟨v, hv⟩)).2.2.2
    rw [fin v hv, ← h1]
    unfold distLabel
    omega
  have edge (e) (he : e ∈ internal G univ) : (e ∈ internal G Λᶜ ∧ partialLength f e = partialLength g e) ∨
      ∃ v, ∃ hv : v ∈ Λ, e = s(v, par v) ∧ partialLength f e = (D ⟨v, hv⟩).val := by
    have he' : e ∈ G.edgeFinset := (mem_inter.1 he).1
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he')
      by_cases hi : i ∈ Λ
      · right
        have h1 := hΛ.only i hi j ha
        subst h1
        refine ⟨i, hi, rfl, ?_⟩
        show distLabel (f i) (f (par i)) = _
        rw [fout _ (hΛ.out i hi), len i hi]
      by_cases hj : j ∈ Λ
      · right
        have h1 := hΛ.only j hj i ha.symm
        subst h1
        refine ⟨j, hj, Sym2.eq_swap, ?_⟩
        rw [Sym2.eq_swap]
        show distLabel (f j) (f (par j)) = _
        rw [fout _ (hΛ.out j hj), len j hj]
      · left
        refine ⟨mem_inter.2 ⟨he', mk_mem_sym2_iff.2 ⟨mem_compl.2 hi, mem_compl.2 hj⟩⟩, ?_⟩
        show distLabel (f i) (f j) = distLabel (g i) (g j)
        rw [fout i hi, fout j hj]
  have old (e) (he : e ∈ internal G Λᶜ) (v) : partialLength g e ≠ (D v).val := fun hh => hD v (hh ▸ mem_image_of_mem _ he)
  refine ⟨f, ⟨fun v _ w _ hh => ?_, fun e he e' he' hh => ?_⟩, fout⟩
  · by_cases hv : v ∈ Λ <;> by_cases hw : w ∈ Λ
    · rw [fin v hv, fin w hw] at hh
      exact congrArg Subtype.val (iY _ _ hh)
    · exact absurd hh (new v hv w hw)
    · exact absurd hh.symm (new w hw v hv)
    · rw [fout v hv, fout w hw] at hh
      exact hg.inj (by simpa using hv) (by simpa using hw) hh
  · rcases edge e (mem_coe.1 he) with ⟨h1, h2⟩ | ⟨v, hv, h1, h2⟩ <;>
      rcases edge e' (mem_coe.1 he') with ⟨h1', h2'⟩ | ⟨w, hw, h1', h2'⟩
    · exact hg.diff (mem_coe.2 h1) (mem_coe.2 h1') (h2.symm.trans (hh.trans h2'))
    · exact absurd (h2.symm.trans (hh.trans h2')) (old e h1 _)
    · exact absurd (h2'.symm.trans (hh.symm.trans h2)) (old e' h1' _)
    · have h3 := iD _ _ (Fin.ext (h2.symm.trans (hh.trans h2')))
      rw [h1, h1', show v = w from congrArg Subtype.val h3]

/-! ### Balance -/

theorem edges_hung (hΛ : Hung G Λ par) : G.edgeFinset = internal G Λᶜ ∪ Λ.image (fun v => s(v, par v)) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [mem_union, internal, mem_inter, mk_mem_sym2_iff, mem_compl, mem_image]
    constructor
    · intro he
      have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      by_cases hi : i ∈ Λ
      · exact Or.inr ⟨i, hi, by rw [hΛ.only i hi j ha]⟩
      by_cases hj : j ∈ Λ
      · exact Or.inr ⟨j, hj, by rw [hΛ.only j hj i ha.symm, Sym2.eq_swap]⟩
      · exact Or.inl ⟨he, hi, hj⟩
    · rintro (h | ⟨v, hv, h⟩)
      · exact h.1
      · rw [← h, mem_edgeFinset, mem_edgeSet]; exact hΛ.adj v hv

theorem Hung.edge_inj (hΛ : Hung G Λ par) : Set.InjOn (fun v => s(v, par v)) ↑Λ := by
  intro v hv w hw h
  rcases Sym2.eq_iff.1 h with h1 | ⟨h1, _⟩
  · exact h1.1
  · exact absurd (h1 ▸ hv : par w ∈ (↑Λ : Set _)) (hΛ.out w hw)

theorem Hung.disj : Disjoint (internal G Λᶜ) (Λ.image (fun v => s(v, par v))) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨v, hv, rfl⟩ := mem_image.1 he'
  exact mem_compl.1 (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1 hv

/-- Placed lengths lie between `1` and `m`. -/
theorem lengths_sub {Y : Finset (Fin (m+1))} (hg : Valid G Y g) : lengths G Y g ⊆ Icc 1 m := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := mem_image.1 hd
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨he1, he2⟩ := mem_inter.1 he
    obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 he2
    have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he1)
    have h1 : (g i).val ≠ (g j).val := fun hh => ha.ne (hg.inj hi hj (Fin.ext hh))
    have h2 := (g i).isLt
    have h3 := (g j).isLt
    rw [mem_Icc]
    show 1 ≤ distLabel (g i) (g j) ∧ distLabel (g i) (g j) ≤ m
    unfold distLabel
    omega

/-- The labels and the lengths of `rest`. -/
def restL (Λ : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) : Finset (Fin (m+1)) := univ \ Λᶜ.image g
def restD (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.filter fun d => 1 ≤ d.val ∧ d.val ∉ lengths G Λᶜ g

theorem restD_image : (restD G Λ g).image Fin.val = Icc 1 m \ lengths G Λᶜ g := by
  ext d
  rw [mem_image, mem_sdiff, mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    exact ⟨⟨h1, Nat.lt_succ_iff.1 x.isLt⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨d, Nat.lt_succ_of_le h2⟩, mem_filter.2 ⟨mem_univ _, h1, h3⟩, rfl⟩

theorem restL_card (hg : Valid G Λᶜ g) : (restL Λ g).card = Λ.card := by
  rw [restL, card_sdiff (subset_univ _), card_image_of_injOn hg.inj, card_compl, card_univ]
  have := card_le_univ Λ
  omega

theorem restD_card (ht : G.IsTree) (hΛ : Hung G Λ par) (hg : Valid G Λᶜ g) : (restD G Λ g).card = Λ.card := by
  rw [← card_image_of_injective _ Fin.val_injective, restD_image, card_sdiff (lengths_sub hg), Nat.card_Icc]
  have h1 : (lengths G Λᶜ g).card = (internal G Λᶜ).card := card_image_of_injOn hg.diff
  have h2 := ht.card_edgeFinset
  rw [edges_hung hΛ, card_union_of_disjoint Hung.disj, card_image_of_injOn hΛ.edge_inj, Fintype.card_fin] at h2
  omega

/-- Copies, unused labels and unused lengths have the parity of the labels of the placed vertices of even degree. -/
theorem rest_parity (hΛ : Hung G Λ par) (hg : Valid G Λᶜ g) :
    (∑ v ∈ Λ, (g (par v)).val + ∑ y ∈ restL Λ g, y.val + ∑ d ∈ restD G Λ g, d.val) % 2 =
      (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val) % 2 := by
  let γ : Fin (m+1) → ZMod 2 := fun v => ((g v).val : ZMod 2)
  let h : Fin (m+1) → ZMod 2 := fun v => if v ∈ Λ then 0 else γ v
  have hgi := hg.inj
  have s1 : ((∑ y ∈ restL Λ g, y.val : ℕ) : ZMod 2) + ∑ v ∈ Λᶜ, γ v = ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2) := by
    rw [Finset.sum_range fun x => x, ← sum_sdiff (subset_univ (Λᶜ.image g)), sum_image hgi]
    push_cast
    rfl
  have s2 : ((∑ d ∈ restD G Λ g, d.val : ℕ) : ZMod 2) + ∑ e ∈ internal G Λᶜ, ends γ e = ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2) := by
    have h1 : ∑ x ∈ range (m+1), x = ∑ x ∈ Icc 1 m, x := by
      rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), zero_add]
      rfl
    have h2 : ∑ d ∈ restD G Λ g, d.val = ∑ x ∈ Icc 1 m \ lengths G Λᶜ g, x := by
      rw [← restD_image, sum_image fun a _ b _ hh => Fin.ext hh]
    rw [h1, ← sum_sdiff (lengths_sub hg), h2, Nat.cast_add]
    congr 1
    rw [lengths, sum_image hg.diff, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ i j => exact (len_zmod _ _).symm
  have s3 : ∑ e ∈ internal G Λᶜ, ends γ e + ∑ v ∈ Λ, γ (par v) = ∑ v ∈ Λᶜ, G.degree v • γ v := by
    have h1 := edge_sum G h
    rw [edges_hung hΛ, sum_union Hung.disj, sum_image hΛ.edge_inj] at h1
    have h2 : ∑ e ∈ internal G Λᶜ, ends h e = ∑ e ∈ internal G Λᶜ, ends γ e := by
      refine sum_congr rfl fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 (mem_inter.1 he).2
        show h i + h j = γ i + γ j
        simp only [h, if_neg (mem_compl.1 hi), if_neg (mem_compl.1 hj)]
    have h3 : ∑ v ∈ Λ, ends h s(v, par v) = ∑ v ∈ Λ, γ (par v) := by
      refine sum_congr rfl fun v hv => ?_
      show h v + h (par v) = _
      simp only [h, if_pos hv, if_neg (hΛ.out v hv), zero_add]
    rw [h2, h3] at h1
    rw [h1, ← sum_sdiff (subset_univ Λᶜ)]
    have h4 : ∑ v ∈ univ \ Λᶜ, G.degree v • h v = 0 := sum_eq_zero fun v hv => by
      have : v ∈ Λ := by simpa using hv
      simp only [h, if_pos this, smul_zero]
    rw [h4, zero_add]
    exact sum_congr rfl fun v hv => by simp only [h, if_neg (mem_compl.1 hv)]
  have s4 : ∑ v ∈ Λᶜ, γ v + ∑ v ∈ Λᶜ, G.degree v • γ v = ∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), γ v := by
    rw [← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rcases Nat.even_or_odd (G.degree v) with hd | hd
    · obtain ⟨k, hk⟩ := id hd
      rw [if_pos hd, hk, add_smul, two_mul_zmod, add_zero]
    · obtain ⟨k, hk⟩ := id hd
      rw [if_neg (Nat.not_even_iff_odd.2 hd), hk, add_smul, two_mul, add_smul, two_mul_zmod, zero_add, one_smul, two_mul_zmod]
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum Λ, Nat.cast_sum (Λᶜ.filter _)]
  show ∑ v ∈ Λ, γ (par v) + _ + _ = ∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), γ v
  have t := two_mul_zmod ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2)
  nth_rewrite 1 [← s1] at t
  rw [← s2] at t
  have t1 := two_mul_zmod (∑ v ∈ Λᶜ, γ v)
  have t2 := two_mul_zmod (∑ e ∈ internal G Λᶜ, ends γ e)
  rw [← s4, ← s3]
  linear_combination t - t1 - t2

/-- Odd members of a set count the parity of its sum. -/
theorem odd_count {α : Type} (s : Finset α) (f : α → ℕ) : (s.filter fun x => f x % 2 = 1).card % 2 = (∑ x ∈ s, f x) % 2 := by
  rw [card_filter, Finset.sum_nat_mod s 2 f]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split <;> omega

/-- The objects left for the completion are balanced. -/
theorem rest_bal (ht : G.IsTree) (hΛ : Hung G Λ par) (hg : Valid G Λᶜ g)
    (h : (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val) % 2 = 0) :
    Balanced ((med fun v : {v // v ∈ Λ} => g (par v)).cnt (ME (rest G Λ g)).val) := by
  let u : {v // v ∈ Λ} → Fin (m+1) := fun v => g (par v)
  have c0 (b : Bool) : (med u).cnt (ME (rest G Λ g)).val (0, b) = (Λ.filter fun v => decide ((g (par v)).val % 2 = 1) = b).card := by
    rw [cnt_finset, ← card_attach (s := Λ.filter _)]
    symm
    refine card_bij (fun v _ => pc ⟨v.1, (mem_filter.1 v.2).1⟩) (fun v _ => mem_filter.2 ⟨ME_pc _, ?_⟩) (fun v _ w _ hh => ?_) fun s hs => ?_
    · exact Prod.ext rfl (mem_filter.1 v.2).2
    · have h1 : (⟨v.1, (mem_filter.1 v.2).1⟩ : {v // v ∈ Λ}) = ⟨w.1, (mem_filter.1 w.2).1⟩ := Sum.inl.inj hh
      exact Subtype.ext (congrArg (fun z : {v // v ∈ Λ} => z.1) h1)
    · obtain ⟨-, h2⟩ := mem_filter.1 hs
      rcases s with v | y | d
      · exact ⟨⟨v.1, mem_filter.2 ⟨v.2, (Prod.ext_iff.1 h2).2⟩⟩, mem_attach _ _, rfl⟩
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (1 : Fin 3) = 0 by decide)
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (2 : Fin 3) = 0 by decide)
  have c1 (b : Bool) : (med u).cnt (ME (rest G Λ g)).val (1, b) = ((restL Λ g).filter fun y => decide (y.val % 2 = 1) = b).card := by
    rw [cnt_finset]
    symm
    refine card_bij (fun y _ => lb y) (fun y hy => ?_) (fun v _ w _ hh => Sum.inl.inj (Sum.inr.inj hh)) fun s hs => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨ME_lb.2 (rest_lb.2 (mem_sdiff.1 h1).2), Prod.ext rfl h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rcases s with v | y | d
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (0 : Fin 3) = 1 by decide)
      · exact ⟨y, mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, rest_lb.1 (ME_lb.1 h1)⟩, (Prod.ext_iff.1 h2).2⟩, rfl⟩
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (2 : Fin 3) = 1 by decide)
  have c2 (b : Bool) : (med u).cnt (ME (rest G Λ g)).val (2, b) = ((restD G Λ g).filter fun y => decide (y.val % 2 = 1) = b).card := by
    rw [cnt_finset]
    symm
    refine card_bij (fun y _ => ln y) (fun y hy => ?_) (fun v _ w _ hh => Sum.inr.inj (Sum.inr.inj hh)) fun s hs => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨ME_ln.2 (rest_ln.2 (mem_filter.1 h1).2), Prod.ext rfl h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rcases s with v | y | d
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (0 : Fin 3) = 2 by decide)
      · exact absurd (Prod.ext_iff.1 h2).1 (show ¬ (1 : Fin 3) = 2 by decide)
      · exact ⟨d, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rest_ln.1 (ME_ln.1 h1)⟩, (Prod.ext_iff.1 h2).2⟩, rfl⟩
  have tot {α : Type} (s : Finset α) (f : α → ℕ) : (s.filter fun x => decide (f x % 2 = 1) = false).card + (s.filter fun x => decide (f x % 2 = 1) = true).card = s.card := by
    rw [← filter_card_add_filter_neg_card_eq_card (s:=s) fun x => decide (f x % 2 = 1) = false]
    congr 2
    exact filter_congr fun x _ => by simp
  have odd {α : Type} (s : Finset α) (f : α → ℕ) : (s.filter fun x => decide (f x % 2 = 1) = true).card % 2 = (∑ x ∈ s, f x) % 2 := by
    rw [← odd_count]
    congr 2
    exact filter_congr fun x _ => by simp
  have h1 := rest_parity hΛ hg
  have o0 := odd Λ fun v => (g (par v)).val
  have o1 := odd (restL Λ g) Fin.val
  have o2 := odd (restD G Λ g) Fin.val
  refine ⟨?_, ?_, ?_⟩
  · rw [c0, c0, c1, c1, tot Λ fun v => (g (par v)).val, tot (restL Λ g) Fin.val, restL_card hg]
  · rw [c0, c0, c2, c2, tot Λ fun v => (g (par v)).val, tot (restD G Λ g) Fin.val, restD_card ht hΛ hg]
  · rw [c0, c1, c2]
    omega

end LargeTrees.Place

import Graceful.Greedy
import LargeTrees.Place.Restore

/-!
# Parity of the unused numbers (`completion.tex`) and greedy extension with prescribed parity

`left_parity`: parent labels, unused labels and unused lengths have the same total parity as the
labels of the placed vertices of even degree. `greedy_even`: Dumas's greedy extension, with the
parity of the labels on a set `S` prescribed when some vertex of `S` is still free.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function
open scoped Classical

/-- Sum over the two ends of an edge. -/
def ends {V α : Type} [AddCommMonoid α] (h : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun i j => h i + h j, fun _ _ => add_comm _ _⟩

theorem edge_sum {V α : Type} [Fintype V] [AddCommMonoid α] (G : SimpleGraph V) (h : V → α) :
    ∑ e ∈ G.edgeFinset, ends h e = ∑ v, G.degree v • h v := by
  have h1 (e) (he : e ∈ G.edgeFinset) : ends h e = ∑ v, if v ∈ e then h v else 0 := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he)
      have h2 : (univ.filter fun v => v ∈ s(i, j)) = {i, j} := by ext v; simp
      rw [← sum_filter, h2, sum_pair ha.ne]
      rfl
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {Λ : Finset (Fin (m+1))}
  {par : Fin (m+1) → Fin (m+1)} {g : Fin (m+1) → Fin (m+1)}

theorem two_mul_zmod (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem len_zmod (a b : Fin (m+1)) : ((distLabel a b : ℕ) : ZMod 2) = a.val + b.val := by
  have h : (distLabel a b) % 2 = (a.val + b.val) % 2 := by unfold distLabel; omega
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  exact h

theorem edges_split (hΛ : Pendant G Λ par) :
    G.edgeFinset = internal G Λᶜ ∪ Λ.image (fun v => s(v, par v)) := by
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

theorem Pendant.edge_inj (hΛ : Pendant G Λ par) : Set.InjOn (fun v => s(v, par v)) ↑Λ := by
  intro v hv w hw h
  rcases Sym2.eq_iff.1 h with h1 | ⟨h1, _⟩
  · exact h1.1
  · exact absurd (h1 ▸ hv : par w ∈ (↑Λ : Set _)) (hΛ.out w hw)

theorem left_parity (hΛ : Pendant G Λ par) (hg : Valid G Λᶜ g) :
    (∑ i, ∑ x ∈ left G Λ par g i, x) % 2 =
      (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val) % 2 := by
  let γ : Fin (m+1) → ZMod 2 := fun v => ((g v).val : ZMod 2)
  let h : Fin (m+1) → ZMod 2 := fun v => if v ∈ Λ then 0 else γ v
  have hgi := hg.inj
  -- the three sums
  have s0 : ((∑ x ∈ left G Λ par g 0, x : ℕ) : ZMod 2) = ∑ v ∈ Λ, γ (par v) := by
    show ((∑ x ∈ Λ.image fun v => (g (par v)).val, x : ℕ) : ZMod 2) = _
    rw [sum_image fun v hv w hw hh => hΛ.inj hv hw (hgi (by simpa using hΛ.out v hv)
      (by simpa using hΛ.out w hw) (Fin.ext hh)), Nat.cast_sum]
  have s1 : ((∑ x ∈ left G Λ par g 1, x : ℕ) : ZMod 2) + ∑ v ∈ Λᶜ, γ v =
      ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2) := by
    show ((∑ x ∈ (univ \ Λᶜ.image g).image Fin.val, x : ℕ) : ZMod 2) + _ = _
    rw [sum_image fun a _ b _ hh => Fin.ext hh, Finset.sum_range fun x => x]
    rw [← sum_sdiff (subset_univ (Λᶜ.image g)), sum_image hgi]
    push_cast
    rfl
  have s2 : ((∑ x ∈ left G Λ par g 2, x : ℕ) : ZMod 2) + ∑ e ∈ internal G Λᶜ, ends γ e =
      ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2) := by
    have hsub : lengths G Λᶜ g ⊆ Icc 1 m := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := mem_image.1 hd
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨he1, he2⟩ := mem_inter.1 he
        obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 he2
        have ha : G.Adj i j := G.mem_edgeSet.1 (mem_edgeFinset.1 he1)
        have h1 : (g i).val ≠ (g j).val := fun hh => ha.ne (hgi hi hj (Fin.ext hh))
        have h2 := (g i).isLt
        have h3 := (g j).isLt
        rw [mem_Icc]
        show 1 ≤ distLabel (g i) (g j) ∧ distLabel (g i) (g j) ≤ m
        unfold distLabel
        omega
    have h1 : ∑ x ∈ range (m+1), x = ∑ x ∈ Icc 1 m, x := by
      rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), zero_add]
      rfl
    rw [h1, ← sum_sdiff hsub]
    show ((∑ x ∈ Icc 1 m \ lengths G Λᶜ g, x : ℕ) : ZMod 2) + _ = _
    rw [Nat.cast_add]
    congr 1
    rw [lengths, sum_image hg.diff, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ i j => exact (len_zmod _ _).symm
  have s3 : ∑ e ∈ internal G Λᶜ, ends γ e + ∑ v ∈ Λ, γ (par v) = ∑ v ∈ Λᶜ, G.degree v • γ v := by
    have h1 := edge_sum G h
    have hdisj : Disjoint (internal G Λᶜ) (Λ.image (fun v => s(v, par v))) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 he'
      exact mem_compl.1 (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1 hv
    rw [edges_split hΛ, sum_union hdisj, sum_image hΛ.edge_inj] at h1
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
  have s4 : ∑ v ∈ Λᶜ, γ v + ∑ v ∈ Λᶜ, G.degree v • γ v =
      ∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), γ v := by
    rw [← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rcases Nat.even_or_odd (G.degree v) with hd | hd
    · obtain ⟨k, hk⟩ := id hd
      rw [if_pos hd, hk, add_smul, two_mul_zmod, add_zero]
    · obtain ⟨k, hk⟩ := id hd
      rw [if_neg (Nat.not_even_iff_odd.2 hd), hk, add_smul, two_mul, add_smul, two_mul_zmod,
        zero_add, one_smul, two_mul_zmod]
  have key : ((∑ i, ∑ x ∈ left G Λ par g i, x : ℕ) : ZMod 2) =
      ((∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val : ℕ) : ZMod 2) := by
    rw [Fin.sum_univ_three, Nat.cast_add, Nat.cast_add, s0, Nat.cast_sum (Λᶜ.filter _)]
    show _ = ∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), γ v
    have t := two_mul_zmod ((∑ x ∈ range (m+1), x : ℕ) : ZMod 2)
    nth_rewrite 1 [← s1] at t
    rw [← s2] at t
    have t1 := two_mul_zmod (∑ v ∈ Λᶜ, γ v)
    have t2 := two_mul_zmod (∑ e ∈ internal G Λᶜ, ends γ e)
    rw [← s4, ← s3]
    linear_combination t - t1 - t2
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 key

/-! ### Greedy extension -/

variable {N K : ℕ} {H : SimpleGraph (Fin N)} {A B W P P' : Finset (Fin N)} {D : Finset ℕ}
    {f k : Fin N → Fin N} {v : Fin N}

theorem fresh_step (hk : Extension H A (B.erase v) f k P D) (hP : P' ⊆ P) (hv : v ∈ B)
    (hb : B ⊆ W) (hc : (previous H (B.erase v) v).card ≤ K)
    (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths H A f))
    (he : Enough P' D K (expense H A W K)) :
    ∃ x ∈ P', Extension H A B f (update k v x) P D := by
  have hs := (erase_subset v B).trans hb
  let C := (previous H (B.erase v) v).image k
  have hC : C.card ≤ K := card_image_le.trans hc
  let M := (internal H (B.erase v) \ internal H A).image (partialLength k)
  let U := ((B.erase v) \ A).image k ∪ blocked C M
  have hu : U.card < (candidates P' D C).card := by
    refine lt_of_le_of_lt ?_ (he C hC)
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans
      (card_le_card (sdiff_subset_sdiff hs Subset.rfl))) ((blocked_count _ _).trans ?_))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) (card_image_le.trans
      (card_le_card (sdiff_subset_sdiff (internal_mono H hs) Subset.rfl)))
  obtain ⟨x, hx, hn⟩ := not_subset.1
    (show ¬ candidates P' D C ⊆ U from fun hh => not_le_of_gt hu (card_le_card hh))
  obtain ⟨ha, hb', hinj⟩ := mem_filter.1 hx
  have hx' : x ∈ candidates P D C := mem_filter.2 ⟨hP ha, hb', hinj⟩
  have h1 : x ∉ (B.erase v).image k := by
    intro hh
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hh
    by_cases hm : i ∈ A
    · exact disjoint_left.1 hp (hP ha) (mem_image.2 ⟨i, hm, (hk.agree hm).symm⟩)
    · exact hn (mem_union_left _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hi, hm⟩)))
  have h2 : ∀ i ∈ previous H (B.erase v) v, distLabel x (k i) ∉ lengths H (B.erase v) k := by
    intro i hi' hh
    have hi := mem_image_of_mem k hi'
    obtain ⟨e, he, he'⟩ := mem_image.1 hh
    by_cases hm : e ∈ internal H A
    · exact disjoint_left.1 hd (hb' _ hi)
        (mem_image.2 ⟨e, hm, (same_length H hk.agree hm).symm.trans he'⟩)
    · exact hn (mem_union_right _ (mem_biUnion.2 ⟨_, hi, mem_biUnion.2
        ⟨_, mem_image_of_mem _ (mem_sdiff.2 ⟨he, hm⟩), mem_filter.2 ⟨mem_univ _, he'.symm⟩⟩⟩))
  have h3 := hk.chain (hk.ok.step (not_mem_erase v B) h1 hx' h2)
  rw [insert_erase hv] at h3
  exact ⟨x, ha, h3⟩

theorem expense_mono (hb : B ⊆ W) : expense H A B K ≤ expense H A W K :=
  Nat.add_le_add (card_le_card (sdiff_subset_sdiff hb Subset.rfl)) (Nat.mul_le_mul_left _
    (card_le_card (sdiff_subset_sdiff (internal_mono H hb) Subset.rfl)))

/-- Greedy extension with the parity of the label sum on `S` prescribed. -/
theorem greedy_even (hf : Valid H A f) (hw : A ⊆ W) (ho : Orderable H A W K)
    (hp : Disjoint P (A.image f)) (hd : Disjoint D (lengths H A f))
    (he : ∀ b, b < 2 → Enough (P.filter fun x => x.val % 2 = b) D K (expense H A W K))
    (S : Finset (Fin N)) (hS : (S ∩ (W \ A)).Nonempty) (t : ℕ) :
    ∃ g, Extension H A W f g P D ∧ (∑ v ∈ S ∩ W, (g v).val) % 2 = t % 2 := by
  have he0 : Enough P D K (expense H A W K) := fun C hC => (he 0 (by omega) C hC).trans_le
    (card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩)
  suffices ∀ B : Finset (Fin N), B ⊆ W → A ⊆ B → (S ∩ (B \ A)).Nonempty →
      ∃ g, Extension H A B f g P D ∧ (∑ v ∈ S ∩ B, (g v).val) % 2 = t % 2 from
    this W Subset.rfl hw hS
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hb ha hn
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv, hk⟩ := ho B hb ha ⟨u, (mem_inter.1 hu).2⟩
    obtain ⟨hv', hv''⟩ := mem_sdiff.1 hv
    have hs := (erase_subset v B).trans hb
    have ha' : A ⊆ B.erase v := fun i hi => mem_erase.2 ⟨fun h' => hv'' (h' ▸ hi), ha hi⟩
    by_cases hvS : v ∈ S
    · obtain ⟨k, hk'⟩ := greedy hf ha' (fun B' h1 h2 h3 => ho B' (h1.trans hs) h2 h3) hp hd
        (fun C hC => (expense_mono hs).trans_lt (he0 C hC))
      let σ := ∑ w ∈ S ∩ B.erase v, (k w).val
      obtain ⟨x, hx, hxe⟩ := fresh_step hk' (filter_subset (fun x => x.val % 2 = (t+σ) % 2) P) hv'
        hb hk hp hd (he _ (Nat.mod_lt _ two_pos))
      refine ⟨_, hxe, ?_⟩
      have h1 : S ∩ B = insert v (S ∩ B.erase v) := by
        rw [← inter_insert_of_mem hvS, insert_erase hv']
      have h2 : ∑ w ∈ S ∩ B.erase v, (update k v x w).val = σ := sum_congr rfl fun w hw => by
        rw [update_of_ne (mem_erase.1 (mem_inter.1 hw).2).1]
      rw [h1, sum_insert (fun h => (mem_erase.1 (mem_inter.1 h).2).1 rfl), update_self, h2]
      have h3 := (mem_filter.1 hx).2
      omega
    · have hne : u ≠ v := fun h => hvS (h ▸ (mem_inter.1 hu).1)
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      obtain ⟨k, hk', hsum⟩ := ih _ (erase_ssubset hv') hs ha' ⟨u, mem_inter.2 ⟨h1,
        mem_sdiff.2 ⟨mem_erase.2 ⟨hne, (mem_sdiff.1 h2).1⟩, (mem_sdiff.1 h2).2⟩⟩⟩
      obtain ⟨x, _, hxe⟩ := fresh_step hk' Subset.rfl hv' hb hk hp hd he0
      refine ⟨_, hxe, ?_⟩
      have h3 : S ∩ B = S ∩ B.erase v := by
        rw [inter_erase, erase_eq_of_not_mem fun h => hvS (mem_inter.1 h).1]
      rw [h3, ← hsum]
      congr 1
      exact sum_congr rfl fun w hw => by rw [update_of_ne (mem_erase.1 (mem_inter.1 hw).2).1]

end LargeTrees.Place

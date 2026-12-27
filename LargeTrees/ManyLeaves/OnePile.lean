import LargeTrees.ManyLeaves.AlongFailures
import LargeTrees.ManyLeaves.TrimPile

/-!
# Class 2: one pile of any size

`medium_but_one`: as `LargeTrees.Place.medium_piles`, but one vertex `b` may carry any number of leaves.
Almost all leaves of `b` are removed, the smaller tree is labelled with `b` at an end of the first path
(so `b` gets an extreme label), and the leaves are put back.
-/

noncomputable section

open Finset Filter Topology SimpleGraph Real
open scoped Classical

namespace LargeTrees.ManyLeaves
open LargeTrees.Place RandomTree RandomTree.Prune

section Labels
variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {A : Finset (Fin (m+1))}

/-- Every vertex can be put at an end of the first path. -/
theorem site_path (ht : G.IsTree) (b : Fin (m+1)) (hA : 5 ≤ A.card) :
    (∃ w x v, Pth G (insert b A) b w x v) ∨ ∃ u x v, Pth G A u b x v := by
  have h0 : A.card ≤ (A.filter fun a => a ≠ b ∧ ¬ G.Adj b a).card + (A.filter fun a => G.Adj b a).card + 1 := by
    have h1 : A ⊆ (A.filter fun a => a ≠ b ∧ ¬ G.Adj b a) ∪ (A.filter fun a => G.Adj b a) ∪ {b} := fun a ha => by
      simp only [mem_union, mem_filter, mem_singleton]; tauto
    exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_singleton _).le))
  by_cases h : 1 < (A.filter fun a => a ≠ b ∧ ¬ G.Adj b a).card
  · left
    obtain ⟨v₀, hv₀, v₁, hv₁, h01⟩ := one_lt_card.1 h
    obtain ⟨a0, b0, c0⟩ := mem_filter.1 hv₀
    obtain ⟨w, x, bw, wx, hbx, hx⟩ := two_steps ht b0.symm c0
    obtain ⟨v, hv, hvx⟩ : ∃ v ∈ A.filter (fun a => a ≠ b ∧ ¬ G.Adj b a), v ≠ x := by
      by_cases h2 : v₀ = x
      · exact ⟨v₁, hv₁, fun h3 => h01 (h2.trans h3.symm)⟩
      · exact ⟨v₀, hv₀, h2⟩
    obtain ⟨a1, b1, c1⟩ := mem_filter.1 hv
    exact ⟨w, x, v, mem_insert_self _ _, mem_insert_of_mem a1, bw, wx, hbx, b1, fun h => c1 (h ▸ bw), hvx, fun h => c1 h.symm,
      hx.imp (fun h => by rw [h]; exact mem_insert_of_mem a0) id⟩
  · right
    obtain ⟨u, hu, x, hx, v, hv, hux, huv, hxv⟩ := two_lt_card.1 (show 2 < (A.filter fun a => G.Adj b a).card by omega)
    obtain ⟨hu, bu⟩ := mem_filter.1 hu
    obtain ⟨hx, bx⟩ := mem_filter.1 hx
    obtain ⟨hv, bv⟩ := mem_filter.1 hv
    obtain ⟨col, hcol⟩ := tree_col ht
    have nu : ¬ G.Adj v u := fun h => by
      have h1 := hcol _ _ h
      have h2 := hcol _ _ bu
      have h3 := hcol _ _ bv
      revert h1 h2 h3
      cases col u <;> cases col v <;> cases col b <;> simp
    exact ⟨u, x, v, hu, hv, bu.symm, bx, hux, huv.symm, bv.ne', hxv.symm, nu, .inl hx⟩

/-- The complementary labelling. -/
theorem valid_rev {f : Fin (m+1) → Fin (m+1)} (h : Valid G univ f) : Valid G univ fun a => Fin.rev (f a) where
  inj a ha b hb hab := h.inj ha hb (Fin.rev_injective hab)
  diff := by
    have h1 : partialLength (fun a => Fin.rev (f a)) = partialLength f := by
      funext e
      induction e using Sym2.inductionOn with
      | _ i j =>
        show distLabel (Fin.rev (f i)) (Fin.rev (f j)) = distLabel (f i) (f j)
        have h2 := (f i).isLt
        have h3 := (f j).isLt
        unfold distLabel
        simp only [Fin.val_rev]
        omega
    rw [h1]
    exact h.diff

theorem gracefulAt_of_valid (ht : G.IsTree) {f : Fin (m+1) → Fin (m+1)} (h : Valid G univ f) {z : Fin (m+1)} (hz : (f z).val = 0 ∨ (f z).val = m) :
    GracefulAt G z := by
  rcases hz with hz | hz
  · obtain ⟨g, h1, h2⟩ := perm_of_valid ht h
    exact ⟨g, by rw [h1, hz], h2⟩
  · obtain ⟨g, h1, h2⟩ := perm_of_valid ht (valid_rev h)
    exact ⟨g, by rw [h1, Fin.val_rev, hz]; omega, h2⟩

end Labels

theorem pile_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : pile G v ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card fun y hy => (G.mem_neighborFinset _ _).2 (mem_filter.1 hy).2.1

/-- A power with the smaller exponent stays below after losing a constant factor of `n`. -/
theorem pow_shift {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ n₁ : ℕ, ∀ n ≥ n₁, (n : ℝ)^(1-κ) ≤ (c * n)^(1-κ/2) := by
  have h1 := ((tendsto_rpow_neg_atTop (half_pos hκ)).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)
  obtain ⟨n₁, h⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop 0))
  refine ⟨n₁, fun n hn => ?_⟩
  obtain ⟨h2, h3⟩ := h n hn
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 h3
  have h2 : (n:ℝ)^(-(κ/2)) < c := h2
  have h4 : (n:ℝ)^(1-κ) = (n:ℝ)^(1-κ/2) * (n:ℝ)^(-(κ/2)) := by rw [← rpow_add n0]; congr 1; ring
  have h5 : c ≤ c^(1-κ/2) := by
    have := rpow_le_rpow_of_exponent_ge hc hc1 (by linarith only [hκ] : 1-κ/2 ≤ 1)
    rwa [rpow_one] at this
  rw [h4, mul_rpow hc.le n0.le, mul_comm (c^(1-κ/2))]
  exact mul_le_mul_of_nonneg_left (h2.le.trans h5) (rpow_nonneg n0.le _)

/-- **One pile of any size.** Medium piles away from `b` hold a fixed share of the vertices, and there are few leaf parents. -/
theorem medium_but_one {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ b,
      η * n ≤ ((∑ v ∈ univ.filter (fun v => v ≠ b ∧ (pile G v : ℝ) ≤ (n : ℝ) ^ (1 - κ)), pile G v : ℕ) : ℝ) →
      ((leafParents G).card : ℝ) ≤ δ * n → (∀ v, v ≠ b → (pile G v : ℝ) ≤ δ * n) → Graceful G := by
  obtain ⟨δm, δm0, nm, Hm⟩ := medium_piles_nat hκ hκ1 hη
  obtain ⟨η₁, η₁0, ηa, ηb⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η ∧ η₁ ≤ 1 := small [_, _] ⟨hη, one_pos⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 3*η₁/32 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ 1 := by linarith only [hc, ηb]
  obtain ⟨δc, δc0, sc, mc, core⟩ := medium_core (half_pos hκ) (by linarith only [hκ1, hκ] : κ/2 ≤ 1) c0 c1
  obtain ⟨δ, δ0, δa, δb, δd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δm ∧ δ ≤ δc * (c/2) ∧ δ ≤ η₁/8/(sc+3) := small [δm, δc * (c/2), η₁/8/(sc+3)] ⟨δm0, mul_pos δc0 (half_pos c0), div_pos (div_pos η₁0 (by norm_num)) (by positivity)⟩
  rw [le_div_iff₀ (by positivity)] at δd
  obtain ⟨n₁, h₁⟩ := pow_shift hκ c0 c1
  obtain ⟨n₂, h₂⟩ := pow_small hκ (by positivity : 0 < η₁/64)
  obtain ⟨n₃, h₃⟩ := pow_small hκ (by positivity : 0 < δm/2)
  obtain ⟨n₄, na, nb, nc⟩ : ∃ n₄ : ℕ, 2/c ≤ n₄ ∧ (mc+1)/c ≤ n₄ ∧ (sc+3)/(δc * (c/2)) ≤ (n₄:ℝ) := large [_, _, _]
  rw [div_le_iff₀ (by positivity)] at na nb nc
  refine ⟨δ, δ0, nm + n₁ + n₂ + n₃ + n₄ + 2, fun n hn G ht b hmed hlP hD => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have M1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have Mc : ((m+1 : ℕ) : ℝ) = m + 1 := by push_cast; rfl
  have N0 : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by rw [Mc]; linarith only [M1]
  have mul {x y : ℝ} (h : x ≤ y) : x * ((m+1 : ℕ) : ℝ) ≤ y * ((m+1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h N0.le
  have N4 : (n₄:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast (show n₄ ≤ m+1 by omega)
  have sub (x : ℝ) : ∑ v ∈ univ.filter (fun v => v ≠ b ∧ (pile G v : ℝ) ≤ x), pile G v ≤ ∑ v ∈ univ.filter (fun v => (pile G v : ℝ) ≤ x), pile G v :=
    sum_le_sum_of_subset fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2⟩
  by_cases hb : (pile G b : ℝ) ≤ δm * ((m+1 : ℕ) : ℝ)
  · refine Hm _ (by omega) G ht (hmed.trans ?_) (hlP.trans (mul δa)) fun v => ?_
    · exact Nat.cast_le.2 (sub _)
    · by_cases hv : v = b
      · rw [hv]; exact hb
      · exact (hD v hv).trans (mul δa)
  replace hb := not_le.1 hb
  obtain ⟨W, hW⟩ : ∃ W, W = ((m+1 : ℕ) : ℝ)^(1-κ) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have W2 : W ≤ η₁/64 * m := by rw [hW]; exact h₂ m (by omega)
  have W3 : W ≤ δm/2 * m := by rw [hW]; exact h₃ m (by omega)
  have hbW : W < pile G b := by
    have h1 := mul_pos δm0 (by linarith only [M1] : (0:ℝ) < m)
    rw [Mc] at hb
    linarith only [W3, hb, h1, δm0]
  rw [← hW] at hmed
  -- a class of medium sites of `G`
  obtain ⟨A₀, hA₀, -, hAp, hAs⟩ := exists_class (m:=m) (s₀:=sc+3) (G:=G) (η:=η₁) (W:=W) (fun _ => true) (by
      have h1 : η₁ * m ≤ η * ((m+1 : ℕ) : ℝ) := mul_le_mul ηa (by rw [Mc]; linarith only []) (by positivity) hη.le
      refine h1.trans (hmed.trans ?_)
      simp only [lat_card]
      exact Nat.cast_le.2 (sub W)) (by
      have h1 := mul_le_mul_of_nonneg_right hlP (by positivity : (0:ℝ) ≤ sc+3)
      have h2 := mul δd
      have h3 := mul_le_mul_of_nonneg_left M1 η₁0.le
      rw [Mc] at h1 h2
      push_cast
      linarith only [h1, h2, h3])
  have hA5 : 4 < A₀.card := class_card 4 (fun v hv => (hA₀ v hv).2) hAs (by
    have := mul_pos η₁0 (by linarith only [M1] : (0:ℝ) < m)
    push_cast; linarith only [W2, this]) W0
  simp only [lat_card] at hA₀ hAs
  obtain ⟨v₁, hv₁⟩ : A₀.Nonempty := card_pos.1 (by omega)
  have scW : ((sc+3 : ℕ) : ℝ) ≤ W := (Nat.cast_le.2 (hA₀ v₁ hv₁).1).trans (hA₀ v₁ hv₁).2
  have hbs : sc+3 ≤ pile G b := by exact_mod_cast (scW.trans hbW.le)
  have hbd := pile_le_degree G b
  -- the trimmed tree
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, sc+2 ≤ p ∧ p ≤ sc+3 ∧ (Even (G.degree b - (pile G b - p)) ↔ Even (G.degree v₁)) := by
    simp only [Nat.even_iff]
    by_cases h : (G.degree b - (pile G b - (sc+2))) % 2 = 0 ↔ G.degree v₁ % 2 = 0
    · exact ⟨sc+2, le_rfl, by omega, h⟩
    · exact ⟨sc+3, by omega, le_rfl, by omega⟩
  obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (show pile G b - p ≤ (univ.filter fun y => G.Adj b y ∧ G.degree y = 1).card from Nat.sub_le _ _)
  have hL1 : ∀ v ∈ L, G.Adj b v ∧ G.degree v = 1 := fun v hv => (mem_filter.1 (hL hv)).2
  obtain ⟨k, G', z, ι, hT⟩ := exists_trim ht b L hL1
  have hdz := hT.degree_site
  have hz2 : 2 ≤ G'.degree z := by omega
  have hpz := hT.pile_site hz2
  have hpz' : pile G' z = p := by omega
  obtain ⟨m', rfl⟩ : ∃ m', k = m'+1 := ⟨k-1, by have := z.isLt; omega⟩
  -- the class in the trimmed tree
  obtain ⟨A, hA⟩ : ∃ A, A = univ.filter fun a => ι a ∈ A₀ := ⟨_, rfl⟩
  have mA {a} : a ∈ A ↔ ι a ∈ A₀ := by rw [hA]; simp
  have hAz {a} (ha : a ∈ A) : a ≠ z := fun h => by
    have h1 := (hA₀ _ (mA.1 ha)).2
    rw [h, hT.site] at h1
    exact absurd h1 (not_le.2 hbW)
  have himg : A.image ι = A₀ := by
    ext v
    refine ⟨fun hv => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hv; exact mA.1 ha, fun hv => ?_⟩
    obtain ⟨a, rfl⟩ := (hT.range v).1 fun h => by
      have h1 := (hA₀ v hv).1
      have h2 := pile_le_degree G v
      rw [(hL1 v h).2] at h2
      omega
    exact mem_image_of_mem _ (mA.2 hv)
  have hAc : A.card = A₀.card := by rw [← himg, card_image_of_injective _ ι.injective]
  have hsum : ∑ a ∈ A, pile G' a = ∑ v ∈ A₀, pile G v := by
    rw [← himg, sum_image fun a _ b _ h => ι.injective h]
    exact sum_congr rfl fun a ha => hT.pile_ne hz2 (hAz ha)
  have hs1 : c * ((m+1 : ℕ) : ℝ) ≤ ((∑ a ∈ A, pile G' a : ℕ) : ℝ) := by
    rw [hsum]
    refine le_trans ?_ hAs
    have := mul_le_mul_of_nonneg_left M1 η₁0.le
    rw [hc, Mc]; linarith only [this]
  have hs2 : ∑ a ∈ A, pile G' a ≤ leafCount G' := by rw [← sum_pile]; exact sum_le_sum_of_subset (subset_univ _)
  have hs3 : leafCount G' ≤ m'+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hk : c * ((m+1 : ℕ) : ℝ) ≤ ((m'+1 : ℕ) : ℝ) := hs1.trans (Nat.cast_le.2 (hs2.trans hs3))
  have hkm : (m' : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by have := hT.size; exact_mod_cast (show m' ≤ m+1 by omega)
  have mul4 {x : ℝ} (h : 0 ≤ x) : (n₄:ℝ) * x ≤ ((m+1 : ℕ) : ℝ) * x := mul_le_mul_of_nonneg_right N4 h
  have k2 : c/2 * ((m+1 : ℕ) : ℝ) ≤ m' := by
    have h1 := na.trans (mul4 c0.le)
    have h2 : ((m'+1 : ℕ) : ℝ) = m' + 1 := by push_cast; rfl
    rw [h2] at hk
    linarith only [h1, hk]
  have kD : δc * (c/2) * ((m+1 : ℕ) : ℝ) ≤ δc * m' := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k2 δc0.le
  have kW : W ≤ ((m'+1 : ℕ) : ℝ)^(1-κ/2) := by
    rw [hW]
    exact (h₁ (m+1) (by omega)).trans (rpow_le_rpow (by positivity) hk (by linarith only [hκ1, hκ]))
  have kb {a} (ha : a ∈ insert z A) : sc ≤ pile G' a ∧ (pile G' a : ℝ) ≤ W := by
    rcases mem_insert.1 ha with rfl | ha
    · rw [hpz']; exact ⟨by omega, (Nat.cast_le.2 p2).trans scW⟩
    · rw [hT.pile_ne hz2 (hAz ha)]
      exact ⟨by have := (hA₀ _ (mA.1 ha)).1; omega, (hA₀ _ (mA.1 ha)).2⟩
  have kp {a} (ha : a ∈ insert z A) : Even (G'.degree a) ↔ Even (G.degree v₁) := by
    rcases mem_insert.1 ha with rfl | ha
    · rw [← p3, show G'.degree a = G.degree b - (pile G b - p) by omega]
    · rw [hT.degree_ne (hAz ha)]; exact hAp _ (mA.1 ha) _ hv₁
  have key {B : Finset (Fin (m'+1))} {u w x v : Fin (m'+1)} (h1 : A ⊆ B) (h2 : B ⊆ insert z A) (hP : Pth G' B u w x v) :
      ∃ f, Valid G' univ f ∧ (f u).val = 0 ∧ (f w).val = m' := by
    refine core m' ?_ G' hT.tree ?_ ?_ (fun a => ?_) B u w x v (fun a ha => ?_) (fun a ha a' ha' => (kp (h2 ha)).trans (kp (h2 ha')).symm) ?_ hP
    · have h3 : (mc:ℝ) + 1 ≤ ((m'+1 : ℕ) : ℝ) := (nb.trans (mul4 c0.le)).trans (by rw [mul_comm]; exact hk)
      have h4 : mc + 1 ≤ m' + 1 := by exact_mod_cast h3
      omega
    · exact ((mul_le_mul_of_nonneg_left hkm c0.le).trans hs1).trans (Nat.cast_le.2 hs2)
    · exact ((Nat.cast_le.2 (hT.leafParents_le hz2)).trans hlP).trans ((mul δb).trans kD)
    · rw [lat_card]
      by_cases ha : a = z
      · rw [ha, hpz']
        have h3 := nc.trans (mul4 (by positivity))
        have h4 : (p:ℝ) ≤ sc + 3 := by exact_mod_cast p2
        linarith only [h3, h4, kD]
      · rw [hT.pile_ne hz2 ha]
        exact (hD _ fun h => ha (ι.injective (h.trans hT.site.symm))).trans ((mul δb).trans kD)
    · rw [lat_card]
      exact ⟨(kb (h2 ha)).1, (kb (h2 ha)).2.trans kW⟩
    · simp only [lat_card]
      have h3 : ((∑ a ∈ A, pile G' a : ℕ) : ℝ) ≤ ((∑ a ∈ B, pile G' a : ℕ) : ℝ) := Nat.cast_le.2 (sum_le_sum_of_subset h1)
      have h4 := mul_le_mul_of_nonneg_left hkm c0.le
      have h5 : 0 ≤ c * m' := by positivity
      linarith only [h3, h4, h5, hs1]
  refine hT.graceful ht ?_
  rcases site_path hT.tree z (show 5 ≤ A.card by omega) with ⟨w, x, v, hP⟩ | ⟨u, x, v, hP⟩
  · obtain ⟨f, hf, h1, -⟩ := key (subset_insert _ _) subset_rfl hP
    exact gracefulAt_of_valid hT.tree hf (.inl h1)
  · obtain ⟨f, hf, -, h1⟩ := key subset_rfl (subset_insert _ _) hP
    exact gracefulAt_of_valid hT.tree hf (.inr h1)

/-- In failures with at most one linear pile, the medium piles away from it hold `o(N)` leaves. -/
theorem failures_few_medium_but_one {S : TreeSeq} (hF : Failures S) (b : ∀ j, Fin (S.N j))
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ v, v ≠ b j → (pile (S.G j) v : ℝ) ≤ δ * S.N j)
    {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) : ∀ᶠ j in atTop,
      ((∑ v ∈ univ.filter (fun v => v ≠ b j ∧ (pile (S.G j) v : ℝ) ≤ (S.N j : ℝ) ^ (1 - κ)), pile (S.G j) v : ℕ) : ℝ) ≤ η * S.N j := by
  obtain ⟨δ, hδ, n₀, hm⟩ := medium_but_one hκ hκ1 hη
  filter_upwards [hF.2.eventually_ge_atTop (n₀ + 1),
    (failures_few_parents hF).eventually (gt_mem_nhds hδ), hp δ hδ] with j hjN hjLP hjp
  refine Classical.byContradiction fun hlt => ?_
  have hn : (0 : ℝ) < S.N j := by exact_mod_cast (by omega : 0 < S.N j)
  exact (hF.1 j).2 (hm (S.N j) (by omega) (S.G j) (hF.1 j).1 (b j) (not_le.1 hlt).le ((div_lt_iff₀ hn).1 hjLP).le hjp)

end LargeTrees.ManyLeaves

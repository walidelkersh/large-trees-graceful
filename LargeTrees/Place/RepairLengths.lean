import LargeTrees.Rows.CoreStep
import LargeTrees.Rows.SteerWith

/-!
# Repair of missing lengths

`mend`: every missing length `d` takes a random reserve leaf `l`, at a site with label `p l`, whose label `p l + d` is allowed and unused. The only input on the set
of missing lengths is linear: at every label `y`, few reserve leaves see a missing length.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function LargeTrees.Rows Real
open RandomTree.Colour (Law mean)
open scoped Classical

theorem mean_le_on {A : Type} [Fintype A] (P : Law A) {F F' : A → ℝ} (h : ∀ a, P.mass a ≠ 0 → F a ≤ F' a) : mean P F ≤ mean P F' := by
  refine sum_le_sum fun a _ => ?_
  by_cases h1 : P.mass a = 0
  · rw [h1, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h a h1) (P.pos a)

variable {Rv X : Type} [Fintype Rv] [Fintype X] {p : Rv → ℕ} {D : Finset ℕ} {Pd : ℕ → Prop} {ω : X → ℕ → ℝ} {β M : X → ℝ} {Θ c : ℝ}

/-- A test summed over all choices of a reserve leaf and a missing length. -/
theorem mend_sum {ω : ℕ → ℝ} {M : ℝ} (h0 : ∀ y, 0 ≤ ω y) (hM : ∀ S : Finset ℕ, ∑ y ∈ S, ω y ≤ M) (hΘ : 0 ≤ Θ)
    (hT : ∀ y, Pd y → ((univ.filter fun l => ∃ d ∈ D, p l + d = y).card : ℝ) ≤ Θ) :
    ∑ d ∈ D, ∑ l, ω (p l + d) * ind (Pd (p l + d)) ≤ M * Θ := by
  rw [← sum_product' (s:=D) (t:=(univ : Finset Rv)) (f:=fun d l => ω (p l + d) * ind (Pd (p l + d))),
    ← sum_fiberwise_of_maps_to (g:=fun z : ℕ × Rv => p z.2 + z.1) (t:=(D ×ˢ (univ : Finset Rv)).image fun z => p z.2 + z.1) fun z hz => mem_image_of_mem _ hz]
  refine (sum_le_sum (g:=fun y => ω y * Θ) fun y _ => ?_).trans ?_
  · rw [sum_congr rfl (g:=fun _ => ω y * ind (Pd y)) fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
    by_cases hy : Pd y
    · rw [ind_pos hy, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) fun z hz z' hz' h1 => ?_)) (hT y hy)) (h0 y)
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, z.1, (mem_product.1 h1).1, h2⟩)
      · have h2 := (mem_filter.1 (mem_coe.1 hz)).2
        have h3 := (mem_filter.1 (mem_coe.1 hz')).2
        dsimp only at h1 h2 h3
        rw [h1] at h2
        exact Prod.ext (by omega) h1
    · rw [ind_neg hy, mul_zero, mul_zero]; exact mul_nonneg (h0 y) hΘ
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hM _) hΘ

/-- **Repairs with small charges.** `self d` is the test that counts the reserve leaves blocked for `d`. -/
theorem mend [Nonempty Rv] (hc : 0 < c) (hβ : ∀ x, 0 < β x) (h0 : ∀ x y, 0 ≤ ω x y) (hB : ∀ x y, ω x y ≤ β x) (hM : ∀ x (S : Finset ℕ), ∑ y ∈ S, ω x y ≤ M x) (hΘ : 0 ≤ Θ)
    (hT : ∀ y, Pd y → ((univ.filter fun l => ∃ d ∈ D, p l + d = y).card : ℝ) ≤ Θ) (av : ∀ d ∈ D, 3*c ≤ ((univ.filter fun l => Pd (p l + d)).card : ℝ)) (hD : (D.card : ℝ) ≤ c)
    {self : ℕ → X} (hs : ∀ d ∈ D, ∀ y, ((univ.filter fun l => p l + d = y).card : ℝ) ≤ ω (self d) y) (hsm : ∀ d ∈ D, β (self d) * log (2 * Fintype.card X) + 2 * (M (self d) * Θ / c) ≤ c) :
    ∃ φ : ℕ → Rv, Set.InjOn φ ↑D ∧ (∀ d ∈ D, Pd (p (φ d) + d)) ∧ Set.InjOn (fun d => p (φ d) + d) ↑D ∧
      ∀ x, ∑ d ∈ D, ω x (p (φ d) + d) ≤ β x * log (2 * Fintype.card X) + 2 * (M x * Θ / c) := by
  -- an enumeration of the missing lengths
  obtain ⟨e, he, hi⟩ : ∃ e : ℕ → ℕ, (range D.card).image e = D ∧ Set.InjOn e ↑(range D.card) := by
    refine ⟨fun i => if h : i < D.card then (D.equivFin.symm ⟨i, h⟩).1 else 0, ?_, fun i hi j hj h => ?_⟩
    · ext d
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := mem_image.1 h
        rw [dif_pos (mem_range.1 hi)]; exact Subtype.property _
      · intro h
        refine mem_image.2 ⟨(D.equivFin ⟨d, h⟩).val, mem_range.2 (Fin.is_lt _), ?_⟩
        rw [dif_pos (Fin.is_lt _), Fin.eta, Equiv.symm_apply_apply]
    · have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
      dsimp only at h
      rw [dif_pos hi, dif_pos hj] at h
      exact congrArg Fin.val (D.equivFin.symm.injective (Subtype.ext h))
  have hem {i} (h : i < D.card) : e i ∈ D := by
    have h1 := mem_image_of_mem e (mem_range.2 h)
    rwa [he] at h1
  have hsumD (F : ℕ → ℝ) : ∑ i ∈ range D.card, F (e i) = ∑ d ∈ D, F d := by
    conv_rhs => rw [← he]
    rw [sum_image hi]
  let g (i : ℕ) (x : X) : ℝ := (∑ l, ω x (p l + e i) * ind (Pd (p l + e i))) / c
  have hg0 (i x) : 0 ≤ g i x := div_nonneg (sum_nonneg fun l _ => mul_nonneg (h0 _ _) (ind_nonneg _)) hc.le
  have hgs (x : X) {i : ℕ} (h : i ≤ D.card) : ∑ j ∈ range i, g j x ≤ M x * Θ / c := by
    refine (sum_le_sum_of_subset_of_nonneg (range_subset.2 h) fun j _ _ => hg0 j x).trans ?_
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    rw [hsumD fun d => ∑ l, ω x (p l + d) * ind (Pd (p l + d))]
    exact mend_sum (h0 x) (hM x) hΘ hT
  let St := ℕ × (ℕ → Rv)
  let C (s : St) (x : X) : ℝ := ∑ j ∈ range s.1, ω x (p (s.2 j) + e j)
  let inv (i : ℕ) (s : St) : Prop := s.1 = i ∧ (∀ j < i, Pd (p (s.2 j) + e j)) ∧ (∀ j < i, ∀ j' < i, s.2 j = s.2 j' → j = j') ∧ ∀ j < i, ∀ j' < i, p (s.2 j) + e j = p (s.2 j') + e j' → j = j'
  obtain ⟨⟨i, ψ⟩, ⟨h1, h2, h3, h4⟩, _, h5⟩ := steer_with (T:=D.card) hβ g C (fun _ _ => 0) inv (s₀:=(0, fun _ => Classical.arbitrary Rv))
    ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun x => by show ∑ j ∈ range 0, _ = _; rw [range_zero, sum_empty]) (by norm_num) (fun _ _ _ _ => le_rfl) (by
    rintro i hiD ⟨i', ψ⟩ ⟨rfl, k2, k3, k4⟩ hlow
    dsimp only at k2 k3 k4 hiD
    have hd := hem hiD
    obtain ⟨Q, hQe⟩ : ∃ Q : Finset Rv, Q = (univ.filter fun l => Pd (p l + e i')) \ ((range i').image ψ ∪ (range i').biUnion fun j => univ.filter fun l => p l + e i' = p (ψ j) + e j) := ⟨_, rfl⟩
    have hQ : c ≤ Q.card := by
      have a1 := le_card_sdiff ((range i').image ψ ∪ (range i').biUnion fun j => univ.filter fun l => p l + e i' = p (ψ j) + e j) (univ.filter fun l => Pd (p l + e i'))
      rw [← hQe] at a1
      have a2 : ((range i').image ψ ∪ (range i').biUnion fun j => univ.filter fun l => p l + e i' = p (ψ j) + e j).card ≤ i' + ∑ j ∈ range i', (univ.filter fun l => p l + e i' = p (ψ j) + e j).card := (card_union_le ((range i').image ψ) ((range i').biUnion fun j => univ.filter fun l => p l + e i' = p (ψ j) + e j)).trans
        (Nat.add_le_add (card_image_le.trans (card_range _).le) card_biUnion_le)
      have a3 : ((univ.filter fun l => Pd (p l + e i')).card : ℝ) ≤ Q.card + (i' + ∑ j ∈ range i', (univ.filter fun l => p l + e i' = p (ψ j) + e j).card : ℕ) := by
        exact_mod_cast (by omega : (univ.filter fun l => Pd (p l + e i')).card ≤ Q.card + (i' + ∑ j ∈ range i', (univ.filter fun l => p l + e i' = p (ψ j) + e j).card))
      have a4 : (∑ j ∈ range i', ((univ.filter fun l => p l + e i' = p (ψ j) + e j).card : ℝ)) ≤ c := by
        refine (sum_le_sum fun j _ => hs _ hd _).trans ((hlow (self (e i'))).trans (le_trans ?_ (hsm _ hd)))
        have := hgs (self (e i')) hiD.le
        linarith only [this]
      have a5 : (i' : ℝ) ≤ c := le_trans (by exact_mod_cast hiD.le) hD
      have a6 := av _ hd
      push_cast at a3
      linarith only [a3, a4, a5, a6]
    have hQn : Q.Nonempty := card_pos.1 (by have : (0:ℝ) < Q.card := lt_of_lt_of_le hc hQ; exact_mod_cast this)
    have hCn (l : Rv) (x : X) : C (i'+1, update ψ i' l) x = C (i', ψ) x + ω x (p l + e i') := by
      show ∑ j ∈ range (i'+1), _ = _
      rw [sum_range_succ]
      dsimp only
      rw [update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_range.1 hj).ne]
    refine ⟨Rv, inferInstance, unifOn Q hQn, fun l => (i'+1, update ψ i' l), fun l hl => ⟨?_, fun x => ?_⟩, fun x => ?_, ?_⟩
    · obtain ⟨b1, b2⟩ := mem_sdiff.1 (hQe ▸ unifOn_mem hl)
      have b1 := (mem_filter.1 b1).2
      have b3 {j} (hj : j < i') : ψ j ≠ l := fun h => b2 (mem_union_left _ (mem_image.2 ⟨j, mem_range.2 hj, h⟩))
      have b4 {j} (hj : j < i') : p l + e i' ≠ p (ψ j) + e j := fun h => b2 (mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨mem_univ _, h⟩⟩))
      have up {j} (hj : j < i') : update ψ i' l j = ψ j := update_of_ne hj.ne _ _
      have us : update ψ i' l i' = l := update_self _ _ _
      refine ⟨rfl, fun j hj => ?_, fun j hj j' hj' h => ?_, fun j hj j' hj' h => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [up hj]; exact k2 j hj
        · rw [us]; exact b1
      · dsimp only at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
        · rw [up hj, up hj'] at h; exact k3 j hj j' hj' h
        · rw [up hj, us] at h; exact absurd h (b3 hj)
        · rw [up hj', us] at h; exact absurd h.symm (b3 hj')
        · rfl
      · dsimp only at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
        · rw [up hj, up hj'] at h; exact k4 j hj j' hj' h
        · rw [up hj, us] at h; exact absurd h.symm (b4 hj)
        · rw [up hj', us] at h; exact absurd h (b4 hj')
        · rfl
    · rw [hCn]
      exact ⟨le_add_of_nonneg_right (h0 _ _), add_le_add_left (hB _ _) _⟩
    · refine (mean_le_on _ (F':=fun l => ω x (p l + e i') * ind (Pd (p l + e i'))) fun l hl => ?_).trans
        (unifOn_mean (fun l => mul_nonneg (h0 _ _) (ind_nonneg _)) hc hQ le_rfl)
      have b1 : l ∈ (univ.filter fun l => Pd (p l + e i')) \ _ := hQe ▸ unifOn_mem hl
      dsimp only
      rw [hCn, add_sub_cancel_left, ind_pos (mem_filter.1 (mem_sdiff.1 b1).1).2, mul_one]
    · refine le_of_eq (sum_eq_zero fun l _ => mul_zero _))
  dsimp only at h1 h2 h3 h4
  subst h1
  -- back to lengths
  choose! ix hix using fun d (hd : d ∈ D) => mem_image.1 (he.symm ▸ hd : d ∈ (range D.card).image e)
  have hix1 {d} (hd : d ∈ D) : ix d < D.card := mem_range.1 (hix d hd).1
  have key {d} (hd : d ∈ D) : p (ψ (ix d)) + d = p (ψ (ix d)) + e (ix d) := by rw [(hix d hd).2]
  have inj {d d'} (hd : d ∈ D) (hd' : d' ∈ D) (h : ix d = ix d') : d = d' := by rw [← (hix d hd).2, ← (hix d' hd').2, h]
  refine ⟨fun d => ψ (ix d), fun d hd d' hd' h => ?_, fun d hd => ?_, fun d hd d' hd' h => ?_, fun x => ?_⟩
  · exact inj (mem_coe.1 hd) (mem_coe.1 hd') (h3 _ (hix1 hd) _ (hix1 hd') h)
  · dsimp only; rw [key hd]; exact h2 _ (hix1 hd)
  · dsimp only at h
    rw [key hd, key hd'] at h
    exact inj (mem_coe.1 hd) (mem_coe.1 hd') (h4 _ (hix1 hd) _ (hix1 hd') h)
  · have h6 := h5 x
    have h7 : C (D.card, ψ) x = ∑ d ∈ D, ω x (p (ψ (ix d)) + d) := by
      rw [← hsumD fun d => ω x (p (ψ (ix d)) + d)]
      refine sum_congr rfl fun j hj => ?_
      have h8 := hem (mem_range.1 hj)
      have h9 : ix (e j) = j := hi (mem_coe.2 (hix _ h8).1) (mem_coe.2 hj) (hix _ h8).2
      dsimp only
      rw [h9]
    rw [h7] at h6
    have := hgs x le_rfl
    linarith only [h6, this]

end LargeTrees.Place

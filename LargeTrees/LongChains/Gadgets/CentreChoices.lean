import LargeTrees.LongChains.Pools.GreedyLists

/-!
# Classes 3/4: choices for a gadget with labelled neighbours of its centre

The centre gets the label `x`, the sides `H-x` and `H-1-x`. The neighbours of the centre may already be labelled (values `C`); the neighbours of the sides are not.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- **A gadget**, for all values `C` of the neighbours of its centre. -/
theorem gad_lists {q η : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (R : ℕ) (hR : 1 ≤ R) (hη : 0 < η) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {cut N : ℕ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
    {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Feasible H q → Pal cut q P base col al → 3*H ≤ 4*cut → 20*N ≤ H →
    prob (product P) (fun ω => ∃ C : Finset ℤ, C.card ≤ R ∧ (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) ∧
      (((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl (base ω) ∧ H - x ∈ Pl (base ω) ∧ H - 1 - x ∈ Pl (base ω)) ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut (base ω)) ∧
        ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card : ℝ) < c₁*H) ≤ η := by
  let R₁ := 2*R + 4 + 2^R
  obtain ⟨H₀, h0⟩ := pool_lists (a := 1/20) (q := q) (by norm_num) hq hq1 R₁ R hη
  refine ⟨(q/20^5)^R₁*(1/20)/2, by positivity, max H₀ (40*(R*R + 2*R + 10)), fun H hH cut N K A _ P base col al hF pal hcut hN => ?_⟩
  have hHR := le_of_max_le_right hH
  let v : (Fin R → Fin (H+2*N+1)) → Finset ℤ := fun f => univ.image fun i => ((f i : ℕ) : ℤ) - N
  have v1 (f) : (v f).card ≤ R := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have v2 (f) : ∀ c ∈ v f, -(N:ℤ) ≤ c ∧ c ≤ H + N := fun c hc => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hc
    have := (f i).2; omega
  let S : (Fin R → Fin (H+2*N+1)) → Finset ℕ := fun f => ((Icc ((3*H+9)/10) (4*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0).filter fun x : ℕ => ¬ ∃ c ∈ v f, ∃ c' ∈ v f, c ≠ c' ∧ (c - x).natAbs = (c' - x).natAbs
  let dr : (Fin R → Fin (H+2*N+1)) → ℕ → Finset (Completion.Draw H) := fun f x => univ.filter fun i : Completion.Draw H => (i.1 = false ∧ (i.2.1 = x ∨ i.2.1 = H - x ∨ i.2.1 = H - 1 - x)) ∨ (i.1 = true ∧ ∃ c ∈ v f, (c - x).natAbs = i.2.1)
  have rng (f) {x : ℕ} (hx : x ∈ S f) : (3*H ≤ 10*x ∧ 10*x ≤ 4*H) ∧ ∀ c ∈ v f, 0 < (c - x).natAbs ∧ 5*(c - x).natAbs ≤ 4*H ∧ (c - x).natAbs ≤ cut ∧ (c - x).natAbs < H := by
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := mem_filter.1 hx1
    rw [mem_Icc] at hx3
    refine ⟨by omega, fun c hc => ?_⟩
    have h1 := v2 f c hc
    have h2 : (c - x).natAbs ≠ 0 := fun h => hx4 ⟨c, hc, h⟩
    omega
  have h1 := h0 H (le_of_max_le_left hH) hF pal S dr ?_ (fun f => ⟨?_, ?_⟩) (fun f x => ?_) (fun f i => ?_) fun f x hx i hi => ?_
  · refine le_trans (pr_mono fun ω hb => ?_) h1
    obtain ⟨C, k1, k2, k3⟩ := hb
    obtain ⟨f, hf⟩ : ∃ f : Fin R → Fin (H+2*N+1), C ⊆ v f := by
      let e := C.equivFin.symm
      refine ⟨fun i => if h : i.1 < C.card then ⟨((e ⟨i.1, h⟩ : ℤ) + N).toNat, by have := k2 _ (e ⟨i.1, h⟩).2; omega⟩ else ⟨0, by omega⟩, fun c hc => ?_⟩
      have hi := (C.equivFin ⟨c, hc⟩).2
      refine mem_image.2 ⟨⟨(C.equivFin ⟨c, hc⟩).1, hi.trans_le k1⟩, mem_univ _, ?_⟩
      dsimp only
      rw [dif_pos hi]
      have h2 : (e ⟨(C.equivFin ⟨c, hc⟩).1, hi⟩ : ℤ) = c := by simp [e]
      have h3 := k2 c hc
      simp only [h2]; omega
    refine ⟨f, lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun x hx => ?_)) k3⟩
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨r1, r2⟩ := rng f hx1
    have hxH : x < H := by omega
    have put {y : ℕ} (hy : y < H) (h : y = x ∨ y = H - x ∨ y = H - 1 - x) : y ∈ Pl (base ω) :=
      mem_filter.2 ⟨mem_range.2 hy, hy, hx2 _ (mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, h⟩⟩)⟩
    refine mem_filter.2 ⟨mem_range.2 hxH, ⟨r1.2, r1.1⟩, ⟨put hxH (.inl rfl), put (by omega) (.inr (.inl rfl)), put (by omega) (.inr (.inr rfl))⟩, fun c hc => ?_, fun c hc c' hc' e => ?_⟩
    · obtain ⟨r3, r4, r5, r6⟩ := r2 c (hf hc)
      exact mem_filter.2 ⟨mem_range.2 r6, ⟨r3, r4, r5⟩, r6, hx2 _ (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, c, hf hc, rfl⟩⟩)⟩
    · exact Classical.byContradiction fun hne => (mem_filter.1 hx1).2 ⟨c, hf hc, c', hf hc', hne, e⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc (H+2*N+1)^R ≤ (2*H)^R := Nat.pow_le_pow_left (by omega) _
      _ = 2^R*H^R := mul_pow _ _ _
      _ ≤ R₁*H^R := Nat.mul_le_mul_right _ (show 2^R ≤ 2*R + 4 + 2^R from Nat.le_add_left _ _)
  · have h2 : (S f).card + 2*R + R*R + 1 ≥ (Icc ((3*H+9)/10) (4*H/10)).card := by
      have e1 := filter_card_add_filter_neg_card_eq_card (s := Icc ((3*H+9)/10) (4*H/10)) fun x : ℕ => ∃ c ∈ v f, (c - x).natAbs = 0
      have e2 := filter_card_add_filter_neg_card_eq_card (s := (Icc ((3*H+9)/10) (4*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0) fun x : ℕ => ∃ c ∈ v f, ∃ c' ∈ v f, c ≠ c' ∧ (c - x).natAbs = (c' - x).natAbs
      have e3 := (dist_card (v f) (Icc ((3*H+9)/10) (4*H/10)) 0).trans (Nat.mul_le_mul_left 2 (v1 f))
      have e4 := (eq_dist_card (v f) ((Icc ((3*H+9)/10) (4*H/10)).filter fun x : ℕ => ¬ ∃ c ∈ v f, (c - x).natAbs = 0)).trans (Nat.mul_le_mul (v1 f) (v1 f))
      show (filter _ (filter _ _)).card + 2*R + R*R + 1 ≥ _
      omega
    rw [Nat.card_Icc] at h2
    have h3 : H ≤ 20*(S f).card := by omega
    have h4 : (H:ℝ) ≤ 20*(S f).card := by exact_mod_cast h3
    linarith
  · refine (card_le_card (t := range H) fun x hx => mem_range.2 ?_).trans (card_range H).le
    have := (rng f hx).1; omega
  · refine (card_le_card_of_injOn (t := ({(false, x), (false, H - x), (false, H - 1 - x)} : Finset (Bool × ℕ)) ∪ (v f).image fun c : ℤ => (true, (c - x).natAbs)) (fun i : Completion.Draw H => (i.1, i.2.1)) (fun i hi => ?_) fun i _ i' _ e => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add card_le_three (card_image_le.trans (v1 f))).trans (show 3 + R ≤ 2*R + 4 + 2^R from Nat.le_add_right_of_le (by omega))))
    · rcases (mem_filter.1 (mem_coe.1 hi)).2 with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, c, hc, h2⟩
      · exact mem_coe.2 (mem_union_left _ (mem_insert.2 (.inl (by dsimp only; rw [h1, h2]))))
      · exact mem_coe.2 (mem_union_left _ (mem_insert_of_mem (mem_insert.2 (.inl (by dsimp only; rw [h1, h2])))))
      · exact mem_coe.2 (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.2 (by dsimp only; rw [h1, h2])))))
      · exact mem_coe.2 (mem_union_right _ (mem_image.2 ⟨c, hc, by dsimp only; rw [h1, h2]⟩))
    · exact Prod.ext (Prod.mk.inj e).1 (Fin.ext (Prod.mk.inj e).2)
  · refine (card_le_card (t := ({i.2.1, H - i.2.1, H - 1 - i.2.1} : Finset ℕ) ∪ (S f).filter fun x : ℕ => ∃ c ∈ v f, (c - x).natAbs = i.2.1) fun x hx => ?_).trans ((card_union_le _ _).trans ?_)
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rcases (mem_filter.1 hx2).2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := (rng f hx1).1
        exact mem_union_left _ (by simp only [mem_insert, mem_singleton]; omega)
      · exact mem_union_right _ (mem_filter.2 ⟨hx1, h2⟩)
    · have h1 := (dist_card (v f) (S f) i.2.1).trans (Nat.mul_le_mul_left 2 (v1 f))
      refine (Nat.add_le_add card_le_three (le_trans (le_of_eq (by congr)) h1)).trans (show 3 + 2*R ≤ 2*R + 4 + 2^R from Nat.le_add_right_of_le (by omega))
  · have hn : 20 ≤ H := by omega
    obtain ⟨i1, i2⟩ := i
    rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, c, hc, h2⟩
    · dsimp only at h1; subst h1; exact (pProb_bounds hn hq i2).1
    · dsimp only at h1 h2; subst h1
      have := (rng f hx).2 c hc
      rw [h2] at this
      exact (dProb_bounds hn hq (mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩)).1

end LargeTrees.LongChains

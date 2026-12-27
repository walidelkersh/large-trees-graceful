import LargeTrees.LongChains.Pools.GreedyLists

/-!
# Classes 3/4: a leaf gadget with prescribed parity

The parity of the last holes is fixed by the label `x` of the centre of a gadget with one link; `x` has a prescribed parity.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- **A leaf gadget with prescribed parity**, for all labels `c` of its neighbour. -/
theorem gad_par_lists {q η : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hη : 0 < η) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ {cut : ℕ} {K A : Type} [Fintype A] {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Hue}
    {col : Fin 4 × Fin H → (Tr2 H → A) → Option K} {al : Fin 4 × Fin H → K → ℝ}, Feasible H q → Pal cut q P base col al → 3*H ≤ 4*cut →
    prob (product P) (fun ω => ∃ c < H, ∃ ε < 2, (((range H).filter fun x : ℕ => x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl (base ω) ∧ H - x ∈ Pl (base ω) ∧ H - 1 - x ∈ Pl (base ω)) ∧
      ((c:ℤ) - x).natAbs ∈ Dl cut (base ω)).card : ℝ) < c₁*H) ≤ η := by
  obtain ⟨H₀, h0⟩ := pool_lists (a := 1/30) (q := q) (by norm_num) hq hq1 5 1 hη
  refine ⟨(q/20^5)^5*(1/30)/2, by positivity, max H₀ 400, fun H hH cut K A _ P base col al hF pal hcut => ?_⟩
  have hH400 : 400 ≤ H := le_of_max_le_right hH
  let S : Fin H × Fin 2 → Finset ℕ := fun j => (Icc ((3*H+9)/10) (4*H/10)).filter fun x => x % 2 = j.2.1 ∧ x ≠ j.1.1
  let dr : Fin H × Fin 2 → ℕ → Finset (Completion.Draw H) := fun j x =>
    univ.filter fun i : Completion.Draw H => (i.1 = false ∧ (i.2.1 = x ∨ i.2.1 = H - x ∨ i.2.1 = H - 1 - x)) ∨ (i.1 = true ∧ ((j.1.1 : ℤ) - x).natAbs = i.2.1)
  have rng (j : Fin H × Fin 2) {x : ℕ} (hx : x ∈ S j) : (3*H ≤ 10*x ∧ 10*x ≤ 4*H) ∧
      0 < ((j.1.1 : ℤ) - x).natAbs ∧ 5*((j.1.1 : ℤ) - x).natAbs ≤ 4*H ∧ ((j.1.1 : ℤ) - x).natAbs ≤ cut ∧ ((j.1.1 : ℤ) - x).natAbs < H := by
    obtain ⟨hx1, _, hx3⟩ := mem_filter.1 hx
    rw [mem_Icc] at hx1
    have hj1 : j.1.1 < H := j.1.2
    omega
  have h1 := h0 H (le_of_max_le_left hH) hF pal S dr ?_ (fun j => ⟨?_, ?_⟩) (fun j x => ?_) (fun j i => ?_) fun j x hx i hi => ?_
  · refine le_trans (pr_mono fun ω hb => ?_) h1
    obtain ⟨c, hc, ε, hε, k3⟩ := hb
    refine ⟨(⟨c, hc⟩, ⟨ε, hε⟩), lt_of_le_of_lt (Nat.cast_le.2 (card_le_card fun x hx => ?_)) k3⟩
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨r1, r2, r3, r4, r5⟩ := rng (⟨c, hc⟩, ⟨ε, hε⟩) hx1
    have hxH : x < H := by omega
    have hpar : x % 2 = ε := (mem_filter.1 hx1).2.1
    have put {y : ℕ} (hy : y < H) (h : y = x ∨ y = H - x ∨ y = H - 1 - x) : y ∈ Pl (base ω) :=
      mem_filter.2 ⟨mem_range.2 hy, hy, hx2 _ (mem_filter.2 ⟨mem_univ _, .inl ⟨rfl, h⟩⟩)⟩
    refine mem_filter.2 ⟨mem_range.2 hxH, hpar, ⟨r1.2, r1.1⟩, ⟨put hxH (.inl rfl), put (by omega) (.inr (.inl rfl)), put (by omega) (.inr (.inr rfl))⟩, ?_⟩
    exact mem_filter.2 ⟨mem_range.2 r5, ⟨r2, r3, r4⟩, r5, hx2 _ (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, rfl⟩⟩)⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_one]
    omega
  · have h2 : H/30 + 2 ≤ (S j).card + 1 := by
      have hj2 : j.2.1 < 2 := j.2.2
      refine le_trans ?_ (card_insert_le j.1.1 (S j))
      refine le_card_of_inj_on_range (fun k => 2*((3*H+9)/20 + 1 + k) + j.2.1) (fun k hk => ?_) fun k _ k' _ e => by dsimp only at e; omega
      dsimp only
      by_cases hxc : 2*((3*H+9)/20 + 1 + k) + j.2.1 = j.1.1
      · exact mem_insert.2 (.inl hxc)
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_Icc.2 ⟨(by omega), (by omega)⟩, (by omega), hxc⟩)
    have h3 : H ≤ 30*(S j).card := by omega
    have h4 : (H:ℝ) ≤ 30*(S j).card := by exact_mod_cast h3
    linarith
  · refine (card_le_card (t := range H) fun x hx => mem_range.2 ?_).trans (card_range H).le
    have := (rng j hx).1; omega
  · refine (card_le_card_of_injOn (t := ({(false, x), (false, H - x), (false, H - 1 - x)} : Finset (Bool × ℕ)) ∪ {(true, ((j.1.1 : ℤ) - x).natAbs)})
      (fun i : Completion.Draw H => (i.1, i.2.1)) (fun i hi => ?_) fun i _ i' _ e => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add card_le_three (card_singleton _).le).trans (by norm_num)))
    · rcases (mem_filter.1 (mem_coe.1 hi)).2 with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
      · exact mem_coe.2 (mem_union_left _ (mem_insert.2 (.inl (by dsimp only; rw [h1, h2]))))
      · exact mem_coe.2 (mem_union_left _ (mem_insert_of_mem (mem_insert.2 (.inl (by dsimp only; rw [h1, h2])))))
      · exact mem_coe.2 (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.2 (by dsimp only; rw [h1, h2])))))
      · exact mem_coe.2 (mem_union_right _ (mem_singleton.2 (by dsimp only; rw [h1, h2])))
    · exact Prod.ext (Prod.mk.inj e).1 (Fin.ext (Prod.mk.inj e).2)
  · refine (card_le_card (t := ({i.2.1, H - i.2.1, H - 1 - i.2.1} : Finset ℕ) ∪ (S j).filter fun x : ℕ => ∃ c ∈ ({(j.1.1 : ℤ)} : Finset ℤ), (c - x).natAbs = i.2.1) fun x hx => ?_).trans ((card_union_le _ _).trans ?_)
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rcases (mem_filter.1 hx2).2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := (rng j hx1).1
        exact mem_union_left _ (by simp only [mem_insert, mem_singleton]; omega)
      · exact mem_union_right _ (mem_filter.2 ⟨hx1, _, mem_singleton_self _, h2⟩)
    · have h1 := (dist_card {(j.1.1 : ℤ)} (S j) i.2.1).trans (Nat.mul_le_mul_left 2 (card_singleton ((j.1.1 : ℤ))).le)
      exact (Nat.add_le_add card_le_three (le_trans (le_of_eq (by congr)) h1)).trans (by decide)
  · have hn : 20 ≤ H := by omega
    obtain ⟨i1, i2⟩ := i
    rcases (mem_filter.1 hi).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1; subst h1; exact (pProb_bounds hn hq i2).1
    · dsimp only at h1 h2; subst h1
      have := (rng j hx).2
      rw [h2] at this
      exact (dProb_bounds hn hq (mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩)).1
end LargeTrees.LongChains

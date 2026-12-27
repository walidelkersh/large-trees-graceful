import Mathlib

/-!
# Classes 3/4: choosing the signs of the port coordinates (Younso, `automatic_midpoint_ports.tex` §2)

Every unit (group or short pair) causes at most two nonzero changes `±1`, with a prescribed relation between their signs.
`signs`: the unit signs can be chosen so that all partial sums in depth order lie in `[-1, 3]` (the paper's `[-4, 12]`).
The paper follows alternating cycles; here one pair of consecutive changes is cancelled at a time.
-/

namespace LargeTrees.LongChains
open Finset

/-- Consecutive changes are paired: pair `e` has changes `α e * σ (i e)`, `β e * σ (j e)`. -/
theorem pair_signs {ι : Type*} [DecidableEq ι] : ∀ (n : ℕ) (E : Finset ℕ), E.card = n → ∀ (i j : ℕ → ι) (α β : ℕ → ℤ), (∀ e, α e = 1 ∨ α e = -1) → (∀ e, β e = 1 ∨ β e = -1) →
    (∀ v, (E.filter fun e => i e = v).card + (E.filter fun e => j e = v).card ≤ 2) →
    ∃ σ : ι → ℤ, (∀ v, σ v = 1 ∨ σ v = -1) ∧ ∀ k, ∑ e ∈ E.filter (· < k), (α e * σ (i e) + β e * σ (j e)) = 0 ∨ ∑ e ∈ E.filter (· < k), (α e * σ (i e) + β e * σ (j e)) = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hE i j α β hα hβ hd
  by_cases hl : ∃ e ∈ E, i e ≠ j e
  · obtain ⟨e, he, hij⟩ := hl
    -- cancel the pair `e`: `σ (j e) = c * σ (i e)`
    obtain ⟨c, hc⟩ : ∃ c, c = -(α e * β e) := ⟨_, rfl⟩
    have hc1 : c = 1 ∨ c = -1 := by rcases hα e with h | h <;> rcases hβ e with h' | h' <;> simp [hc, h, h']
    let r : ι → ι := fun v => if v = j e then i e else v
    let g : ι → ℤ := fun v => if v = j e then c else 1
    have hg (v) : g v = 1 ∨ g v = -1 := by dsimp only [g]; split_ifs; exacts [hc1, .inl rfl]
    have mul1 {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x*y = 1 ∨ x*y = -1 := by rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
    obtain ⟨σ, h1, h2⟩ := ih (E.erase e).card (by rw [← hE]; exact card_erase_lt_of_mem he) (E.erase e) rfl (fun x => r (i x)) (fun x => r (j x)) (fun x => α x * g (i x)) (fun x => β x * g (j x))
      (fun x => mul1 (hα x) (hg _)) (fun x => mul1 (hβ x) (hg _)) fun v => by
        have split1 (f : ℕ → ι) (v) (hv : v ≠ j e) : (((E.erase e).filter fun x => r (f x) = v).card) ≤ ((E.erase e).filter fun x => f x = v).card + if v = i e then ((E.erase e).filter fun x => f x = j e).card else 0 := by
          split_ifs with h
          · rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ a b => hv (a.symm.trans b))]
            refine card_le_card fun x hx => ?_
            simp only [mem_filter, mem_union, r] at hx ⊢
            split_ifs at hx with h3
            · exact .inr ⟨hx.1, h3⟩
            · exact .inl hx
          · rw [add_zero]
            refine card_le_card fun x hx => ?_
            simp only [mem_filter, r] at hx ⊢
            split_ifs at hx with h3
            · exact absurd hx.2.symm h
            · exact hx
        show ((E.erase e).filter fun x => r (i x) = v).card + ((E.erase e).filter fun x => r (j x) = v).card ≤ 2
        by_cases hv : v = j e
        · have h0 (f : ℕ → ι) : ((E.erase e).filter fun x => r (f x) = v).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx => by
            simp only [r] at hx; split_ifs at hx with h3
            · exact hij (hx.trans hv)
            · exact h3 (hx.trans hv))
          rw [h0, h0]; exact Nat.zero_le _
        · have er (f : ℕ → ι) (w) : ((E.erase e).filter fun x => f x = w).card + (if f e = w then 1 else 0) = (E.filter fun x => f x = w).card := by
            rw [filter_erase]
            split_ifs with h
            · exact card_erase_add_one (mem_filter.2 ⟨he, h⟩)
            · rw [add_zero, erase_eq_of_not_mem (show e ∉ E.filter (fun x => f x = w) from fun hx => h (mem_filter.1 hx).2)]
          have a1 := split1 i v hv; have a2 := split1 j v hv
          have b1 := er i v; have b2 := er j v; have b3 := er i (j e); have b4 := er j (j e)
          have d1 := hd v; have d2 := hd (j e)
          rw [if_neg (Ne.symm hv)] at b2; rw [if_neg hij] at b3; rw [if_pos rfl] at b4
          by_cases h : v = i e
          · rw [if_pos h] at a1 a2; rw [if_pos h.symm] at b1; omega
          · rw [if_neg h] at a1 a2; rw [if_neg (Ne.symm h)] at b1; omega
    refine ⟨fun v => g v * σ (r v), fun v => mul1 (hg v) (h1 _), fun k => ?_⟩
    have e0 : α e * (g (i e) * σ (r (i e))) + β e * (g (j e) * σ (r (j e))) = 0 := by
      have g1 : g (i e) = 1 := if_neg hij
      have g2 : g (j e) = c := if_pos rfl
      have r1 : r (i e) = i e := if_neg hij
      have r2 : r (j e) = i e := if_pos rfl
      rw [g1, g2, r1, r2, hc]
      rcases hβ e with h | h <;> rw [h] <;> ring
    have e1 : ∑ x ∈ E.filter (· < k), (α x * (g (i x) * σ (r (i x))) + β x * (g (j x) * σ (r (j x)))) =
        ∑ x ∈ (E.erase e).filter (· < k), (α x * g (i x) * σ (r (i x)) + β x * g (j x) * σ (r (j x))) := by
      rw [filter_erase]
      by_cases hk : e ∈ E.filter (· < k)
      · rw [← add_sum_erase _ _ hk, e0, zero_add]; exact sum_congr rfl fun x _ => by ring
      · rw [erase_eq_of_not_mem hk]; exact sum_congr rfl fun x _ => by ring
    rw [e1]; exact h2 k
  · -- every pair belongs to one unit
    push_neg at hl
    have inj : ∀ x ∈ E, ∀ y ∈ E, i x = i y → x = y := fun x hx y hy hxy => by
      refine Classical.byContradiction fun hne => ?_
      have h1 : 2 ≤ (E.filter fun e => i e = i x).card := by
        rw [← card_pair hne]; exact card_le_card fun z hz => by
          rcases mem_insert.1 hz with rfl | hz
          · exact mem_filter.2 ⟨hx, rfl⟩
          · rw [mem_singleton.1 hz]; exact mem_filter.2 ⟨hy, hxy.symm⟩
      have h2 : (E.filter fun e => j e = i x) = E.filter fun e => i e = i x := filter_congr fun e he => by rw [hl e he]
      have := hd (i x); rw [h2] at this; omega
    let bad : Finset ℕ := E.filter fun e => α e + β e ≠ 0
    let want : ℕ → ℤ := fun e => α e * (-1)^(bad.filter (· < e)).card
    classical
    let σ : ι → ℤ := fun v => if h : ∃ e ∈ E, i e = v then want h.choose else 1
    have hw (e) : want e = 1 ∨ want e = -1 := by
      dsimp only [want]; rcases hα e with h | h <;> rcases neg_one_pow_eq_or ℤ (bad.filter (· < e)).card with h' | h' <;> simp [h, h']
    have hσ (e) (he : e ∈ E) : σ (i e) = want e := by
      have hx : ∃ x ∈ E, i x = i e := ⟨e, he, rfl⟩
      dsimp only [σ]; rw [dif_pos hx, inj _ hx.choose_spec.1 e he hx.choose_spec.2]
    refine ⟨σ, fun v => by dsimp only [σ]; split_ifs; exacts [hw _, .inl rfl], fun k => ?_⟩
    have val (e) (he : e ∈ E) : α e * σ (i e) + β e * σ (j e) = if e ∈ bad then 2*(-1)^(bad.filter (· < e)).card else 0 := by
      rw [← hl e he, hσ e he]
      dsimp only [want]
      split_ifs with h
      · have h' := (mem_filter.1 h).2
        rcases hα e with a | a <;> rcases hβ e with b | b <;> rw [a, b] at h' ⊢ <;> first | (exfalso; revert h'; norm_num; done) | ring
      · have h' : α e + β e = 0 := Classical.byContradiction fun h0 => h (mem_filter.2 ⟨he, h0⟩)
        rw [← add_mul, h', zero_mul]
    have main : ∀ k, ∑ e ∈ E.filter (· < k), (α e * σ (i e) + β e * σ (j e)) = if Even (bad.filter (· < k)).card then 0 else 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have s1 (S : Finset ℕ) : S.filter (· < k+1) = if k ∈ S then insert k (S.filter (· < k)) else S.filter (· < k) := by
          split_ifs with h <;> ext x <;> simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq]
          · constructor
            · rintro ⟨a, b | b⟩; exacts [.inr ⟨a, b⟩, .inl b]
            · rintro (rfl | b); exacts [⟨h, .inr rfl⟩, ⟨b.1, .inl b.2⟩]
          · exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_right fun e => h (e ▸ a)⟩, fun ⟨a, b⟩ => ⟨a, .inl b⟩⟩
        have nk (S : Finset ℕ) : k ∉ S.filter (· < k) := fun h => lt_irrefl _ (mem_filter.1 h).2
        rw [s1 E, s1 bad]
        by_cases hk : k ∈ E
        · rw [if_pos hk, sum_insert (nk _), ihk, val k hk]
          by_cases hb : k ∈ bad
          · rw [if_pos hb, if_pos hb, card_insert_of_not_mem (nk _)]
            rcases Nat.even_or_odd (bad.filter (· < k)).card with h | h
            · rw [if_pos h, h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h.add_one)]; norm_num
            · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow, if_pos h.add_one]; norm_num
          · rw [if_neg hb, if_neg hb, zero_add]
        · rw [if_neg hk, ihk, if_neg fun hb => hk (mem_filter.1 hb).1]
    rw [main]; split_ifs; exacts [.inl rfl, .inr rfl]

/-- Sum over the marked positions below `n`, in terms of their enumeration. -/
theorem sum_marked (Z : ℕ → Prop) [DecidablePred Z] (f : ℕ → ℤ) : ∀ n, ∑ x ∈ (range n).filter Z, f x = ∑ k ∈ range (Nat.count Z n), f (Nat.nth Z k)
  | 0 => by simp
  | n + 1 => by
    rw [range_succ, filter_insert, Nat.count_succ]
    split_ifs with h
    · rw [sum_insert (by simp), sum_marked Z f n, sum_range_succ, Nat.nth_count h, add_comm]
    · rw [sum_marked Z f n, add_zero]

theorem sum_pairs (g : ℕ → ℤ) : ∀ m, ∑ k ∈ range (2*m), g k = ∑ e ∈ range m, (g (2*e) + g (2*e+1))
  | 0 => by simp
  | m + 1 => by rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, sum_pairs g m, sum_range_succ]; ring

/-- **Signs.** Marked positions `x` carry changes `γ x * σ (u x)`; every unit owns at most two of them. -/
theorem signs {ι : Type*} [DecidableEq ι] (Z : Finset ℕ) (u : ℕ → ι) (γ : ℕ → ℤ) (hγ : ∀ x, γ x = 1 ∨ γ x = -1) (hu : ∀ v, (Z.filter fun x => u x = v).card ≤ 2) :
    ∃ σ : ι → ℤ, (∀ v, σ v = 1 ∨ σ v = -1) ∧ ∀ n, ∑ x ∈ Z.filter (· < n), γ x * σ (u x) ∈ Set.Icc (-1 : ℤ) 3 := by
  let p : ℕ → Prop := (· ∈ Z)
  have hfin : (setOf p).Finite := Z.finite_toSet
  have hcard : hfin.toFinset.card = Z.card := congrArg card (by ext x; simp [p])
  have mem (k) (h : k < Z.card) : Nat.nth p k ∈ Z := Nat.nth_mem_of_lt_card hfin (by rwa [hcard])
  have inj {k l} (h : k < Z.card) (h' : l < Z.card) (e : Nat.nth p k = Nat.nth p l) : k = l := Nat.nth_injOn hfin (show k < hfin.toFinset.card by rw [hcard]; exact h) (show l < hfin.toFinset.card by rw [hcard]; exact h') e
  obtain ⟨σ, h1, h2⟩ := pair_signs _ (range (Z.card/2)) rfl (fun e => u (Nat.nth p (2*e))) (fun e => u (Nat.nth p (2*e+1))) (fun e => γ (Nat.nth p (2*e))) (fun e => γ (Nat.nth p (2*e+1)))
    (fun _ => hγ _) (fun _ => hγ _) fun v => by
      refine le_trans ?_ (hu v)
      rw [← card_image_of_injOn (s := (range (Z.card/2)).filter fun e => u (Nat.nth p (2*e)) = v) (f := fun e => Nat.nth p (2*e)) fun a ha b hb e => by
          have ha := mem_range.1 (mem_filter.1 ha).1; have hb := mem_range.1 (mem_filter.1 hb).1
          have := inj (by omega) (by omega) e; omega,
        ← card_image_of_injOn (s := (range (Z.card/2)).filter fun e => u (Nat.nth p (2*e+1)) = v) (f := fun e => Nat.nth p (2*e+1)) fun a ha b hb e => by
          have ha := mem_range.1 (mem_filter.1 ha).1; have hb := mem_range.1 (mem_filter.1 hb).1
          have := inj (by omega) (by omega) e; omega,
        ← card_union_of_disjoint]
      · refine card_le_card fun x hx => ?_
        rcases mem_union.1 hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hx <;> obtain ⟨he, he'⟩ := mem_filter.1 he <;> have := mem_range.1 he
        · exact mem_filter.2 ⟨mem _ (by omega), he'⟩
        · exact mem_filter.2 ⟨mem _ (by omega), he'⟩
      · rw [disjoint_left]; intro x hx hx'
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; obtain ⟨b, hb, e⟩ := mem_image.1 hx'
        have ha := mem_range.1 (mem_filter.1 ha).1; have hb := mem_range.1 (mem_filter.1 hb).1
        have := inj (by omega) (by omega) e; omega
  refine ⟨σ, h1, fun n => ?_⟩
  have e1 : Z.filter (· < n) = (range n).filter p := by ext x; simp [p, and_comm]
  rw [e1, sum_marked p (fun x => γ x * σ (u x)) n]
  have hc : Nat.count p n ≤ Z.card := by rw [Nat.count_eq_card_filter_range, ← e1]; exact card_le_card (filter_subset _ _)
  have one (x) : γ x * σ (u x) = 1 ∨ γ x * σ (u x) = -1 := by rcases hγ x with a | a <;> rcases h1 (u x) with b | b <;> simp [a, b]
  obtain ⟨m, hm⟩ := Nat.even_or_odd' (Nat.count p n)
  have h3 := h2 m
  rw [show (range (Z.card/2)).filter (· < m) = range m by ext x; simp only [mem_filter, mem_range]; omega, ← sum_pairs fun k => γ (Nat.nth p k) * σ (u (Nat.nth p k))] at h3
  rcases hm with hm | hm
  · rw [hm]; rcases h3 with h | h <;> rw [h] <;> constructor <;> norm_num
  · rw [hm, sum_range_succ]
    rcases h3 with h | h <;> rcases one (Nat.nth p (2*m)) with h' | h' <;> rw [h, h'] <;> constructor <;> norm_num

end LargeTrees.LongChains

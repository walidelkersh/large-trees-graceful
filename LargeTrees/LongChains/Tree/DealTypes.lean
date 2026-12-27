import LargeTrees.LongChains.Tree.DealPieces

/-!
# Classes 3/4: rows with equal statistics

Pieces `P` with statistics `τ p` in a finite type and demand `f p`. They are dealt out to `K` rows with two halves each: every half gets the same number of pieces with every statistics.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

private noncomputable def dealOneFun {P : Type} {K n : ℕ} (Q : Finset P)
    (g : Fin (2 * n) × Fin K ≃ Q) (p : P) : Option (Fin K × Bool) :=
  if hp : p ∈ Q then
    some ((g.symm ⟨p, hp⟩).2, decide (n ≤ (g.symm ⟨p, hp⟩).1.val))
  else none

private lemma dealOneFun_of_mem {P : Type} {K n : ℕ} (Q : Finset P)
    (g : Fin (2 * n) × Fin K ≃ Q) {p : P} (hp : p ∈ Q) :
    dealOneFun Q g p = some ((g.symm ⟨p, hp⟩).2, decide (n ≤ (g.symm ⟨p, hp⟩).1.val)) := by
  unfold dealOneFun
  exact dif_pos hp

private lemma dealOneFun_of_not_mem {P : Type} {K n : ℕ} (Q : Finset P)
    (g : Fin (2 * n) × Fin K ≃ Q) {p : P} (hp : p ∉ Q) :
    dealOneFun Q g p = none := by
  unfold dealOneFun
  exact dif_neg hp

private lemma dealOneFun_apply_g {P : Type} {K n : ℕ} (Q : Finset P)
    (g : Fin (2 * n) × Fin K ≃ Q) (j : Fin (2 * n)) (c : Fin K) :
    dealOneFun Q g (g (j, c)).1 = some (c, decide (n ≤ j.val)) := by
  have hp : (g (j, c)).1 ∈ Q := (g (j, c)).2
  rw [dealOneFun_of_mem Q g hp]
  have hsub : (⟨(g (j, c)).1, hp⟩ : Q) = g (j, c) := Subtype.ext rfl
  rw [hsub, Equiv.symm_apply_apply]

private lemma dealOneFun_eq_some {P : Type} {K n : ℕ} (Q : Finset P)
    (g : Fin (2 * n) × Fin K ≃ Q) {p : P} {c : Fin K} {β : Bool}
    (hr : dealOneFun Q g p = some (c, β)) :
    ∃ j : Fin (2 * n), decide (n ≤ j.val) = β ∧ (g (j, c)).1 = p := by
  by_cases hpQ : p ∈ Q
  · rw [dealOneFun_of_mem Q g hpQ] at hr
    have hjc := Prod.mk.inj (Option.some.inj hr)
    refine ⟨(g.symm ⟨p, hpQ⟩).1, hjc.2, ?_⟩
    have hp_eq : (g (g.symm ⟨p, hpQ⟩)).1 = p :=
      congrArg Subtype.val (g.apply_symm_apply ⟨p, hpQ⟩)
    calc (g ((g.symm ⟨p, hpQ⟩).1, c)).1
        = (g ((g.symm ⟨p, hpQ⟩).1, (g.symm ⟨p, hpQ⟩).2)).1 := by rw [← hjc.1]
      _ = (g (g.symm ⟨p, hpQ⟩)).1 := by rw [Prod.mk.eta]
      _ = p := hp_eq
  · rw [dealOneFun_of_not_mem Q g hpQ] at hr
    cases hr

private lemma card_half_filter (n : ℕ) (β : Bool) :
    ((univ : Finset (Fin (2 * n))).filter fun j => decide (n ≤ j.val) = β).card = n := by
  refine Eq.trans ?_ (card_fin n)
  cases β
  · refine (card_bij (s := (univ : Finset (Fin n)))
        (fun k _ => ⟨k.val, by have hk := k.isLt; omega⟩) ?_ ?_ ?_).symm
    · intro k _
      have hk := k.isLt
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show decide (n ≤ k.val) = false
      exact (Bool.decide_false_iff _).2 (by omega)
    · intro k₁ _ k₂ _ heq
      have hv : k₁.val = k₂.val := Fin.mk.inj_iff.1 heq
      exact Fin.ext hv
    · intro j hj
      have hj' := j.isLt
      have hdec : decide (n ≤ j.val) = false := (mem_filter.1 hj).2
      have hlt : j.val < n := Nat.lt_of_not_le ((Bool.decide_false_iff _).1 hdec)
      exact ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
  · refine (card_bij (s := (univ : Finset (Fin n)))
        (fun k _ => ⟨n + k.val, by have hk := k.isLt; omega⟩) ?_ ?_ ?_).symm
    · intro k _
      have hk := k.isLt
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show decide (n ≤ n + k.val) = true
      exact (Bool.decide_iff _).2 (by omega)
    · intro k₁ _ k₂ _ heq
      have hv : n + k₁.val = n + k₂.val := Fin.mk.inj_iff.1 heq
      exact Fin.ext (by omega)
    · intro j hj
      have hj' := j.isLt
      have hdec : decide (n ≤ j.val) = true := (mem_filter.1 hj).2
      have hle : n ≤ j.val := (Bool.decide_iff _).1 hdec
      exact ⟨⟨j.val - n, by omega⟩, mem_univ _, Fin.ext (show n + (j.val - n) = j.val by omega)⟩

private lemma deal_one {P : Type} (Pt : Finset P) (f : P → ℤ)
    {a : ℤ} (ha : 0 ≤ a) (hf : ∀ p ∈ Pt, |f p| ≤ a) {K : ℕ} (hK : 0 < K) :
    ∃ r₀ : P → Option (Fin K × Bool),
      (∀ z : Fin K × Bool, (Pt.filter fun p => r₀ p = some z).card = Pt.card / (2 * K)) ∧
      (Pt.filter fun p => r₀ p = none).card ≤ 2 * K ∧
      ∀ c c' : Fin K,
        |∑ p ∈ Pt.filter (fun p => ∃ β, r₀ p = some (c, β)), f p -
          ∑ p ∈ Pt.filter (fun p => ∃ β, r₀ p = some (c', β)), f p| ≤ 2 * a := by
  let n : ℕ := Pt.card / (2 * K)
  have hle : (2 * n) * K ≤ Pt.card := by
    calc (2 * n) * K = n * (2 * K) := by ring
      _ ≤ Pt.card := Nat.div_mul_le_self Pt.card (2 * K)
  obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hle
  let eqv : Fin ((2 * n) * K) ≃ Q := (Finset.equivFinOfCardEq hQcard).symm
  obtain ⟨e, he⟩ := deal (n := 2 * n) (K := K) (fun i => f (eqv i).1) ha
    fun i => hf (eqv i).1 (hQsub (eqv i).2)
  let g : Fin (2 * n) × Fin K ≃ Q := e.trans eqv
  refine ⟨dealOneFun Q g, ?_, ?_, ?_⟩
  · rintro ⟨c, β⟩
    have hbij :
        (Pt.filter fun p => dealOneFun Q g p = some (c, β)).card =
          ((univ : Finset (Fin (2 * n))).filter fun j => decide (n ≤ j.val) = β).card := by
      refine (card_bij
          (s := (univ : Finset (Fin (2 * n))).filter fun j => decide (n ≤ j.val) = β)
          (fun j _ => (g (j, c)).1) ?_ ?_ ?_).symm
      · intro j hj
        have hdec : decide (n ≤ j.val) = β := (mem_filter.1 hj).2
        refine mem_filter.2 ⟨hQsub (g (j, c)).2, ?_⟩
        rw [dealOneFun_apply_g, hdec]
      · intro j₁ _ j₂ _ heq
        have hg : g (j₁, c) = g (j₂, c) := Subtype.ext heq
        exact (Prod.mk.inj (g.injective hg)).1
      · intro p hp
        have hr : dealOneFun Q g p = some (c, β) := (mem_filter.1 hp).2
        obtain ⟨j, hdec, hj⟩ := dealOneFun_eq_some Q g hr
        exact ⟨j, mem_filter.2 ⟨mem_univ _, hdec⟩, hj⟩
    rw [hbij]
    exact card_half_filter n β
  · have hnone : Pt.filter (fun p => dealOneFun Q g p = none) = Pt \ Q := by
      ext p
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hpPt, hpnone⟩
        refine ⟨hpPt, fun hpQ => ?_⟩
        rw [dealOneFun_of_mem Q g hpQ] at hpnone
        cases hpnone
      · rintro ⟨hpPt, hpQ⟩
        exact ⟨hpPt, dealOneFun_of_not_mem Q g hpQ⟩
    have hmul : (2 * n) * K = (2 * K) * n := by ring
    have hdm : Pt.card % (2 * K) + (2 * K) * n = Pt.card := Nat.mod_add_div Pt.card (2 * K)
    rw [hnone, card_sdiff hQsub, hQcard, hmul, ← hdm, Nat.add_sub_cancel_right]
    exact (Nat.mod_lt Pt.card (by omega)).le
  · have hsum (c : Fin K) :
        ∑ p ∈ Pt.filter (fun p => ∃ β, dealOneFun Q g p = some (c, β)), f p =
          ∑ j : Fin (2 * n), f (g (j, c)).1 := by
      refine (sum_bij (s := (univ : Finset (Fin (2 * n))))
          (fun j _ => (g (j, c)).1) ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro j _
        exact mem_filter.2 ⟨hQsub (g (j, c)).2, decide (n ≤ j.val), dealOneFun_apply_g Q g j c⟩
      · intro j₁ _ j₂ _ heq
        have hg : g (j₁, c) = g (j₂, c) := Subtype.ext heq
        exact (Prod.mk.inj (g.injective hg)).1
      · intro p hp
        have hex : ∃ β, dealOneFun Q g p = some (c, β) := (mem_filter.1 hp).2
        rcases hex with ⟨β, hr⟩
        obtain ⟨j, -, hj⟩ := dealOneFun_eq_some Q g hr
        exact ⟨j, mem_univ _, hj⟩
    intro c c'
    rw [hsum c, hsum c']
    dsimp only [g]
    simp only [Equiv.trans_apply]
    exact he c c'

/-- **Rows with equal statistics.** -/
theorem deal_types {P T : Type} [Fintype P] [Fintype T] (τ : P → T) (f : P → ℤ) {a : ℤ} (ha : 0 ≤ a) (hf : ∀ p, |f p| ≤ a) {K : ℕ} (hK : 0 < K) :
    ∃ r : P → Option (Fin K × Bool), (∀ t z, (univ.filter fun p => τ p = t ∧ r p = some z).card = (univ.filter fun p => τ p = t).card / (2*K)) ∧
      (univ.filter fun p => r p = none).card ≤ 2*K*Fintype.card T ∧
      ∀ c c' : Fin K, |∑ p ∈ univ.filter (fun p => ∃ β, r p = some (c, β)), f p - ∑ p ∈ univ.filter (fun p => ∃ β, r p = some (c', β)), f p| ≤ 2*a*Fintype.card T := by
  let Pt : T → Finset P := fun t => univ.filter fun p => τ p = t
  have hex (t : T) := deal_one (Pt t) f ha (fun p _ => hf p) hK
  let r₀ : T → P → Option (Fin K × Bool) := fun t => Classical.choose (hex t)
  have hr₀ (t : T) := Classical.choose_spec (hex t)
  refine ⟨fun p => r₀ (τ p) p, ?_, ?_, ?_⟩
  · intro t z
    have hfilt : (univ.filter fun p => τ p = t ∧ r₀ (τ p) p = some z) =
        (Pt t).filter fun p => r₀ t p = some z := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Pt]
      constructor
      · rintro ⟨ht, hr⟩
        refine ⟨ht, ?_⟩
        rwa [ht] at hr
      · rintro ⟨ht, hr⟩
        refine ⟨ht, ?_⟩
        rwa [ht]
    rw [hfilt]
    exact (hr₀ t).1 z
  · have hfib : (univ.filter fun p => r₀ (τ p) p = none).card =
        ∑ t : T, ((univ.filter fun p => r₀ (τ p) p = none).filter fun p => τ p = t).card :=
      card_eq_sum_card_fiberwise (f := τ) (t := (univ : Finset T)) fun _ _ => mem_univ _
    have hfiber_eq (t : T) :
        ((univ.filter fun p => r₀ (τ p) p = none).filter fun p => τ p = t) =
          (Pt t).filter fun p => r₀ t p = none := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Pt]
      constructor
      · rintro ⟨hr, ht⟩
        refine ⟨ht, ?_⟩
        rwa [ht] at hr
      · rintro ⟨ht, hr⟩
        refine ⟨?_, ht⟩
        rwa [ht]
    calc (univ.filter fun p => r₀ (τ p) p = none).card
        = ∑ t : T, ((univ.filter fun p => r₀ (τ p) p = none).filter fun p => τ p = t).card := hfib
      _ = ∑ t : T, ((Pt t).filter fun p => r₀ t p = none).card :=
          sum_congr rfl fun t _ => congrArg card (hfiber_eq t)
      _ ≤ ∑ _t : T, 2 * K := sum_le_sum fun t _ => (hr₀ t).2.1
      _ = 2 * K * Fintype.card T := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  · have hrow_fib (u : Fin K) :
        ∑ p ∈ univ.filter (fun p => ∃ β, r₀ (τ p) p = some (u, β)), f p =
          ∑ t : T, ∑ p ∈ (Pt t).filter (fun p => ∃ β, r₀ t p = some (u, β)), f p := by
      rw [← sum_fiberwise (univ.filter fun p => ∃ β, r₀ (τ p) p = some (u, β)) τ f]
      refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_univ, true_and, Pt]
      constructor
      · rintro ⟨⟨β, hr⟩, ht⟩
        refine ⟨ht, β, ?_⟩
        rwa [ht] at hr
      · rintro ⟨ht, β, hr⟩
        refine ⟨⟨β, ?_⟩, ht⟩
        rwa [ht]
    intro c c'
    rw [hrow_fib c, hrow_fib c', ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun t _ => (hr₀ t).2.2 c c').trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (mul_comm _ _)

end LargeTrees.LongChains

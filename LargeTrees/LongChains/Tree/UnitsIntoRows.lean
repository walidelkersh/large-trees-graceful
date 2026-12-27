import LargeTrees.LongChains.Tree.DealTypes

/-!
# Classes 3/4: units dealt into rows

**`deal_rows`**: pieces of at most `M` units outside a cut set `X₀` are dealt into `K` rows with two halves, so that every statistic `f j` has the same total in all half rows; only boundedly many units per row are left over.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem deal_rows {ι Q : Type} [Fintype ι] [Fintype Q] (pc : ι → Q) (X : Finset ι) {M a q : ℕ} (hM : ∀ p, (univ.filter fun i => i ∉ X ∧ pc i = p).card ≤ M) (f : Fin q → ι → ℕ) (hf : ∀ j i, f j i ≤ a) {K : ℕ} (hK : 0 < K) :
    ∃ (base : ι → Option (Fin K)) (hf : ι → Bool) (V : Fin q → ℕ), (∀ i ∈ X, base i = none) ∧ (∀ i ∉ X, ∀ j ∉ X, pc i = pc j → base i = base j ∧ hf i = hf j) ∧
      (∀ j c β, ∑ i ∈ univ.filter (fun i => base i = some c ∧ hf i = β), f j i = V j) ∧
      ∀ j, ∑ i ∈ univ.filter (fun i => i ∉ X), f j i ≤ 2*K*(V j + M*a*(M*a+1)^q) ∧ ∑ i ∈ univ.filter (fun i => i ∉ X ∧ base i = none), f j i ≤ 2*K*(M*a*(M*a+1)^q) := by
  obtain ⟨S, hS⟩ : ∃ S : Fin q → Q → ℕ, S = fun j p => ∑ i ∈ univ.filter (fun i => i ∉ X ∧ pc i = p), f j i := ⟨_, rfl⟩
  have S1 : ∀ j p, S j p < M*a+1 := fun j p => by
    rw [hS]
    exact Nat.lt_succ_of_le ((sum_le_card_nsmul _ _ a fun i _ => hf j i).trans (Nat.mul_le_mul_right a (hM p)))
  let τ : Q → (Fin q → Fin (M*a+1)) := fun p j => ⟨S j p, S1 j p⟩
  obtain ⟨r, r1, r2, -⟩ := deal_types τ (fun _ => 0) (a := 0) le_rfl (fun _ => by simp) hK
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at r2
  let base : ι → Option (Fin K) := fun i => if i ∈ X then none else (r (pc i)).map Prod.fst
  let hf' : ι → Bool := fun i => ((r (pc i)).map Prod.snd).getD false
  have b1 : ∀ i c β, (base i = some c ∧ hf' i = β) ↔ i ∉ X ∧ r (pc i) = some (c, β) := fun i c β => by
    by_cases h : i ∈ X
    · simp [base, h]
    · rcases h1 : r (pc i) with _ | ⟨c', β'⟩ <;> simp [base, hf', h, h1]
  have b2 : ∀ i, (i ∉ X ∧ base i = none) ↔ i ∉ X ∧ r (pc i) = none := fun i => and_congr_right fun h => by simp [base, h]
  -- sums over units are sums over pieces
  have fib : ∀ (j : Fin q) (P : Q → Prop), ∑ i ∈ univ.filter (fun i => i ∉ X ∧ P (pc i)), f j i = ∑ p ∈ univ.filter P, S j p := fun j P => by
    rw [hS, ← sum_fiberwise_of_maps_to (s := univ.filter fun i => i ∉ X ∧ P (pc i)) (t := univ.filter P) (g := pc) fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.2⟩]
    refine sum_congr rfl fun p hp => sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hp⟩, h3⟩⟩
  let V : Fin q → ℕ := fun j => ∑ t : Fin q → Fin (M*a+1), (univ.filter fun p => τ p = t).card / (2*K) * (t j).1
  have key : ∀ (j : Fin q) (z : Fin K × Bool), ∑ i ∈ univ.filter (fun i => i ∉ X ∧ r (pc i) = some z), f j i = V j := fun j z => by
    have e1 : ∑ i ∈ univ.filter (fun i => i ∉ X ∧ r (pc i) = some z), f j i = ∑ p ∈ univ.filter (fun p => r p = some z), S j p := by convert fib j fun p => r p = some z
    rw [e1, ← sum_fiberwise (g := τ)]
    refine sum_congr rfl fun t _ => ?_
    have e2 : (univ.filter fun p => τ p = t).card / (2*K) = (univ.filter fun p => r p = some z ∧ τ p = t).card := by
      rw [show (univ.filter fun p => r p = some z ∧ τ p = t) = univ.filter fun p => τ p = t ∧ r p = some z by ext p; simp [and_comm]]
      symm; convert r1 t z
    show _ = (univ.filter fun p => τ p = t).card / (2*K) * (t j).1
    rw [filter_filter, e2, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [one_mul, ← (mem_filter.1 hp).2.2]
  have left : ∀ j, ∑ i ∈ univ.filter (fun i => i ∉ X ∧ r (pc i) = none), f j i ≤ 2*K*(M*a*(M*a+1)^q) := fun j => by
    have e1 : ∑ i ∈ univ.filter (fun i => i ∉ X ∧ r (pc i) = none), f j i = ∑ p ∈ univ.filter (fun p => r p = none), S j p := by convert fib j fun p => r p = none
    rw [e1]
    refine (sum_le_card_nsmul _ _ (M*a) fun p _ => Nat.le_of_lt_succ (S1 j p)).trans ((Nat.mul_le_mul_right _ r2).trans (le_of_eq ?_))
    ring
  refine ⟨base, hf', V, fun i hi => if_pos hi, fun i hi j hj h => ?_, fun j c β => ?_, fun j => ⟨?_, ?_⟩⟩
  · simp only [base, hf', if_neg hi, if_neg hj, h, and_self]
  · rw [← key j (c, β)]; exact sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, b1]) fun _ _ => rfl
  · have e1 : univ.filter (fun i => i ∉ X) = (univ.filter fun i => i ∉ X ∧ r (pc i) = none) ∪ univ.biUnion fun z : Fin K × Bool => univ.filter fun i => i ∉ X ∧ r (pc i) = some z := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
      constructor
      · intro h
        rcases h1 : r (pc i) with _ | z
        exacts [.inl ⟨h, rfl⟩, .inr ⟨z, h, rfl⟩]
      · rintro (h | ⟨z, h, -⟩); exacts [h.1, h]
    rw [e1, sum_union (disjoint_left.2 fun i h h' => by
      obtain ⟨z, -, h'⟩ := mem_biUnion.1 h'
      cases (mem_filter.1 h).2.2.symm.trans (mem_filter.1 h').2.2)]
    rw [sum_biUnion fun z _ z' _ hne => disjoint_left.2 fun i h h' => hne (Option.some.inj ((mem_filter.1 h).2.2.symm.trans (mem_filter.1 h').2.2)), sum_congr rfl fun z _ => key j z, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    have := left j
    calc _ ≤ 2*K*(M*a*(M*a+1)^q) + K*2*V j := Nat.add_le_add_right this _
      _ = _ := by ring
  · refine le_trans (le_of_eq (sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, b2]) fun _ _ => rfl)) (left j)
end LargeTrees.LongChains

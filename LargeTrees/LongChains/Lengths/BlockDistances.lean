import Mathlib

/-!
# Classes 3/4: distances between labels of two blocks

Block `i` is `[ib, (i+1)b)`. The number of pairs of labels of two blocks at distance `d` is a tent centred at `b` times the difference of the
blocks, so a combination of block differences loads the lengths by linear interpolation of its coefficients.
-/

open Finset

namespace LargeTrees.LongChains

/-- Block `i`. -/
def blk (b i : ℕ) : Finset ℕ := Ico (i*b) ((i+1)*b)

theorem card_blk (b i : ℕ) : (blk b i).card = b := by rw [blk, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Pairs of labels of blocks `i`, `j` at distance `d`. -/
def bpairs (b i j d : ℕ) : Finset (ℕ × ℕ) := (blk b i ×ˢ blk b j).filter fun p => Nat.dist p.1 p.2 = d

/-- The tent of a block difference `D`. -/
def tent (b D d : ℕ) : ℕ := b - Nat.dist (D*b) d

theorem bpairs_comm (b i j d : ℕ) : (bpairs b j i d).card = (bpairs b i j d).card := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl <;>
  · intro p hp
    simp only [bpairs, mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, (Nat.dist_comm _ _).trans hp.2⟩

/-- Different blocks. -/
theorem card_bpairs (b i d : ℕ) {D : ℕ} (hD : 1 ≤ D) : (bpairs b i (i+D) d).card = tent b D d := by
  obtain ⟨u, hu⟩ : ∃ u, u = i*b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = D*b := ⟨_, rfl⟩
  have hb : b ≤ v := hv ▸ Nat.le_mul_of_pos_left b hD
  have e : bpairs b i (i+D) d = (Ico (max u (u+v-d)) (min (u+b) (u+v+b-d))).image fun x => (x, x+d) := by
    ext ⟨x, y⟩
    simp only [bpairs, blk, add_mul, one_mul, ← hu, ← hv, mem_filter, mem_product, mem_Ico, mem_image, Prod.mk.injEq, Nat.dist]
    constructor
    · intro h; exact ⟨x, by omega, rfl, by omega⟩
    · rintro ⟨z, h, rfl, rfl⟩; omega
  rw [e, card_image_of_injective _ fun x y h => (Prod.mk.inj h).1, Nat.card_Ico, tent, ← hv, Nat.dist]; omega

/-- One block. -/
theorem card_bpairs_self (b i : ℕ) {d : ℕ} (hd : 1 ≤ d) : (bpairs b i i d).card = 2 * tent b 0 d := by
  obtain ⟨u, hu⟩ : ∃ u, u = i*b := ⟨_, rfl⟩
  have e : bpairs b i i d = ((Ico u (u+b-d)).image fun x => (x, x+d)) ∪ (Ico u (u+b-d)).image fun x => (x+d, x) := by
    ext ⟨x, y⟩
    simp only [bpairs, blk, add_mul, one_mul, ← hu, mem_filter, mem_product, mem_Ico, mem_union, mem_image, Prod.mk.injEq, Nat.dist]
    constructor
    · intro h
      rcases le_total x y with hxy | hxy
      · exact .inl ⟨x, by omega, rfl, by omega⟩
      · exact .inr ⟨y, by omega, by omega, rfl⟩
    · rintro (⟨z, h, rfl, rfl⟩ | ⟨z, h, rfl, rfl⟩) <;> omega
  rw [e, card_union_of_disjoint, card_image_of_injective _ fun x y h => (Prod.mk.inj h).1, card_image_of_injective _ fun x y h => (Prod.mk.inj h).2, Nat.card_Ico, tent, zero_mul, Nat.dist]
  · omega
  · refine disjoint_left.2 fun p hp hq => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    obtain ⟨y, -, h⟩ := mem_image.1 hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; omega

theorem tent_at {b q s : ℕ} (hs : s < b) (D : ℕ) : tent b D (q*b+s) = if D = q then b - s else if D = q+1 then s else 0 := by
  unfold tent Nat.dist
  split_ifs with h1 h2
  · subst h1; omega
  · subst h2; rw [add_mul, one_mul]; omega
  · rcases Nat.lt_or_gt_of_ne h1 with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have : (D+k+1)*b = D*b + k*b + b := by ring
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, D = q+2+k := ⟨D-q-2, by omega⟩
      have : (q+2+k)*b = q*b + 2*b + k*b := by ring
      omega

/-- **Interpolation.** -/
theorem sum_tent {b q s : ℕ} (hs : s < b) (N : ℕ) (c : ℕ → ℝ) :
    ∑ D ∈ range N, c D * tent b D (q*b+s) = (if q < N then c q * (b - s) else 0) + if q + 1 < N then c (q+1) * s else 0 := by
  have h : ∀ D ∈ range N, c D * (tent b D (q*b+s) : ℝ) = (if D = q then c q * (b - s) else 0) + if D = q+1 then c (q+1) * s else 0 := by
    intro D _
    rw [tent_at hs]
    split_ifs with h1 h2 h2
    · omega
    · subst h1; rw [Nat.cast_sub hs.le, add_zero]
    · subst h2; rw [zero_add]
    · simp
  rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp only [mem_range]

end LargeTrees.LongChains

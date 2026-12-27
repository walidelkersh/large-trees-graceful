import LargeTrees.LongChains.Deficits.ZigzagFillers
import LargeTrees.LongChains.Placement.NearlyAllRows

/-!
# Classes 3/4: loads of mixtures of block products

`H = N b + 2 T` labels, the blocks `T + [j b, (j+1) b)`. `ublk j`: uniform label of block `j`; `bmix π β`: draw a pattern `a` with law `π`, then independent labels, variable `i` in block `β a i`.
Loads of labels and lengths are read off the block counts; an end that is a mirror image `H-1-x`, `H-x` counts for the mirrored block, up to `2/b²`.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {H N b T : ℕ}

theorem ublk_total (hN : 0 < N) (hH : N*b + 2*T = H) (j : ℕ) (F : ℕ → ℝ) :
    ∑ x : Fin H, (if T + min j (N-1) * b ≤ x.1 ∧ x.1 < T + min j (N-1) * b + b then 1/(b:ℝ) else 0) * F x.1 = (∑ x ∈ blk b (min j (N-1)), F (T + x)) / b := by
  have h1 : (min j (N-1) + 1) * b ≤ N*b := Nat.mul_le_mul_right b (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun x => (if T + min j (N-1) * b ≤ x ∧ x < T + min j (N-1) * b + b then 1/(b:ℝ) else 0) * F x) H]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, show (range H).filter (fun x => T + min j (N-1) * b ≤ x ∧ x < T + min j (N-1) * b + b) = (blk b (min j (N-1))).image (T + ·) from ?_, sum_image fun a _ a' _ h => Nat.add_left_cancel h, sum_div]
  · exact sum_congr rfl fun x _ => by ring
  · ext x; simp only [mem_filter, mem_range, mem_image, blk, mem_Ico]
    rw [add_mul, one_mul] at h1 ⊢
    constructor
    · intro h; exact ⟨x - T, by omega, by omega⟩
    · rintro ⟨y, h2, rfl⟩; omega

/-- Uniform label of block `j`. -/
noncomputable def ublk (hb : 0 < b) (hN : 0 < N) (hH : N*b + 2*T = H) (j : ℕ) : Law (Fin H) where
  mass x := if T + min j (N-1) * b ≤ x.1 ∧ x.1 < T + min j (N-1) * b + b then 1/(b:ℝ) else 0
  pos x := by split_ifs <;> positivity
  total := by
    have h := ublk_total hN hH j fun _ => 1
    simp only [mul_one, sum_const, card_blk, nsmul_eq_mul] at h
    rw [h, div_self (by positivity)]

variable (hb : 0 < b) (hN : 0 < N) (hH : N*b + 2*T = H)

theorem mean_ublk {j : ℕ} (hj : j < N) (F : ℕ → ℝ) : mean (ublk hb hN hH j) (fun x => F x) = (∑ x ∈ blk b j, F (T + x)) / b := by
  refine (ublk_total hN hH j F).trans ?_
  rw [show min j (N-1) = j by omega]

theorem ublk_atom (j : ℕ) (x : Fin H) : (ublk hb hN hH j).mass x ≤ 1/b := by
  show (if _ then _ else _) ≤ _
  split_ifs
  · exact le_rfl
  · positivity

/-- Reflection. -/
theorem mean_refl {j : ℕ} (hj : j < N) (F : ℕ → ℝ) : mean (ublk hb hN hH j) (fun x => F (H-1-x)) = mean (ublk hb hN hH (N-1-j)) (fun x => F x) := by
  rw [mean_ublk hb hN hH hj fun x => F (H-1-x), mean_ublk hb hN hH (by omega) F]
  congr 1
  have h1 : (j+1)*b + (N-1-j)*b = N*b := by rw [← add_mul]; congr 1; omega
  have h2 : (N-1-j+1)*b + j*b = N*b := by rw [← add_mul]; congr 1; omega
  have h3 : j*b + b = (j+1)*b := by ring
  have h4 : (N-1-j)*b + b = (N-1-j+1)*b := by ring
  refine sum_nbij' (fun x => N*b-1-x) (fun x => N*b-1-x) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  all_goals rw [blk, mem_Ico] at hx
  · show N*b-1-x ∈ blk b (N-1-j); rw [blk, mem_Ico]; omega
  · show N*b-1-x ∈ blk b j; rw [blk, mem_Ico]; omega
  · show N*b-1-(N*b-1-x) = x; omega
  · show N*b-1-(N*b-1-x) = x; omega
  · show F (H-1-(T+x)) = F (T+(N*b-1-x)); congr 1; omega

/-- Block of an end. -/
def rb (N : ℕ) (σ : Option Bool) (j : ℕ) : ℕ := if σ = none then j else N-1-j
/-- Shift of an end. -/
def sf (σ : Option Bool) : ℕ := if σ = some true then 1 else 0

/-- Pairs of labels, one of them shifted by one. -/
theorem card_shift (b i j d : ℕ) : ((blk b i ×ˢ blk b j).filter fun p => Nat.dist (p.1+1) p.2 = d).card ≤ (bpairs b i j d).card + 2 := by
  have h1 : ((blk b i ×ˢ blk b j).filter fun p => Nat.dist (p.1+1) p.2 = d).card ≤ (bpairs b i j d ∪ {((i+1)*b, (i+1)*b+d), ((i+1)*b, (i+1)*b-d)}).card := by
    refine card_le_card_of_injOn (fun p => (p.1+1, p.2)) (fun p hp => ?_) fun p _ p' _ h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      rw [blk, mem_Ico] at h3
      by_cases h5 : p.1 + 1 < (i+1)*b
      · exact mem_coe.2 (mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨by show p.1+1 ∈ blk b i; rw [blk, mem_Ico]; omega, h4⟩, h2⟩))
      · refine mem_coe.2 (mem_union_right _ ?_)
        have h6 : p.1 + 1 = (i+1)*b := by omega
        unfold Nat.dist at h2
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        omega
    · simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
  exact h1.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_le_two) _))

/-- Pairs of labels whose shifted values are at distance `d`. -/
theorem card_ends (b i j : ℕ) (s t : ℕ) (hs : s ≤ 1) (ht : t ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (((blk b i ×ˢ blk b j).filter fun p => Nat.dist (p.1+s) (p.2+t) = d).card : ℝ) ≤ dbl (Nat.dist i j) * tent b (Nat.dist i j) d + 2 := by
  rw [← card_bpairs_all b i j hd]
  have h : ((blk b i ×ˢ blk b j).filter fun p => Nat.dist (p.1+s) (p.2+t) = d).card ≤ (bpairs b i j d).card + 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
    · exact (Nat.le_add_right _ 2)
    · rw [← bpairs_comm]
      refine le_trans (le_of_eq ?_) (card_shift b j i d)
      refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl) fun _ _ => rfl
      all_goals
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp); obtain ⟨h3, h4⟩ := mem_product.1 h1
        exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, by rw [Nat.dist_comm]; exact h2⟩)
    · exact card_shift b i j d
    · refine le_trans (card_le_card fun p hp => ?_) (Nat.le_add_right _ 2)
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨h1, by rwa [Nat.dist_add_add_right] at h2⟩
  exact_mod_cast h

/-! ### Mixtures -/

/-- Label of an end as an integer (`vl` of `LongChains/Rows/LabelVectors.lean`). -/
def ev (H : ℕ) (σ : Option Bool) (x : ℕ) : ℤ := match σ with
  | none => x
  | some false => H - 1 - x
  | some true => H - x

theorem mean_end {j : ℕ} (hj : j < N) (σ : Option Bool) (F : ℤ → ℝ) :
    mean (ublk hb hN hH j) (fun x => F (ev H σ x)) = mean (ublk hb hN hH (rb N σ j)) (fun x => F ((x.1 + sf σ : ℕ) : ℤ)) := by
  rcases σ with - | - | -
  · exact congrArg _ (funext fun x => by unfold ev sf; simp)
  · rw [show rb N (some false) j = N-1-j from rfl, ← mean_refl hb hN hH hj fun x => F ((x + sf (some false) : ℕ) : ℤ)]
    exact congrArg _ (funext fun x => by have := x.2; congr 1; simp only [ev, sf]; simp; omega)
  · rw [show rb N (some true) j = N-1-j from rfl, ← mean_refl hb hN hH hj fun x => F ((x + sf (some true) : ℕ) : ℤ)]
    exact congrArg _ (funext fun x => by have := x.2; congr 1; simp only [ev, sf]; simp; omega)

/-- **Length between two blocks.** -/
theorem len_blocks {i j : ℕ} (hi : i < N) (hj : j < N) (σ τ : Option Bool) {d : ℕ} (hd : 1 ≤ d) :
    mean (ublk hb hN hH i) (fun x => mean (ublk hb hN hH j) fun y => ch ((ev H σ x - ev H τ y).natAbs = d)) ≤
      (dbl (Nat.dist (rb N σ i) (rb N τ j)) * tent b (Nat.dist (rb N σ i) (rb N τ j)) d + 2) / b^2 := by
  have hi' : rb N σ i < N := by unfold rb; split_ifs <;> omega
  have hj' : rb N τ j < N := by unfold rb; split_ifs <;> omega
  have h1 : mean (ublk hb hN hH i) (fun x => mean (ublk hb hN hH j) fun y => ch ((ev H σ x - ev H τ y).natAbs = d)) =
      mean (ublk hb hN hH (rb N σ i)) (fun x => mean (ublk hb hN hH (rb N τ j)) fun y => ch (Nat.dist (x.1 + sf σ) (y.1 + sf τ) = d)) := by
    rw [mean_end hb hN hH hi σ fun z => mean (ublk hb hN hH j) fun y => ch ((z - ev H τ y).natAbs = d)]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_end hb hN hH hj τ fun z => ch ((((x.1 + sf σ : ℕ) : ℤ) - z).natAbs = d)]
    refine congrArg _ (funext fun y => congrArg ch (propext ?_))
    unfold Nat.dist; omega
  rw [h1, mean_ublk hb hN hH hi' fun x => mean (ublk hb hN hH (rb N τ j)) fun y => ch (Nat.dist (x + sf σ) (y.1 + sf τ) = d)]
  rw [sum_congr rfl fun x _ => mean_ublk hb hN hH hj' fun y => ch (Nat.dist (T + x + sf σ) (y + sf τ) = d)]
  rw [← sum_div, div_div, ← pow_two]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (card_ends b (rb N σ i) (rb N τ j) (sf σ) (sf τ) (by unfold sf; split_ifs <;> omega) (by unfold sf; split_ifs <;> omega) hd)
  rw [card_filter, Nat.cast_sum, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show T + x + sf σ = T + (x + sf σ) by ring, show T + y + sf τ = T + (y + sf τ) by ring, Nat.dist_add_add_left]
  unfold ch; push_cast; split_ifs <;> rfl

variable {A : Type} [Fintype A] {J : Type} [Fintype J] [DecidableEq J]

/-- Mixture of products. -/
noncomputable def mixP (π : Law A) (P : A → J → Law (Fin H)) : Law (J → Fin H) where
  mass ω := mean π fun a => (product (P a)).mass ω
  pos ω := by
    have := mono π (f := fun _ => 0) (g := fun a => (product (P a)).mass ω) fun a => (product (P a)).pos ω
    rwa [constant] at this
  total := by
    rw [← mean_sum]
    exact (congrArg (mean π) (funext fun a => (product (P a)).total)).trans (constant _ _)

theorem mean_mixP (π : Law A) (P : A → J → Law (Fin H)) (F : (J → Fin H) → ℝ) : mean (mixP π P) F = mean π fun a => mean (product (P a)) F := by
  show ∑ ω, (mean π fun a => (product (P a)).mass ω) * F ω = ∑ a, π.mass a * ∑ ω, (product (P a)).mass ω * F ω
  simp only [mean, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun ω _ => by ring

/-- Draw a pattern, then independent uniform labels in the blocks. -/
noncomputable def bmix (π : Law A) (β : A → J → ℕ) : Law (J → Fin H) := mixP π fun a i => ublk hb hN hH (β a i)

/-- **Load of a label.** -/
theorem bmix_lab (π : Law A) (β : A → J → ℕ) (hβ : ∀ a i, β a i < N) (i : J) (x : Fin H) :
    pr (bmix hb hN hH π β) (fun ω => ω i = x) = if T ≤ x.1 ∧ x.1 < T + N*b then pr π (fun a => β a i = (x.1 - T)/b) / b else 0 := by
  unfold pr bmix
  rw [mean_mixP]
  have h1 (a : A) : mean (product fun i => ublk hb hN hH (β a i)) (fun ω => ch (ω i = x)) = if T ≤ x.1 ∧ x.1 < T + N*b then ch (β a i = (x.1 - T)/b) * (1/b) else 0 := by
    rw [mean_coord _ i fun y => ch (y = x)]
    have h2 : mean (ublk hb hN hH (β a i)) (fun y => ch (y = x)) = (ublk hb hN hH (β a i)).mass x := by
      unfold mean
      refine (sum_eq_single x (fun y _ hy => ?_) fun h => absurd (mem_univ _) h).trans ?_
      · show _ * ch (y = x) = 0; rw [ch_not hy, mul_zero]
      · show _ * ch (x = x) = _; rw [ch_of rfl, mul_one]
    rw [h2]
    show (if _ then _ else _) = _
    have h3 := hβ a i
    rw [show min (β a i) (N-1) = β a i by omega]
    have h4 : (β a i + 1)*b ≤ N*b := Nat.mul_le_mul_right b h3
    have h5 : (β a i + 1)*b = β a i * b + b := by ring
    by_cases h6 : T ≤ x.1 ∧ x.1 < T + N*b
    · rw [if_pos h6]
      by_cases h7 : β a i = (x.1 - T)/b
      · rw [ch_of h7, one_mul, if_pos]
        have h8 := Nat.div_add_mod (x.1-T) b; have h9 := Nat.mod_lt (x.1-T) hb
        rw [← h7, mul_comm] at h8; omega
      · rw [ch_not h7, zero_mul, if_neg]
        rintro ⟨h8, h9⟩
        exact h7 (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · rw [if_neg h6, if_neg]; omega
  simp only [h1]
  by_cases h6 : T ≤ x.1 ∧ x.1 < T + N*b
  · simp only [if_pos h6]
    have h7 : (fun a => ch (β a i = (x.1 - T)/b) * (1/(b:ℝ))) = fun a => (1/(b:ℝ)) * ch (β a i = (x.1 - T)/b) := funext fun a => mul_comm _ _
    rw [h7, mul]; ring
  · simp only [if_neg h6]; exact constant _ _

/-- **Load of a length.** -/
theorem bmix_len (π : Law A) (β : A → J → ℕ) (hβ : ∀ a i, β a i < N) {i j : J} (hij : i ≠ j) (σ τ : Option Bool) {d : ℕ} (hd : 1 ≤ d) :
    pr (bmix hb hN hH π β) (fun ω => (ev H σ (ω i) - ev H τ (ω j)).natAbs = d) ≤
      mean π (fun a => dbl (Nat.dist (rb N σ (β a i)) (rb N τ (β a j))) * tent b (Nat.dist (rb N σ (β a i)) (rb N τ (β a j))) d) / b^2 + 2/b^2 := by
  unfold pr bmix
  rw [mean_mixP]
  have h1 (a : A) : mean (product fun i => ublk hb hN hH (β a i)) (fun ω => ch ((ev H σ (ω i) - ev H τ (ω j)).natAbs = d)) ≤
      (1/(b:ℝ)^2) * (dbl (Nat.dist (rb N σ (β a i)) (rb N τ (β a j))) * tent b (Nat.dist (rb N σ (β a i)) (rb N τ (β a j))) d) + 2/b^2 := by
    rw [mean_edge _ hij fun x y : Fin H => ch ((ev H σ x - ev H τ y).natAbs = d)]
    exact (len_blocks hb hN hH (hβ a i) (hβ a j) σ τ hd).trans_eq (by ring)
  refine (mono π h1).trans_eq ?_
  rw [add, constant, mul]; ring

end LargeTrees.LongChains

import LargeTrees.Place.CoreTests
import LargeTrees.Place.RepairLengths

/-!
# Repairs on a placed core

`med_repair`: every long length left over gets its own reserve leaf and a drawn label, and no test meets many of these labels.
-/

noncomputable section

namespace LargeTrees.Place
open Finset Function Real LargeTrees.Rows LargeTrees.Place.Med RandomTree.Colour
open scoped Classical

variable {m T J J₀ J₁ : ℕ} {P : Fin T → Fin (m+1)} {w wc wr : Fin T → ℝ}

theorem cnt_sites {C : Type} [Fintype C] {σ : C → Fin T} (hw : ∀ j, w j = ((univ.filter fun c => σ c = j).card : ℝ)) (F : Fin T → Prop) [DecidablePred fun c => F (σ c)] :
    ((univ.filter fun c => F (σ c)).card : ℝ) = ∑ j, w j * ind (F j) := by
  have h1 (j : Fin T) : w j * ind (F j) = ∑ c : C, if σ c = j then ind (F (σ c)) else 0 := by
    rw [hw, ← sum_filter, sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun j _ => h1 j, sum_comm, card_filter]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _), ind_eq]

theorem med_repair {Rv : Type} [Fintype Rv] [Nonempty Rv] {sr : Rv → Fin T} {Us G₀ : Finset (Nm m)} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)} {a b Rl M a' b' Rl' M' B q b₁ Θ c : ℝ}
    (hwr : ∀ j, wr j = ((univ.filter fun l => sr l = j).card : ℝ)) (s1 : Spr P wc Us cn a b Rl M) (s2 : Spr P wr Us cn a' b' Rl' M')
    (own : ∀ j, ∀ n ∈ cn j, n.1 = 0 → n.2.2 = 0) (hres : ∀ l, 4 * (P (sr l)).val ≤ J₀) {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d ∧ m < d + J ∧ d + J₀ ≤ m) (hJ : J + J₀ ≤ m) (hJ1 : 4 * J₁ ≤ 3 * J₀)
    (dr : ∀ d, 1 ≤ d → d ≤ m → q * ∑ j, wr j * ind ((P j).val + d ≤ m) - b₁ ≤ ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ G₀))
    (hT : ∀ y : Fin (m+1), ((1 : Fin 3), y) ∉ Us → ∑ v, tw P wr (0, y) v * ind (v ∈ D.image fun d => (ob 2 d : Nm m)) ≤ Θ)
    (hc : 0 < c) (hΘ : 0 ≤ Θ) (n1 : 3 * c ≤ q * Fintype.card Rv - b₁ - Rl') (n2 : (D.card : ℝ) ≤ c) (B1 : 2*(a+b) ≤ B) (B2 : 2*(a'+b') ≤ B) (B0 : 0 < B)
    (hsm : B * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * (M' * Θ / c) ≤ c) :
    ∃ φ : ℕ → Rv, Set.InjOn φ ↑D ∧ (∀ d ∈ D, (P (sr (φ d))).val + d ≤ m ∧ (ob 1 ((P (sr (φ d))).val + d) : Nm m) ∈ G₀ ∧ (ob 1 ((P (sr (φ d))).val + d) : Nm m) ∉ Us ∪ Zo m J₀ J₁) ∧
      Set.InjOn (fun d => (P (sr (φ d))).val + d) ↑D ∧ ∀ x, ∑ d ∈ D, tw P wc x (ob 1 ((P (sr (φ d))).val + d)) ≤ B * log (2 * ((5*(m+1) : ℕ) : ℝ)) + 2 * (M * Θ / c) := by
  obtain ⟨Pd, hPd⟩ : ∃ Pd : ℕ → Prop, ∀ y, Pd y ↔ y ≤ m ∧ (ob 1 y : Nm m) ∈ G₀ ∧ (ob 1 y : Nm m) ∉ Us ∪ Zo m J₀ J₁ := ⟨_, fun _ => Iff.rfl⟩
  let ω : (Fin 4 × Fin (m+1)) ⊕ Fin (m+1) → ℕ → ℝ := Sum.elim (fun x y => if y ≤ m then tw P wc x (ob 1 y) else 0) fun d y => ((univ.filter fun l => (P (sr l)).val + d.val = y).card : ℝ)
  let Mt : (Fin 4 × Fin (m+1)) ⊕ Fin (m+1) → ℝ := Sum.elim (fun _ => M) fun _ => M'
  have hcard : (Fintype.card ((Fin 4 × Fin (m+1)) ⊕ Fin (m+1)) : ℝ) = ((5*(m+1) : ℕ) : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; congr 1; ring
  have cs (F : Fin T → Prop) [DecidablePred fun l => F (sr l)] := cnt_sites (σ:=sr) hwr F
  have hRv : (Fintype.card Rv : ℝ) = ∑ j, wr j := by
    have h1 := cs fun _ => True
    simp only [ind_pos trivial, mul_one, filter_True] at h1
    rw [← card_univ]; exact h1
  have wr0 {j} (h : ∀ l, sr l ≠ j) : wr j = 0 := by rw [hwr, filter_false_of_mem fun l _ => h l, card_empty, Nat.cast_zero]
  -- weights of single labels
  have p1 (d y : ℕ) : ((univ.filter fun l => (P (sr l)).val + d = y).card : ℝ) ≤ B := by
    rw [cs fun j => (P j).val + d = y]
    refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (s2.w0 j)) ((s2.win ((y : ℤ) - d) 1).trans ?_)
    · constructor <;> push_cast <;> omega
    · have := add_nonneg s2.a0 s2.b0
      push_cast; linarith only [B2, this]
  have h0 (x y) : 0 ≤ ω x y := by
    rcases x with x | d
    · show 0 ≤ if y ≤ m then _ else _
      split
      · exact tw_nonneg s1.w0 _
      · exact le_rfl
    · exact Nat.cast_nonneg _
  have hB (x y) : ω x y ≤ B := by
    rcases x with x | d
    · show (if y ≤ m then _ else _) ≤ B
      split
      · exact (s1.point _).trans B1
      · exact B0.le
    · exact p1 d.val y
  have hM (x) (S : Finset ℕ) : ∑ y ∈ S, ω x y ≤ Mt x := by
    rcases x with x | d
    · show ∑ y ∈ S, (if y ≤ m then tw P wc x (ob 1 y) else 0) ≤ M
      rw [← sum_filter, ← sum_image (f:=fun v => tw P wc x v) (g:=fun y => (ob 1 y : Nm m)) fun y hy z hz h => ((ob_eq (mem_filter.1 hy).2 (mem_filter.1 hz).2).1 h).2]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => tw_nonneg s1.w0 v).trans s1.total
    · show ∑ y ∈ S, ((univ.filter fun l => (P (sr l)).val + d.val = y).card : ℝ) ≤ M'
      have h1 : ∑ y ∈ S, (univ.filter fun l => (P (sr l)).val + d.val = y).card ≤ Fintype.card Rv := by
        rw [← card_biUnion fun y _ z _ hyz => disjoint_left.2 fun l h1 h2 => hyz ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)]
        exact card_le_univ _
      have h2 : ∑ y ∈ S, ((univ.filter fun l => (P (sr l)).val + d.val = y).card : ℝ) ≤ Fintype.card Rv := by exact_mod_cast h1
      refine h2.trans ?_
      rw [hRv]; exact s2.tot
  -- few reserve leaves see a given label
  have hT' (y) (hy' : Pd y) : ((univ.filter fun l => ∃ d ∈ D, (P (sr l)).val + d = y).card : ℝ) ≤ Θ := by
    have hy := (hPd y).1 hy'
    rw [cs fun j => ∃ d ∈ D, (P j).val + d = y]
    have h1 : ((1 : Fin 3), (⟨y, Nat.lt_succ_of_le hy.1⟩ : Fin (m+1))) = (ob 1 y : Nm m) := Prod.ext rfl (Fin.ext (ob_val hy.1).symm)
    refine le_trans ?_ (hT ⟨y, Nat.lt_succ_of_le hy.1⟩ (by rw [h1]; exact fun h => hy.2.2 (mem_union_left _ h)))
    rw [tw_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono fun ⟨d, hd, h2⟩ => ⟨_, fnd0, mem_image.2 ⟨d, hd, ?_⟩⟩) (s2.w0 j)
    refine Prod.ext rfl (Fin.ext ?_)
    rw [ob_val (by omega)]
    show d = (((P j).val : ℤ) - (y : ℤ)).natAbs
    omega
  -- supply
  have hav (d) (hd : d ∈ D) : 3*c ≤ ((univ.filter fun l => Pd ((P (sr l)).val + d)).card : ℝ) := by
    obtain ⟨d1, d2, d3⟩ := hD d hd
    rw [cs fun j => Pd ((P j).val + d)]
    have h1 := dr d d1 (by omega)
    have h2 : ∑ j, wr j * ind ((P j).val + d ≤ m) = Fintype.card Rv := by
      rw [hRv]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : ∃ l, sr l = j
      · obtain ⟨l, rfl⟩ := hj
        rw [ind_pos (by have := hres l; omega), mul_one]
      · push_neg at hj
        rw [wr0 hj, zero_mul]
    have h3 := s2.rel 1 1 (-1) d (.inl rfl) (by decide)
    have h4 : ∑ j, wr j * ind (∃ n ∈ cn j, n.1 = tg 1 1 ∧ n.2.1 = -(-1) ∧ n.2.2 = (d:ℤ)) = 0 := sum_eq_zero fun j _ => by
      rw [ind_neg, mul_zero]
      rintro ⟨n, hn, h5, _, h6⟩
      have h7 := own j n hn h5
      omega
    rw [h4, add_zero] at h3
    have h5 : ∑ j, wr j * ind ((P j).val + d ≤ m ∧ (ob 1 ((P j).val + d) : Nm m) ∈ G₀) ≤ ∑ j, wr j * ind (Pd ((P j).val + d)) +
        ∑ j, wr j * ind (∃ o ∈ Us, o.1 = 1 ∧ 1 * (o.2.val : ℤ) + -1 * ((P j).val : ℤ) = d) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : ∃ l, sr l = j
      · obtain ⟨l, rfl⟩ := hj
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((ind_mono fun ⟨h6, h7⟩ => ?_).trans (ind_or _ _)) (s2.w0 _)
        by_cases h8 : (ob 1 ((P (sr l)).val + d) : Nm m) ∈ Us
        · exact .inr ⟨_, h8, rfl, by rw [ob_val h6]; push_cast; ring⟩
        · refine .inl ((hPd _).2 ⟨h6, h7, fun h9 => (mem_union.1 h9).elim h8 fun h9 => ?_⟩)
          have h10 := hres l
          rcases (mem_filter.1 h9).2 with ⟨_, h11⟩ | ⟨h11, _⟩
          · rw [ob_val h6] at h11; omega
          · exact absurd h11 (show ¬ (1 : Fin 3) = 2 by decide)
      · push_neg at hj
        rw [wr0 hj, zero_mul, zero_mul, zero_mul, add_zero]
    rw [h2] at h1
    linarith only [h1, h3, h5, n1]
  obtain ⟨φ, h1, h2, h3, h4⟩ := mend (X:=(Fin 4 × Fin (m+1)) ⊕ Fin (m+1)) (β:=fun _ => B) (M:=Mt) (p:=fun l => (P (sr l)).val) (Pd:=Pd) (D:=D) hc (fun _ => B0) h0 hB hM hΘ hT' hav n2
    (self:=fun d => .inr (Fin.ofNat' (m+1) d)) (fun d hd y => by
      have h5 : (Fin.ofNat' (m+1) d).val = d := Nat.mod_eq_of_lt (by have := (hD d hd).2.2; omega)
      show _ ≤ ((univ.filter fun l => (P (sr l)).val + (Fin.ofNat' (m+1) d).val = y).card : ℝ)
      rw [h5]) (fun d _ => by rw [hcard]; exact hsm)
  refine ⟨φ, h1, fun d hd => (hPd _).1 (h2 d hd), h3, fun x => ?_⟩
  have h5 := h4 (.inl x)
  rw [hcard] at h5
  refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_)) h5
  exact (if_pos ((hPd _).1 (h2 d hd)).1).symm

end LargeTrees.Place

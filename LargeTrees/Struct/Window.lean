import LargeTrees.Struct.Forest

/-!
# A path whose first half has many branch vertices

`window`: a set of at least `16 C + 8 N₀` positions on a path contains `C` positions of one parity in the first half of a
subpath with `2N` vertices, `N₀ ∣ N`. `exists_rail`: such a path with leaves above a vertex of high level.
-/

noncomputable section

namespace LargeTrees.Struct
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

/-- Positions along a path from `s`, upwards or downwards. -/
def pos (dir : Bool) (s i : ℕ) : ℕ := if dir then s + i else s - i

theorem window {n C N₀ : ℕ} {Bs : Finset ℕ} (h0 : 0 < N₀) (hB : ∀ i ∈ Bs, 1 ≤ i ∧ i ≤ n) (hc : 16*C + 8*N₀ ≤ Bs.card) :
    ∃ N s dir, N₀ ∣ N ∧ 0 < N ∧ N ≤ n + N₀ ∧ (∀ i < 2*N, pos dir s i ≤ n ∧ (dir = false → i ≤ s)) ∧
      ∃ B : Finset ℕ, C ≤ B.card ∧ ∀ x ∈ B, 2*x ≤ N ∧ pos dir s (2*x) ∈ Bs := by
  have hn : Bs.card ≤ n := by
    have := card_le_card (show Bs ⊆ Icc 1 n from fun i hi => mem_Icc.2 (hB i hi))
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  obtain ⟨l, hl⟩ : ∃ l, l = n/8 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod n 8
  have hml := Nat.mod_lt n (show 0 < 8 by norm_num)
  -- a short interval with `2C` positions
  obtain ⟨k, _, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s:=Bs) (t:=range 8) (f:=fun i => i/(l+1)) (n:=2*C)
    (fun i hi => mem_range.2 (by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; have := (hB i hi).2; omega)) ⟨0, by simp⟩ (by rw [card_range]; omega)
  let A := Bs.filter fun i => i/(l+1) = k
  obtain ⟨u, hu⟩ : ∃ u, u = k*(l+1) := ⟨_, rfl⟩
  have hA {i} (hi : i ∈ A) : i ∈ Bs ∧ u ≤ i ∧ i ≤ u + l ∧ i ≤ n := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have h3 := Nat.div_add_mod i (l+1)
    have h4 : i % (l+1) < l+1 := Nat.mod_lt i (Nat.succ_pos l)
    have h2 : i/(l+1) = k := h2
    rw [h2, Nat.mul_comm] at h3
    exact ⟨h1, by omega, by omega, (hB i h1).2⟩
  -- one parity
  have par (c : ℕ) : ∃ r < 2, C ≤ (A.filter fun i => (i + c)%2 = r).card := by
    refine Classical.byContradiction fun h => ?_
    have h1 : (A.filter fun i => (i + c)%2 = 0).card < C := not_le.1 fun h1 => h ⟨0, by norm_num, h1⟩
    have h2 : (A.filter fun i => (i + c)%2 = 1).card < C := not_le.1 fun h1 => h ⟨1, by norm_num, h1⟩
    have h3 := filter_card_add_filter_neg_card_eq_card (s:=A) fun i => (i + c)%2 = 0
    have h4 : A.filter (fun i => ¬ (i + c)%2 = 0) = A.filter fun i => (i + c)%2 = 1 := filter_congr fun i _ => by omega
    rw [h4] at h3
    have hk : 2*C ≤ A.card := hk
    omega
  obtain ⟨N, hN⟩ : ∃ N, N = N₀*(l/N₀+1) := ⟨_, rfl⟩
  have hN1 : l < N ∧ N ≤ l + N₀ := by
    have h1 := Nat.div_add_mod l N₀
    have h2 := Nat.mod_lt l h0
    rw [Nat.mul_add, Nat.mul_one] at hN
    omega
  rcases A.eq_empty_or_nonempty with hAe | ⟨i₀, hi₀⟩
  · -- `C = 0`
    refine ⟨N₀, 0, true, dvd_rfl, h0, by omega, fun i hi => ⟨by unfold pos; simp only [if_true]; omega, fun h => by cases h⟩, ∅, ?_, by simp⟩
    have hk : 2*C ≤ A.card := hk
    rw [hAe, card_empty] at hk; simp; omega
  have g0 := hA hi₀
  by_cases hf : u + 2*l + 2*N₀ ≤ n
  · obtain ⟨r, hr, hCr⟩ := par u
    refine ⟨N, u + r, true, ⟨_, hN⟩, by omega, by omega, fun i hi => ⟨by unfold pos; simp only [if_true]; omega, fun h => by cases h⟩,
      (A.filter fun i => (i + u)%2 = r).image fun i => (i - (u + r))/2, ?_, fun x hx => ?_⟩
    · rw [card_image_of_injOn fun i hi j hj he => ?_]
      · exact hCr
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
        obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 hj)
        have := hA h1; have := hA h1'
        have he : (i - (u + r))/2 = (j - (u + r))/2 := he
        omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      have h3 := hA h1
      refine ⟨by omega, ?_⟩
      unfold pos; simp only [if_true]
      rw [show u + r + 2*((i - (u + r))/2) = i by omega]; exact h3.1
  · obtain ⟨w, hw⟩ : ∃ w, w = min (u+l) n := ⟨_, rfl⟩
    have hw1 : w ≤ u + l ∧ w ≤ n ∧ (∀ {i}, i ∈ A → i ≤ w) := by
      refine ⟨by omega, by omega, fun {i} hi => ?_⟩
      have := hA hi; omega
    have hw2 := hw1.2.2 hi₀
    obtain ⟨r, hr, hCr⟩ := par w
    refine ⟨N, w - r, false, ⟨_, hN⟩, by omega, by omega, fun i hi => ⟨by unfold pos; simp only [Bool.false_eq_true, if_false]; omega, fun _ => by omega⟩,
      (A.filter fun i => (i + w)%2 = r).image fun i => (w - r - i)/2, ?_, fun x hx => ?_⟩
    · rw [card_image_of_injOn fun i hi j hj he => ?_]
      · exact hCr
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
        obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 hj)
        have := hw1.2.2 h1; have := hw1.2.2 h1'
        have he : (w - r - i)/2 = (w - r - j)/2 := he
        omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      have h3 := hA h1
      have h4 := hw1.2.2 h1
      refine ⟨by omega, ?_⟩
      unfold pos; simp only [Bool.false_eq_true, if_false]
      rw [show w - r - 2*((w - r - i)/2) = i by omega]; exact h3.1

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {z : Fin (m+1)}

/-- An induced path with leaves at even positions, inside `Q`. -/
structure Rail (G : SimpleGraph (Fin (m+1))) (Q : Finset (Fin (m+1))) (N : ℕ) (B : Finset ℕ) (y l : ℕ → Fin (m+1)) : Prop where
  zQ : ∀ i < 2*N, y i ∈ Q
  lQ : ∀ x ∈ B, l x ∈ Q
  zz : ∀ i < 2*N, ∀ j < 2*N, y i = y j → i = j
  ll : ∀ x ∈ B, ∀ x' ∈ B, l x = l x' → x = x'
  zl : ∀ i < 2*N, ∀ x ∈ B, y i ≠ l x
  zza : ∀ i < 2*N, ∀ j < 2*N, G.Adj (y i) (y j) ↔ j = i + 1 ∨ i = j + 1
  zla : ∀ i < 2*N, ∀ x ∈ B, G.Adj (y i) (l x) ↔ i = 2*x
  lla : ∀ x ∈ B, ∀ x' ∈ B, ¬ G.Adj (l x) (l x')
  half : ∀ x ∈ B, 2*x ≤ N

theorem exists_rail (R : Rooted G z) {F : Finset (Fin (m+1))} (hz : z ∉ F) {β : Fin (m+1) → ℕ} (h : Lev R F β) {v : Fin (m+1)}
    (hv : v ∈ F) {C N₀ : ℕ} (h0 : 0 < N₀) (hC : 16*C + 8*N₀ ≤ β v) :
    ∃ N B y l, N₀ ∣ N ∧ 0 < N ∧ C ≤ B.card ∧ Rail G F N B y l ∧ (∀ i < 2*N, ∃ j, y i = R.p^[j] v ∧ ∀ i ≤ j, R.p^[i] v ∈ F) ∧
      ∀ x ∈ B, 2*x < 2*N ∧ R.p (l x) = y (2*x) := by
  obtain ⟨n, h1, h2, h3⟩ := rail hz h _ v rfl hv
  let Y (i : ℕ) := R.p^[i] v
  have hY (i) : R.p (Y i) = Y (i+1) := (iterate_succ_apply' R.p i v).symm
  have hYF {i} (hi : i ≤ n) : Y i ∈ F := h1 i hi
  have nz {u} (hu : u ∈ F) : u ≠ z := fun h => hz (h ▸ hu)
  have hrk : ∀ i j, i < j → j ≤ n → rank G z (Y j) < rank G z (Y i) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have h4 := R.decrease (Y j) (nz (hYF (by omega)))
      rw [hY] at h4
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h5 | h5
      · exact h4.trans (ih h5 (by omega))
      · rw [h5]; exact h4
  have hYi {i j} (hi : i ≤ n) (hj : j ≤ n) (he : Y i = Y j) : i = j := by
    rcases lt_trichotomy i j with h4 | h4 | h4
    · have := hrk i j h4 hj; rw [he] at this; omega
    · exact h4
    · have := hrk j i h4 hi; rw [he] at this; omega
  have hYa {i j} (hi : i ≤ n) (hj : j ≤ n) : G.Adj (Y i) (Y j) ↔ j = i + 1 ∨ i = j + 1 := by
    constructor
    · intro h4
      rcases R.all h4 with h5 | h5
      · rw [hY] at h5
        by_cases h6 : i + 1 ≤ n
        · exact .inl (hYi hj h6 h5.symm)
        · exact (h2 (show Y (n+1) ∈ F by rw [show n + 1 = i + 1 by omega, h5]; exact hYF hj)).elim
      · rw [hY] at h5
        by_cases h6 : j + 1 ≤ n
        · exact .inr (hYi hi h6 h5.symm)
        · exact (h2 (show Y (n+1) ∈ F by rw [show n + 1 = j + 1 by omega, h5]; exact hYF hi)).elim
    · rintro (rfl | rfl)
      · have := R.step (Y i) (nz (hYF hi)); rwa [hY] at this
      · have := R.step (Y j) (nz (hYF hj)); rw [hY] at this; exact this.symm
  let Bs := (Icc 1 n).filter fun i => 2 ≤ (Ch R F (Y i)).card
  have hBs {i} (hi : i ∈ Bs) : 1 ≤ i ∧ i ≤ n := mem_Icc.1 (mem_filter.1 hi).1
  -- a child off the chain
  have hl (i) : ∃ u, i ∈ Bs → u ∈ F ∧ R.p u = Y i ∧ u ≠ Y (i-1) := by
    by_cases hi : i ∈ Bs
    · obtain ⟨u, hu, hne⟩ := exists_ne_of_one_lt_card (s:=Ch R F (Y i)) (mem_filter.1 hi).2 (Y (i-1))
      exact ⟨u, fun _ => ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2, hne⟩⟩
    · exact ⟨v, fun h => (hi h).elim⟩
  choose l hl using hl
  have hlY {i j} (hi : i ∈ Bs) (hj : j ≤ n) : Y j ≠ l i := fun he => by
    obtain ⟨h4, h5, h6⟩ := hl i hi
    rw [← he, hY] at h5
    by_cases h7 : j + 1 ≤ n
    · have h8 := hYi h7 (hBs hi).2 h5
      exact h6 (by rw [← he, ← h8]; rfl)
    · exact h2 (show Y (n+1) ∈ F by rw [show n + 1 = j + 1 by omega, h5]; exact hYF (hBs hi).2)
  obtain ⟨N, s, dir, g1, g2, _, g3, B, g4, g5⟩ := window (n:=n) (Bs:=Bs) h0 (fun i hi => hBs hi) (hC.trans h3)
  have pinj {i j} (hi : i < 2*N) (hj : j < 2*N) (he : pos dir s i = pos dir s j) : i = j := by
    have := (g3 i hi).2; have := (g3 j hj).2
    unfold pos at he
    cases dir <;> simp only [Bool.false_eq_true, if_false, if_true, true_implies, forall_true_left] at * <;> omega
  have lt {x} (hx : x ∈ B) : 2*x < 2*N := by have := (g5 x hx).1; omega
  refine ⟨N, B, fun i => Y (pos dir s i), fun x => l (pos dir s (2*x)), g1, g2, g4,
    ⟨fun i hi => hYF (g3 i hi).1, fun x hx => (hl _ (g5 x hx).2).1, fun i hi j hj he => pinj hi hj (hYi (g3 i hi).1 (g3 j hj).1 he),
      fun x hx x' hx' he => ?_, fun i hi x hx => hlY (g5 x hx).2 (g3 i hi).1, fun i hi j hj => ?_, fun i hi x hx => ?_,
      fun x hx x' hx' ha => ?_, fun x hx => (g5 x hx).1⟩, fun i hi => ⟨_, rfl, fun j hj => hYF (hj.trans (g3 i hi).1)⟩, fun x hx => ⟨lt hx, (hl _ (g5 x hx).2).2.1⟩⟩
  · have h4 := (hl _ (g5 x hx).2).2.1
    have he : l (pos dir s (2*x)) = l (pos dir s (2*x')) := he
    rw [he, (hl _ (g5 x' hx').2).2.1] at h4
    have := pinj (lt hx) (lt hx') (hYi (hBs (g5 x hx).2).2 (hBs (g5 x' hx').2).2 h4.symm)
    omega
  · refine (hYa (g3 i hi).1 (g3 j hj).1).trans ?_
    have := (g3 i hi).2; have := (g3 j hj).2
    unfold pos
    cases dir <;> simp only [Bool.false_eq_true, if_false, if_true, true_implies, forall_true_left] at * <;> omega
  · constructor
    · intro ha
      rcases R.all ha with h4 | h4
      · rw [hY] at h4
        by_cases h5 : pos dir s i + 1 ≤ n
        · exact (hlY (g5 x hx).2 h5 h4).elim
        · have h6 := (g3 i hi).1
          exact (h2 (show Y (n+1) ∈ F by rw [show n + 1 = pos dir s i + 1 by omega, h4]; exact (hl _ (g5 x hx).2).1)).elim
      · rw [(hl _ (g5 x hx).2).2.1] at h4
        exact (pinj (lt hx) hi (hYi (hBs (g5 x hx).2).2 (g3 i hi).1 h4)).symm
    · rintro rfl
      have h4 := R.step _ (nz (hl _ (g5 x hx).2).1)
      rw [(hl _ (g5 x hx).2).2.1] at h4; exact h4.symm
  · rcases R.all ha with h4 | h4
    · rw [(hl _ (g5 x hx).2).2.1] at h4
      exact hlY (g5 x' hx').2 (hBs (g5 x hx).2).2 h4
    · rw [(hl _ (g5 x' hx').2).2.1] at h4
      exact hlY (g5 x hx).2 (hBs (g5 x' hx').2).2 h4

end LargeTrees.Struct

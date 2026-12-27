import LargeTrees.Place.CoreRules
import LargeTrees.Place.Medium.Uncovered
import LargeTrees.Rows.SmallEdits

/-!
# Tests against the core

`tw P w x`: the test `x` of `Disc` as a weight on objects, for copies with multiplicities `w j` at positions `P j`. `Spr`: windows and linear relations of the positions have
small weight. Then the tests satisfy the hypotheses `Wn` and `Clr` of the estimate for the bulk, also when zones near the ends count as used.
-/

noncomputable section

namespace LargeTrees.Place
open Finset LargeTrees.Rows Function
open scoped Classical

variable {m T : ℕ} {P : Fin T → Fin (m+1)} {w : Fin T → ℝ} {x : Fin 4 × Fin (m+1)} {Us₀ : Finset (Nm m)} {cn : Fin T → Finset (Fin 4 × ℤ × ℤ)} {a b Rl M : ℝ} {J₀ J₁ : ℕ}

/-- The found object as a linear function of the position: slopes and constants. -/
def lns (x : Fin 4 × Fin (m+1)) : Finset (ℤ × ℤ) :=
  if x.1 = 0 then {(1, -(x.2.val : ℤ)), (-1, (x.2.val : ℤ))} else if x.1 = 1 then {(1, (x.2.val : ℤ))} else if x.1 = 2 then {(1, -(x.2.val : ℤ))} else {(2, -(x.2.val : ℤ))}
/-- Kind of the found object. -/
def knd (x : Fin 4 × Fin (m+1)) : Fin 3 := if x.1 = 0 then 2 else 1

theorem lns_card : (lns x).card ≤ 2 := by
  unfold lns; split_ifs
  · exact card_le_two
  all_goals rw [card_singleton]; norm_num
theorem lns_sgn {l : ℤ × ℤ} (h : l ∈ lns x) : l.1 = 1 ∨ l.1 = -1 ∨ l.1 = 2 := by
  unfold lns at h
  split_ifs at h
  · rcases mem_insert.1 h with rfl | h
    · exact .inl rfl
    · rw [mem_singleton.1 h]; exact .inr (.inl rfl)
  · rw [mem_singleton.1 h]; exact .inl rfl
  · rw [mem_singleton.1 h]; exact .inl rfl
  · rw [mem_singleton.1 h]; exact .inr (.inr rfl)

theorem fnd_lin {p : Fin (m+1)} {v : Nm m} (h : fnd x p = some v) : v.1 = knd x ∧ ∃ l ∈ lns x, (v.2.val : ℤ) = l.1 * (p.val : ℤ) + l.2 := by
  unfold fnd at h
  unfold knd lns
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    have h1 : ((dst x.2 p).val : ℤ) = |(p.val : ℤ) - x.2.val| := by unfold dst; exact Int.natCast_natAbs _
    dsimp only
    rw [h1]
    rcases le_total (0:ℤ) ((p.val : ℤ) - x.2.val) with h2 | h2
    · exact ⟨_, mem_insert_self _ _, by rw [abs_of_nonneg h2]; ring⟩
    · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), by rw [abs_of_nonpos h2]; ring⟩
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, _, mem_singleton_self _, ?_⟩
    show ((min (p.val + x.2.val) m : ℕ) : ℤ) = 1 * (p.val : ℤ) + x.2.val
    rw [min_eq_left h2]; push_cast; ring
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, _, mem_singleton_self _, ?_⟩
    show ((p.val - x.2.val : ℕ) : ℤ) = 1 * (p.val : ℤ) + -(x.2.val : ℤ)
    omega
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, _, mem_singleton_self _, ?_⟩
    have h6 : x.2.val + (nxt x.2 p).val = 2 * p.val := nxt_iff.1 ⟨by assumption, rfl⟩
    show ((nxt x.2 p).val : ℤ) = 2 * (p.val : ℤ) + -(x.2.val : ℤ)
    omega

/-- The test as a weight on objects. -/
def tw (P : Fin T → Fin (m+1)) (w : Fin T → ℝ) (x : Fin 4 × Fin (m+1)) (v : Nm m) : ℝ := ∑ j, w j * ind (fnd x (P j) = some v)

theorem tw_nonneg (hw : ∀ j, 0 ≤ w j) (v : Nm m) : 0 ≤ tw P w x v := sum_nonneg fun j _ => mul_nonneg (hw j) (ind_nonneg _)

theorem tw_sum (S : Nm m → Prop) : ∑ v, tw P w x v * ind (S v) = ∑ j, w j * ind (∃ v, fnd x (P j) = some v ∧ S v) := by
  simp only [tw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]
  rw [← mul_sum]
  congr 1
  rcases h : fnd x (P j) with _ | v
  · rw [ind_neg (fun ⟨v, h1, _⟩ => by cases h1)]
    exact sum_eq_zero fun v _ => by rw [ind_neg (fun h1 => by cases h1), zero_mul]
  · rw [sum_eq_single v (fun u _ hu => by rw [ind_neg (fun h1 => hu (Option.some.inj h1).symm), zero_mul]) fun h1 => absurd (mem_univ v) h1, ind_pos rfl, one_mul]
    exact le_antisymm (ind_mono fun h1 => ⟨v, rfl, h1⟩) (ind_mono fun ⟨u, h1, h2⟩ => by rw [Option.some.inj h1]; exact h2)

/-- Tests are sums over at most two linear functions of the position. -/
theorem tw_le (hw : ∀ j, 0 ≤ w j) {S : Nm m → Prop} {U : ℤ × ℤ → Fin T → Prop}
    (h : ∀ j v l, l ∈ lns x → v.1 = knd x → (v.2.val : ℤ) = l.1 * ((P j).val : ℤ) + l.2 → S v → U l j) : ∑ v, tw P w x v * ind (S v) ≤ ∑ l ∈ lns x, ∑ j, w j * ind (U l j) := by
  rw [tw_sum, sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((ind_mono fun ⟨v, h1, h2⟩ => ?_).trans (ind_ex (lns x) fun l => U l j)) (hw j)
  obtain ⟨h3, l, hl, h4⟩ := fnd_lin h1
  exact ⟨l, hl, h j v l hl h3 h4 h2⟩

/-- Windows and relations of the positions have small weight. `cn j`: objects made by the vertex `j` itself. -/
structure Spr (P : Fin T → Fin (m+1)) (w : Fin T → ℝ) (Us₀ : Finset (Nm m)) (cn : Fin T → Finset (Fin 4 × ℤ × ℤ)) (a b Rl M : ℝ) : Prop where
  w0 : ∀ j, 0 ≤ w j
  tot : ∑ j, w j ≤ M
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  win : ∀ (A : ℤ) (n : ℕ), ∑ j, w j * ind (A ≤ ((P j).val : ℤ) ∧ ((P j).val : ℤ) < A + n) ≤ a + b * n
  rel : ∀ (i : Fin 3) (α be t : ℤ), (α = 1 ∨ α = 2) → be ∈ Bes → ∑ j, w j * ind (∃ o ∈ Us₀, o.1 = i ∧ α * (o.2.val : ℤ) + be * ((P j).val : ℤ) = t) ≤
    Rl + ∑ j, w j * ind (∃ n ∈ cn j, n.1 = tg i α ∧ n.2.1 = -be ∧ n.2.2 = t)
  cnc : ∀ j, (cn j).card ≤ 10

theorem win_lin {s : ℤ} (hs : s ≠ 0) (A c : ℤ) (n : ℕ) : ∃ A' : ℤ, ∀ p : Fin (m+1), A ≤ s * (p.val : ℤ) + c ∧ s * (p.val : ℤ) + c < A + n → A' ≤ (p.val : ℤ) ∧ (p.val : ℤ) < A' + n := by
  rcases (univ.filter fun p : Fin (m+1) => A ≤ s * (p.val : ℤ) + c ∧ s * (p.val : ℤ) + c < A + n).eq_empty_or_nonempty with h | h
  · exact ⟨0, fun p hp => absurd (mem_filter.2 ⟨mem_univ p, hp⟩) (h ▸ not_mem_empty p)⟩
  · obtain ⟨p₀, h1, h2⟩ := exists_min_image _ (fun p : Fin (m+1) => p.val) h
    refine ⟨p₀.val, fun p hp => ?_⟩
    have h3 : p₀.val ≤ p.val := h2 p (mem_filter.2 ⟨mem_univ p, hp⟩)
    have h4 := (mem_filter.1 h1).2
    have h5 : |s * ((p.val : ℤ) - p₀.val)| < n := by rw [mul_sub, abs_lt]; constructor <;> linarith only [hp.1, hp.2, h4.1, h4.2]
    have h6 : (p.val : ℤ) - p₀.val ≤ |s * ((p.val : ℤ) - p₀.val)| := by
      rw [abs_mul]
      exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hs))
    constructor <;> omega

namespace Spr
variable (h : Spr P w Us₀ cn a b Rl M)
include h

theorem lin {s : ℤ} (hs : s ≠ 0) (A c : ℤ) (n : ℕ) : ∑ j, w j * ind (A ≤ s * ((P j).val : ℤ) + c ∧ s * ((P j).val : ℤ) + c < A + n) ≤ a + b * n := by
  obtain ⟨A', h1⟩ := win_lin (m:=m) hs A c n
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_mono (h1 (P j))) (h.w0 j)).trans (h.win A' n)

omit h in
theorem two {F : ℤ × ℤ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hF : ∀ l ∈ lns x, F l ≤ R) : ∑ l ∈ lns x, F l ≤ 2 * R := by
  refine (sum_le_card_nsmul _ _ _ hF).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lns_card) hR

theorem total : ∑ v, tw P w x v ≤ M := by
  have h1 := tw_sum (P:=P) (w:=w) (x:=x) fun _ => True
  simp only [ind_pos trivial, mul_one] at h1
  rw [h1]
  exact (sum_le_sum fun j _ => mul_le_of_le_one_right (h.w0 j) (ind_le_one _)).trans h.tot

theorem point (v : Nm m) : tw P w x v ≤ 2 * (a + b) := by
  have h1 := tw_le (P:=P) (x:=x) h.w0 (S:=fun u => u = v) (U:=fun l j => (v.2.val : ℤ) ≤ l.1 * ((P j).val : ℤ) + l.2 ∧ l.1 * ((P j).val : ℤ) + l.2 < (v.2.val : ℤ) + (1:ℕ))
    fun j u l _ _ h2 h3 => by subst h3; rw [h2]; constructor <;> push_cast <;> omega
  refine le_trans (le_of_eq ?_) (h1.trans (Spr.two (add_nonneg h.a0 h.b0) fun l hl => (h.lin (by rcases lns_sgn hl with h | h | h <;> rw [h] <;> norm_num) _ _ _).trans (by rw [Nat.cast_one, mul_one])))
  rw [sum_eq_single v (fun u _ hu => by rw [ind_neg hu, mul_zero]) fun h2 => absurd (mem_univ v) h2, ind_pos rfl, mul_one]

/-- Short windows. -/
theorem wn (Y : ℕ) : Med.Wn (tw P w x) Y (2 * (a + b * (3*Y : ℕ))) := by
  intro i A
  refine (tw_le (P:=P) (x:=x) h.w0 (U:=fun l j => (A : ℤ) ≤ l.1 * ((P j).val : ℤ) + l.2 ∧ l.1 * ((P j).val : ℤ) + l.2 < (A : ℤ) + (3*Y : ℕ)) fun j v l _ _ h2 h3 => ?_).trans
    (Spr.two (add_nonneg h.a0 (mul_nonneg h.b0 (Nat.cast_nonneg _))) fun l hl => h.lin (by rcases lns_sgn hl with h | h | h <;> rw [h] <;> norm_num) _ _ _)
  dsimp only
  rw [← h2]
  obtain ⟨_, h4, h5⟩ := h3
  constructor <;> push_cast <;> omega

end Spr

/-- Zones near the ends: labels below `J₀` or of right depth below `J₁`, lengths of depth below `J₀`. -/
def Zo (m J₀ J₁ : ℕ) : Finset (Nm m) := univ.filter fun v => (v.1 = 1 ∧ (v.2.val < J₀ ∨ m < v.2.val + J₁)) ∨ (v.1 = 2 ∧ m < v.2.val + J₀)

theorem Zo_win (hJ : J₁ ≤ J₀) {v : Nm m} (hv : v ∈ Zo m J₀ J₁) : v.2.val < J₀ ∨ (m : ℤ) + 1 - J₀ ≤ v.2.val := by
  rcases (mem_filter.1 hv).2 with ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega

/-- Exceptional constants. -/
def excs (w : Fin T → ℝ) (cn : Fin T → Finset (Fin 4 × ℤ × ℤ)) (x : Fin 4 × Fin (m+1)) (t : ℤ) : ℝ :=
  ∑ j, w j * ∑ β ∈ ({1, -1, 2, -2} : Finset ℤ), ∑ l ∈ lns x, ∑ n ∈ cn j, ind (n.2.2 = t - β * l.2)

/-- **The tests are clear of used objects.** `hx`: the test asks about an unused object. -/
theorem Spr.clr (h : Spr P w Us₀ cn a b Rl M) (hJ : J₁ ≤ J₀) (hRl : 0 ≤ Rl) (hx : ∀ j, ∀ n ∈ cn j, ∀ l ∈ lns x, ¬ (n.1 = tg (knd x) 1 ∧ n.2.1 = l.1 ∧ n.2.2 = l.2)) :
    Med.Clr (Us₀ ∪ Zo m J₀ J₁) (tw P w x) (2 * (Rl + 2 * (a + b * (2*J₀ : ℕ)))) (80 * M) (excs w cn x) := by
  have hz : 0 ≤ a + b * (2*J₀ : ℕ) := add_nonneg h.a0 (mul_nonneg h.b0 (Nat.cast_nonneg _))
  have hsg {l : ℤ × ℤ} (hl : l ∈ lns x) : l.1 ≠ 0 := by rcases lns_sgn hl with h | h | h <;> rw [h] <;> norm_num
  have he0 (t) : 0 ≤ excs w cn x t := sum_nonneg fun j _ => mul_nonneg (h.w0 j) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _)
  refine ⟨?_, fun i i' α β t hα hβ => ?_, he0, fun F => ?_⟩
  · refine (tw_le (P:=P) (x:=x) h.w0 (U:=fun l j => (∃ o ∈ Us₀, o.1 = knd x ∧ 1 * (o.2.val : ℤ) + (-l.1) * ((P j).val : ℤ) = l.2) ∨
      (((0:ℤ) ≤ l.1 * ((P j).val : ℤ) + l.2 ∧ l.1 * ((P j).val : ℤ) + l.2 < 0 + (2*J₀ : ℕ)) ∨ ((m : ℤ) + 1 - J₀ ≤ l.1 * ((P j).val : ℤ) + l.2 ∧ l.1 * ((P j).val : ℤ) + l.2 < (m : ℤ) + 1 - J₀ + (2*J₀ : ℕ))))
      fun j v l _ h1 h2 h3 => ?_).trans (Spr.two (add_nonneg hRl (mul_nonneg two_pos.le hz)) fun l hl => ?_)
    · rcases mem_union.1 h3 with h3 | h3
      · exact .inl ⟨v, h3, h1, by rw [h2]; ring⟩
      · right
        rw [← h2]
        have := Nat.lt_succ_iff.1 v.2.2
        rcases Zo_win hJ h3 with h4 | h4
        · left; push_cast; omega
        · by_cases h5 : v.2.val < J₀
          · left; push_cast; omega
          · right; push_cast; omega
    · have h1 := h.rel (knd x) 1 (-l.1) l.2 (.inl rfl) (by rcases lns_sgn hl with h | h | h <;> rw [h] <;> decide)
      have h0 : ∑ j, w j * ind (∃ n ∈ cn j, n.1 = tg (knd x) 1 ∧ n.2.1 = -(-l.1) ∧ n.2.2 = l.2) = 0 := sum_eq_zero fun j _ => by
        rw [ind_neg, mul_zero]
        rintro ⟨n, hn, h2, h3, h4⟩
        exact hx j n hn l hl ⟨h2, by rw [h3, neg_neg], h4⟩
      rw [h0, add_zero] at h1
      have h2 := h.lin (hsg hl) 0 l.2 (2*J₀)
      have h3 := h.lin (hsg hl) ((m : ℤ) + 1 - J₀) l.2 (2*J₀)
      refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((ind_or _ _).trans (add_le_add_left (ind_or _ _) _)) (h.w0 j)) ?_
      simp only [mul_add, sum_add_distrib]
      simp only [mul_add] at h2 h3
      linarith only [h1, h2, h3]
  · -- relations
    have hb {l : ℤ × ℤ} (hl : l ∈ lns x) : β * l.1 ∈ Bes := by
      rcases lns_sgn hl with h | h | h <;> rcases hβ with rfl | rfl | rfl | rfl <;> rw [h] <;> decide
    have hb0 {l : ℤ × ℤ} (hl : l ∈ lns x) : β * l.1 ≠ 0 := mul_ne_zero (by rcases hβ with rfl | rfl | rfl | rfl <;> norm_num) (hsg hl)
    refine (tw_le (P:=P) (x:=x) h.w0 (U:=fun l j => (∃ o ∈ Us₀, o.1 = i' ∧ α * (o.2.val : ℤ) + (β * l.1) * ((P j).val : ℤ) = t - β * l.2) ∨
      ((t - (2*J₀ : ℕ) + 1 ≤ (β * l.1) * ((P j).val : ℤ) + β * l.2 ∧ (β * l.1) * ((P j).val : ℤ) + β * l.2 < t - (2*J₀ : ℕ) + 1 + (2*J₀ : ℕ)) ∨
      (t - α * (m : ℤ) ≤ (β * l.1) * ((P j).val : ℤ) + β * l.2 ∧ (β * l.1) * ((P j).val : ℤ) + β * l.2 < t - α * (m : ℤ) + (2*J₀ : ℕ))))
      fun j v l _ _ h2 h3 => ?_).trans ?_
    · obtain ⟨_, o, ho, h4, h5⟩ := h3
      have h6 : (β * l.1) * ((P j).val : ℤ) + β * l.2 = β * (v.2.val : ℤ) := by rw [h2]; ring
      rcases mem_union.1 ho with ho | ho
      · exact .inl ⟨o, ho, h4, by linarith only [h5, h6]⟩
      · right
        rw [h6]
        have h7 := Nat.lt_succ_iff.1 o.2.2
        rcases Zo_win hJ ho with h8 | h8
        · left; rcases hα with rfl | rfl <;> push_cast <;> omega
        · right; rcases hα with rfl | rfl <;> push_cast <;> omega
    · have key : ∀ l ∈ lns x, ∑ j, w j * ind ((∃ o ∈ Us₀, o.1 = i' ∧ α * (o.2.val : ℤ) + (β * l.1) * ((P j).val : ℤ) = t - β * l.2) ∨
          ((t - (2*J₀ : ℕ) + 1 ≤ (β * l.1) * ((P j).val : ℤ) + β * l.2 ∧ (β * l.1) * ((P j).val : ℤ) + β * l.2 < t - (2*J₀ : ℕ) + 1 + (2*J₀ : ℕ)) ∨
          (t - α * (m : ℤ) ≤ (β * l.1) * ((P j).val : ℤ) + β * l.2 ∧ (β * l.1) * ((P j).val : ℤ) + β * l.2 < t - α * (m : ℤ) + (2*J₀ : ℕ)))) ≤
          (Rl + 2 * (a + b * (2*J₀ : ℕ))) + ∑ j, w j * ∑ n ∈ cn j, ind (n.2.2 = t - β * l.2) := fun l hl => by
        have h1 := h.rel i' α (β * l.1) (t - β * l.2) hα (hb hl)
        have h2 := h.lin (hb0 hl) (t - (2*J₀ : ℕ) + 1) (β * l.2) (2*J₀)
        have h3 := h.lin (hb0 hl) (t - α * (m : ℤ)) (β * l.2) (2*J₀)
        have h4 : ∑ j, w j * ind (∃ n ∈ cn j, n.1 = tg i' α ∧ n.2.1 = -(β * l.1) ∧ n.2.2 = t - β * l.2) ≤ ∑ j, w j * ∑ n ∈ cn j, ind (n.2.2 = t - β * l.2) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((ind_mono fun ⟨n, hn, _, _, h5⟩ => ⟨n, hn, h5⟩).trans (ind_ex _ _)) (h.w0 j)
        refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((ind_or _ _).trans (add_le_add_left (ind_or _ _) _)) (h.w0 j)) ?_
        simp only [mul_add (w _), sum_add_distrib]
        linarith only [h1, h2, h3, h4]
      refine (sum_le_sum key).trans ?_
      rw [sum_add_distrib]
      refine add_le_add ?_ ?_
      · exact Spr.two (add_nonneg hRl (mul_nonneg two_pos.le hz)) fun _ _ => le_rfl
      · rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (h.w0 j)
        exact single_le_sum (f:=fun β : ℤ => ∑ l ∈ lns x, ∑ n ∈ cn j, ind (n.2.2 = t - β * l.2)) (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _)
          (by rcases hβ with rfl | rfl | rfl | rfl <;> decide)
  · -- total weight of the exceptional constants
    unfold excs
    rw [sum_comm]
    refine le_trans (sum_le_sum fun j _ => ?_) (b:=∑ j, w j * 80) (by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left h.tot (by norm_num))
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (h.w0 j)
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 20 fun β _ => ?_).trans (by rw [nsmul_eq_mul, show (({1, -1, 2, -2} : Finset ℤ).card) = 4 by decide]; norm_num)
    rw [sum_comm]
    refine (Spr.two (R:=10) (by norm_num) fun l _ => ?_).trans (by norm_num)
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans (by rw [nsmul_eq_mul, mul_one]; exact_mod_cast h.cnc j)
    refine le_trans (sum_le_sum fun t _ => ind_mono (q:=t = n.2.2 + β * l.2) fun h1 => by omega) ?_
    by_cases h1 : n.2.2 + β * l.2 ∈ F
    · rw [sum_eq_single _ (fun u _ hu => ind_neg hu) fun h2 => absurd h1 h2, ind_pos rfl]
    · rw [sum_eq_zero fun u hu => ind_neg fun h2 => h1 (by rw [← h2]; exact hu)]; exact zero_le_one

end LargeTrees.Place

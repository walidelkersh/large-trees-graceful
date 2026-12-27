import Mathlib.Algebra.Order.Floor.Semiring
import LargeTrees.Rows.Numbers

/-!
# Rows: the noise law

Weights `pn a y` on pairs of labels at distance `d ≤ m - J`: for depth `h = m - d` the lower label
runs uniformly over the window `|2i - h| ≤ θh`, in both orientations. Every length has mass exactly
`1/m` and every label at most `(1+4θ)/m`. This discrete law replaces the continuous one in
`Fractional solution` (`completion.tex`).
-/

noncomputable section

namespace LargeTrees.Rows
open Finset
open scoped Classical

variable {θ : ℝ} {m J : ℕ}

def win (θ : ℝ) (h : ℕ) : Finset ℕ := (range (h+1)).filter fun i => |2*(i:ℝ) - h| ≤ θ*h

theorem mem_win {h i : ℕ} : i ∈ win θ h ↔ i ≤ h ∧ |2*(i:ℝ) - h| ≤ θ*h := by
  simp [win, Nat.lt_succ_iff]

theorem win_symm {h i : ℕ} (hi : i ≤ h) : h - i ∈ win θ h ↔ i ∈ win θ h := by
  rw [mem_win, mem_win, Nat.cast_sub hi]
  have : |2*((h:ℝ) - i) - h| = |2*(i:ℝ) - h| := by rw [← abs_neg]; congr 1; ring
  rw [this]
  exact ⟨fun h1 => ⟨hi, h1.2⟩, fun h1 => ⟨Nat.sub_le _ _, h1.2⟩⟩

theorem win_card (h0 : 0 < θ) (h1 : θ ≤ 1) (h : ℕ) : θ*h - 1 ≤ ((win θ h).card : ℝ) := by
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hl : 0 ≤ (1-θ)*h/2 := by have := sub_nonneg.2 h1; positivity
  have hu : 0 ≤ (1+θ)*h/2 := by positivity
  have hsub : Icc ⌈(1-θ)*h/2⌉₊ ⌊(1+θ)*h/2⌋₊ ⊆ win θ h := fun i hi => by
    obtain ⟨h2, h3⟩ := mem_Icc.1 hi
    have h4 := (Nat.ceil_le.1 h2)
    have h5 := (Nat.le_floor_iff hu).1 h3
    refine mem_win.2 ⟨?_, abs_le.2 ⟨by linarith only [h4], by linarith only [h5]⟩⟩
    have h6 : (i:ℝ) ≤ h := by nlinarith only [h5, h1, hh]
    exact_mod_cast h6
  have h2 := card_le_card hsub
  rw [Nat.card_Icc] at h2
  have h3 : ((⌊(1+θ)*h/2⌋₊ : ℕ) : ℝ) + 1 ≤ (win θ h).card + (⌈(1-θ)*h/2⌉₊ : ℕ) := by
    exact_mod_cast (by omega : ⌊(1+θ)*h/2⌋₊ + 1 ≤ (win θ h).card + ⌈(1-θ)*h/2⌉₊)
  have h4 := Nat.lt_floor_add_one ((1+θ)*h/2)
  have h5 := Nat.ceil_lt_add_one hl
  linarith only [h3, h4, h5]

/-- Mass of lower label `i` at depth `h`, one orientation. -/
def nu (θ : ℝ) (m J h i : ℕ) : ℝ :=
  if J ≤ h ∧ h < m ∧ i ∈ win θ h then 1/(2*m*(win θ h).card) else 0

theorem nu_nn (h i : ℕ) : 0 ≤ nu θ m J h i := by unfold nu; split <;> positivity

theorem nu_symm {h i : ℕ} (hi : i ≤ h) : nu θ m J h (h - i) = nu θ m J h i := by
  unfold nu; simp only [win_symm hi]

/-- Noise mass of an ordered pair of labels. -/
def pn (θ : ℝ) (m J a y : ℕ) : ℝ :=
  if a < y then nu θ m J (m - (y - a)) a else if y < a then nu θ m J (m - (a - y)) y else 0

theorem pn_nn (a y : ℕ) : 0 ≤ pn θ m J a y := by
  unfold pn; split
  · exact nu_nn _ _
  · split
    · exact nu_nn _ _
    · exact le_rfl

theorem pn_symm (a y : ℕ) : pn θ m J a y = pn θ m J y a := by
  unfold pn
  rcases lt_trichotomy a y with h | rfl | h
  · rw [if_pos h, if_neg h.not_lt, if_pos h]
  · rfl
  · rw [if_neg h.not_lt, if_pos h, if_pos h]

/-- Standing size conditions. -/
structure NC (θ : ℝ) (J : ℕ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1/10
  big : 2/θ^2 ≤ J

theorem NC.card (hN : NC θ J) {h : ℕ} (hh : J ≤ h) :
    θ*(1-θ)*h ≤ ((win θ h).card : ℝ) ∧ (0:ℝ) < h ∧ 0 < θ*(1-θ)*h := by
  have h0 := hN.pos
  have h1 := hN.small
  have h2 : 2/θ^2 ≤ (h:ℝ) := hN.big.trans (by exact_mod_cast hh)
  have h3 : 2 ≤ h*θ^2 := (div_le_iff₀ (by positivity)).1 h2
  have h4 : (0:ℝ) < h := (by positivity : (0:ℝ) < 2/θ^2).trans_le h2
  refine ⟨le_trans ?_ (win_card h0 (h1.trans (by norm_num)) h), h4, ?_⟩
  · nlinarith only [h3]
  · exact mul_pos (mul_pos h0 (by linarith only [h1])) h4

theorem NC.nu_le (hN : NC θ J) (hm : 0 < m) (h i : ℕ) :
    nu θ m J h i ≤ if J ≤ h ∧ h < m ∧ i ∈ win θ h then 1/(2*m*(θ*(1-θ)*h)) else 0 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold nu
  split
  · next h1 =>
      obtain ⟨h2, -, h3⟩ := hN.card h1.1
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
  · exact le_rfl

/-- Depths `h` whose window contains `z`. -/
def dep (θ : ℝ) (m J z : ℕ) : Finset ℕ := (range m).filter fun h => J ≤ h ∧ z ∈ win θ h

theorem NC.dep_bound (hN : NC θ J) {z h : ℕ} (hh : h ∈ dep θ m J z) :
    h < m ∧ J ≤ h ∧ 2*z/(1+θ) ≤ (h:ℝ) ∧ (h:ℝ) ≤ 2*z/(1-θ) := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hh
  have h0 := hN.pos
  have h4 := hN.small
  obtain ⟨h5, h6⟩ := abs_le.1 (mem_win.1 h3).2
  refine ⟨mem_range.1 h1, h2, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith only [h6]
  · rw [le_div_iff₀ (by linarith)]; linarith only [h5]

theorem NC.sum_nu (hN : NC θ J) (hm : 0 < m) (z : ℕ) {L : ℝ} (hL : 0 < L)
    (hLh : ∀ h ∈ dep θ m J z, L ≤ (h:ℝ)) :
    ∑ h ∈ range m, nu θ m J h z ≤ (dep θ m J z).card * (1/(2*m*(θ*(1-θ)*L))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := hN.pos
  have h1 : 0 < 1 - θ := by linarith only [hN.small]
  have h2 : ∑ h ∈ range m, nu θ m J h z = ∑ h ∈ dep θ m J z, nu θ m J h z := by
    refine (sum_subset (filter_subset _ _) fun h hh hh' => ?_).symm
    unfold nu
    exact if_neg fun h3 => hh' (mem_filter.2 ⟨hh, h3.1, h3.2.2⟩)
  rw [h2, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun h hh => (hN.nu_le hm h z).trans ?_
  split
  · exact one_div_le_one_div_of_le (by positivity) (by
      have := hLh h hh
      gcongr)
  · positivity

theorem card_dep_le {z : ℕ} {L U : ℝ} (hU : 0 ≤ U) (hLU : L ≤ U)
    (h : ∀ h ∈ dep θ m J z, L ≤ (h:ℝ) ∧ (h:ℝ) ≤ U) : ((dep θ m J z).card : ℝ) ≤ U - L + 1 := by
  have h1 : dep θ m J z ⊆ Icc ⌈L⌉₊ ⌊U⌋₊ := fun k hk =>
    mem_Icc.2 ⟨Nat.ceil_le.2 (h k hk).1, (Nat.le_floor_iff hU).2 (h k hk).2⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  by_cases h3 : ⌈L⌉₊ ≤ ⌊U⌋₊ + 1
  · have h4 : ((dep θ m J z).card : ℝ) + (⌈L⌉₊ : ℕ) ≤ (⌊U⌋₊ : ℕ) + 1 := by
      exact_mod_cast (by omega : (dep θ m J z).card + ⌈L⌉₊ ≤ ⌊U⌋₊ + 1)
    have h5 := Nat.le_ceil L
    have h6 := Nat.floor_le hU
    linarith only [h4, h5, h6]
  · have h4 : (dep θ m J z).card = 0 := by omega
    rw [h4, Nat.cast_zero]
    linarith only [hLU]

theorem inv_sq_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1/10) : 1/(1-θ)^2 ≤ 1 + 3*θ := by
  rw [div_le_iff₀ (by have : 0 < 1 - θ := by linarith
                      positivity)]
  nlinarith only [h0, h1, mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

/-- One window sum. -/
theorem NC.single (hN : NC θ J) (hm : 0 < m) (z : ℕ) :
    ∑ h ∈ range m, nu θ m J h z ≤ (1 + 4*θ)/m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := hN.pos
  have hs := hN.small
  have h1 : 0 < 1 - θ := by linarith only [hs]
  have hJ : (0:ℝ) < J := (by positivity : (0:ℝ) < 2/θ^2).trans_le hN.big
  by_cases hne : (dep θ m J z).Nonempty
  · obtain ⟨k, hk⟩ := hne
    obtain ⟨-, k1, -, k3⟩ := hN.dep_bound hk
    have hz : (1-θ)*J ≤ 2*z := by
      have h2 : (J:ℝ) ≤ 2*z/(1-θ) := le_trans (by exact_mod_cast k1) k3
      rw [le_div_iff₀ h1] at h2; linarith only [h2]
    have hz0 : (0:ℝ) < z := by nlinarith only [hz, mul_pos h1 hJ]
    have hL : 0 < 2*z/(1+θ) := by positivity
    have h2 := hN.sum_nu hm z hL fun h hh => (hN.dep_bound hh).2.2.1
    have h3 := card_dep_le (θ:=θ) (m:=m) (J:=J) (z:=z) (U:=2*z/(1-θ)) (by positivity)
      (div_le_div_of_nonneg_left (by positivity) h1 (by linarith only [h0]))
      fun h hh => (hN.dep_bound hh).2.2
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_)
    have h4 : (2*z/(1-θ) - 2*z/(1+θ) + 1) * (1/(2*m*(θ*(1-θ)*(2*z/(1+θ))))) =
        (1/(1-θ)^2 + (1+θ)/(4*z*θ*(1-θ)))/m := by field_simp; ring
    rw [h4]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    have h5 : (1+θ)/(4*z*θ*(1-θ)) ≤ θ := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : 2 ≤ J*θ^2 := (div_le_iff₀ (by positivity)).1 hN.big
      have h7 : (1-θ)*(2*(1-θ)*2) ≤ (1-θ)*(2*(2*z*θ^2)) := by
        have h8 := mul_le_mul_of_nonneg_right hz (sq_nonneg θ)
        have h9 := mul_le_mul_of_nonneg_left h6 h1.le
        exact mul_le_mul_of_nonneg_left (by linarith only [h8, h9]) h1.le
      have h9 : θ*(4*z*θ*(1-θ)) = (1-θ)*(2*(2*z*θ^2)) := by ring
      rw [h9]
      nlinarith only [h7, hs, h0]
    linarith only [h5, inv_sq_le h0 hs]
  · rw [not_nonempty_iff_eq_empty] at hne
    have h2 := hN.sum_nu hm z one_pos (by rw [hne]; simp)
    rw [hne] at h2
    simp only [card_empty, Nat.cast_zero, zero_mul] at h2
    exact h2.trans (by positivity)

/-- The two window sums at a label. -/
theorem NC.pair (hN : NC θ J) (hm : 0 < m) {z z' : ℕ} (hz : z + z' = m) :
    ∑ h ∈ range m, nu θ m J h z + ∑ h ∈ range m, nu θ m J h z' ≤ (1 + 4*θ)/m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := hN.pos
  have hs := hN.small
  have h1 : 0 < 1 - θ := by linarith only [hs]
  have hzz : (z:ℝ) + z' = m := by exact_mod_cast hz
  have hempty (x : ℕ) (hx : dep θ m J x = ∅) : ∑ h ∈ range m, nu θ m J h x ≤ 0 := by
    have h2 := hN.sum_nu hm x one_pos (by rw [hx]; simp)
    rw [hx] at h2
    simpa using h2
  by_cases hne : (dep θ m J z).Nonempty
  · by_cases hne' : (dep θ m J z').Nonempty
    · have hhalf {x x' : ℕ} (hx : (x:ℝ) + x' = m) (hne : (dep θ m J x).Nonempty) :
          (1-θ)*m ≤ 2*x' := by
        obtain ⟨k, hk⟩ := hne
        obtain ⟨k0, -, k2, -⟩ := hN.dep_bound hk
        have h2 : 2*x ≤ (k:ℝ)*(1+θ) := (div_le_iff₀ (by linarith only [h0])).1 k2
        have h3 : (k:ℝ) ≤ m := by exact_mod_cast k0.le
        nlinarith only [h2, h3, hx, h0]
      have a' := hhalf hzz hne
      have a := hhalf (by linarith only [hzz] : (z':ℝ) + z = m) hne'
      have hL : 0 < (1-θ)*m/(1+θ) := by positivity
      have hdep {x : ℕ} (hx : (1-θ)*m ≤ 2*x) (hx' : x ≤ m)
          (hne : (dep θ m J x).Nonempty) :
          ∑ h ∈ range m, nu θ m J h x ≤ (m - 2*x/(1+θ)) *
            (1/(2*m*(θ*(1-θ)*((1-θ)*m/(1+θ))))) := by
        refine (hN.sum_nu hm x hL fun h hh => le_trans ?_ (hN.dep_bound hh).2.2.1).trans ?_
        · exact div_le_div_of_nonneg_right hx (by positivity)
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          obtain ⟨k, hk⟩ := hne
          obtain ⟨k0, -, k2, -⟩ := hN.dep_bound hk
          have k0' : (k:ℝ) ≤ m - 1 := by
            have : (k:ℝ) + 1 ≤ m := by exact_mod_cast k0
            linarith only [this]
          have h2 := card_dep_le (θ:=θ) (m:=m) (J:=J) (z:=x) (L:=2*x/(1+θ)) (U:=m-1)
            (by linarith only [k0', Nat.cast_nonneg (α:=ℝ) k])
            (k2.trans k0') fun h hh => by
              obtain ⟨l0, -, l2, -⟩ := hN.dep_bound hh
              refine ⟨l2, ?_⟩
              have : (h:ℝ) + 1 ≤ m := by exact_mod_cast l0
              linarith only [this]
          linarith only [h2]
      refine (add_le_add (hdep a (by omega) hne) (hdep a' (by omega) hne')).trans ?_
      have h2 : (m - 2*z/(1+θ)) * (1/(2*m*(θ*(1-θ)*((1-θ)*m/(1+θ))))) +
          (m - 2*z'/(1+θ)) * (1/(2*m*(θ*(1-θ)*((1-θ)*m/(1+θ))))) = (1/(1-θ)^2)/m := by
        have h3 : (z':ℝ) = m - z := by linarith only [hzz]
        rw [h3]
        field_simp
        ring
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith only [inv_sq_le h0 hs, h0]) hm0.le
    · linarith only [hN.single hm z, hempty z' (not_nonempty_iff_eq_empty.1 hne')]
  · linarith only [hN.single hm z', hempty z (not_nonempty_iff_eq_empty.1 hne)]

/-- **Label marginals of the noise.** -/
theorem NC.label (hN : NC θ J) (hm : 0 < m) {a : ℕ} (ha : a ≤ m) :
    ∑ y ∈ range (m+1), pn θ m J a y ≤ (1 + 4*θ)/m := by
  refine le_trans ?_ (hN.pair hm (Nat.add_sub_cancel' ha))
  have h1 (y) : pn θ m J a y = (if a < y then nu θ m J (m - (y - a)) a else 0) +
      if y < a then nu θ m J (m - (a - y)) y else 0 := by
    unfold pn
    rcases lt_trichotomy a y with h | rfl | h
    · rw [if_pos h, if_pos h, if_neg h.not_lt, add_zero]
    · simp
    · rw [if_neg h.not_lt, if_pos h, if_neg h.not_lt, zero_add]
  simp only [h1, sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_filter]
    refine le_trans (le_of_eq (sum_image (g:=fun y => m - (y - a))
      (f:=fun h => nu θ m J h a) fun y hy y' hy' he => ?_).symm)
      (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun _ _ _ => nu_nn _ _)
    · obtain ⟨h2, h3⟩ := mem_filter.1 hy
      obtain ⟨h4, h5⟩ := mem_filter.1 hy'
      have := mem_range.1 h2
      have := mem_range.1 h4
      dsimp only at he
      omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hh
      obtain ⟨h2, h3⟩ := mem_filter.1 hy
      have := mem_range.1 h2
      exact mem_range.2 (by omega)
  · rw [← sum_filter]
    have h2 : ∑ y ∈ (range (m+1)).filter (fun y => y < a), nu θ m J (m - (a - y)) y =
        ∑ y ∈ (range (m+1)).filter (fun y => y < a), nu θ m J (m - (a - y)) (m - a) := by
      refine sum_congr rfl fun y hy => ?_
      have h3 := (mem_filter.1 hy).2
      rw [← nu_symm (h:=m - (a - y)) (i:=y) (by omega)]
      congr 1
      omega
    rw [h2]
    refine le_trans (le_of_eq (sum_image (g:=fun y => m - (a - y))
      (f:=fun h => nu θ m J h (m - a)) fun y hy y' hy' he => ?_).symm)
      (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun _ _ _ => nu_nn _ _)
    · have h3 := (mem_filter.1 hy).2
      have h4 := (mem_filter.1 hy').2
      dsimp only at he
      omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hh
      have h3 := (mem_filter.1 hy).2
      exact mem_range.2 (by omega)

/-- **Length marginals of the noise.** -/
theorem NC.length (hN : NC θ J) {d : ℕ} (hd : 1 ≤ d) (hdJ : d + J ≤ m) :
    ∑ a ∈ range (m+1), ∑ y ∈ range (m+1), (if gap a y = d then pn θ m J a y else 0) = 1/m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let f : ℕ → ℕ → ℝ := fun a y => if a < y ∧ gap a y = d then nu θ m J (m - d) a else 0
  have h1 (a y) : (if gap a y = d then pn θ m J a y else 0) = f a y + f y a := by
    simp only [f, gap_comm y a]
    by_cases hg : gap a y = d
    · have hg' := hg
      unfold gap at hg'
      rcases lt_trichotomy a y with h | rfl | h
      · rw [if_pos hg, if_pos ⟨h, hg⟩, if_neg fun h' => h.not_lt h'.1, add_zero, pn, if_pos h]
        congr 1; omega
      · omega
      · rw [if_pos hg, if_neg fun h' => h.not_lt h'.1, if_pos ⟨h, hg⟩, zero_add, pn,
          if_neg h.not_lt, if_pos h]
        congr 1; omega
    · rw [if_neg hg, if_neg fun h => hg h.2, if_neg fun h => hg h.2, add_zero]
  have h2 : ∑ a ∈ range (m+1), ∑ y ∈ range (m+1), f a y = 1/(2*m) := by
    have h3 (a) (ha : a ∈ range (m+1)) : ∑ y ∈ range (m+1), f a y =
        if a ∈ win θ (m-d) then 1/(2*(m:ℝ)*(win θ (m-d)).card) else 0 := by
      by_cases had : a + d ≤ m
      · rw [sum_eq_single (a+d)]
        · simp only [f]
          rw [if_pos ⟨by omega, by unfold gap; omega⟩, nu]
          have h4 : J ≤ m - d ∧ m - d < m := by omega
          simp only [h4.1, h4.2, true_and]
        · intro y _ hy
          exact if_neg fun h => hy (by have := h.2; unfold gap at this; omega)
        · intro h; exact absurd (mem_range.2 (by omega)) h
      · rw [if_neg fun h => had (by have := (mem_win.1 h).1; omega)]
        refine sum_eq_zero fun y hy => if_neg fun h => ?_
        have h4 := mem_range.1 hy
        have h5 := h.2
        unfold gap at h5
        omega
    rw [sum_congr rfl h3, ← sum_filter, sum_const, nsmul_eq_mul]
    have h4 : (range (m+1)).filter (fun a => a ∈ win θ (m-d)) = win θ (m-d) := by
      ext a
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      intro h
      have := (mem_win.1 h).1
      omega
    rw [h4]
    obtain ⟨h5, -, h6⟩ := hN.card (h:=m-d) (by omega)
    have h7 := h6.trans_le h5
    field_simp
    ring
  simp only [h1, sum_add_distrib]
  rw [h2, sum_comm, h2, show (1:ℝ)/(2*m) = 1/m/2 by rw [div_div, mul_comm]]
  ring

/-- Pointwise bound and support of the noise. -/
theorem NC.pn_le (hN : NC θ J) (hm : 0 < m) {a y : ℕ} (h : pn θ m J a y ≠ 0) :
    ∃ i, i ∈ win θ (m - gap a y) ∧ (i = a ∨ i = y) ∧ i = min a y ∧ J ≤ m - gap a y ∧
      1 ≤ gap a y ∧ pn θ m J a y ≤ 1/(m*(θ*(m - gap a y : ℕ))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h0 := hN.pos
  have hs := hN.small
  have key (h' i : ℕ) (hne : nu θ m J h' i ≠ 0) : i ∈ win θ h' ∧ J ≤ h' ∧ h' < m ∧
      nu θ m J h' i ≤ 1/(m*(θ*h')) := by
    have h1 : J ≤ h' ∧ h' < m ∧ i ∈ win θ h' := Classical.byContradiction fun h1 =>
      hne (by unfold nu; exact if_neg h1)
    obtain ⟨-, h2, h3⟩ := hN.card h1.1
    refine ⟨h1.2.2, h1.1, h1.2.1, (hN.nu_le hm h' i).trans ?_⟩
    rw [if_pos h1]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : 0 < (m:ℝ)*(θ*h') := by positivity
    nlinarith only [h4, hs]
  unfold pn at h ⊢
  rcases lt_trichotomy a y with hlt | rfl | hlt
  · rw [if_pos hlt] at h ⊢
    have hg : y - a = gap a y := by unfold gap; omega
    rw [hg] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := key _ _ h
    exact ⟨a, h1, Or.inl rfl, by omega, h2, by unfold gap; omega, h4⟩
  · simp at h
  · rw [if_neg hlt.not_lt, if_pos hlt] at h ⊢
    have hg : a - y = gap a y := by unfold gap; omega
    rw [hg] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := key _ _ h
    exact ⟨y, h1, Or.inr rfl, by omega, h2, by unfold gap; omega, h4⟩

end LargeTrees.Rows

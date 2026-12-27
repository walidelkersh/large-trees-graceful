import LargeTrees.Place.Medium.Bulk
import LargeTrees.Place.Medium.LowerLoads

/-!
# Uncovered weight of the bulk

`bulk_unc`: the fractional shortfall seen by a test is small, apart from the middle labels and the short lengths (`Deep`). The test must have small weight
in short windows (`Wn`) and on linear relations with the objects used before (`Clr`).
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open RandomTree.Colour (Law)
open scoped Classical

variable {m J J₀ n L w H Y : ℕ} {q τ c D ε δ R B M E : ℝ} {exc : ℤ → ℝ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {lo : Lf → Bool} {e : Lf → ℕ} {ω : Nm m → ℝ}

/-- Small weight in every window. -/
def Wn (ω : Nm m → ℝ) (Y : ℕ) (R : ℝ) : Prop := ∀ (i : Fin 3) (a : ℕ), ∑ v, ω v * ind (v.1 = i ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y) ≤ R

/-- Middle labels and short lengths. -/
def Deep (J Y : ℕ) (v : Nm m) : Prop := (v.1 = 1 ∧ m < 2 * min v.2.val (m - v.2) + J + 2*Y) ∨ (v.1 = 2 ∧ v.2.val < J)

/-- Objects close to an end. -/
def Nr (J₀ : ℕ) (v : Nm m) : Prop := min v.2.val (m - v.2) < J₀

/-- Regular labels. -/
def R₁ (m J J₀ n Y : ℕ) : Finset (Fin (m+1)) := univ.filter fun y => Rg J J₀ n Y (min y.val (m-y)) ∧ J₀ + Y ≤ min y.val (m-y) ∧ 2 * min y.val (m-y) + J + 2*Y ≤ m
/-- Regular lengths. -/
def R₂ (m J J₀ n Y : ℕ) : Finset (Fin (m+1)) := univ.filter fun d => Rg J J₀ n Y (min d.val (m-d)) ∧ J₀ + Y ≤ min d.val (m-d) ∧ 2 * min d.val (m-d) + 2*Y ≤ m ∧ J ≤ d.val

/-- Starts of the exceptional windows. -/
def Ws (m J J₀ n Y : ℕ) : Finset ℕ := ((range (n+2)).image fun i => J₀ * 2^i + 1 - Y) ∪ ((range (n+2)).image fun i => m + 1 - J₀ * 2^i - Y) ∪ {0, m + 1 - J₀, J + 1 - Y, m + 1 - J - Y, m/2 + 1 - Y}

theorem Ws_card : (Ws m J J₀ n Y).card ≤ 2*n + 9 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_le_five).trans ?_)
  rw [card_range]; omega

theorem not_reg (hY : 1 ≤ Y) {k x : ℕ} (hx : x ≤ m) (hk : k = min x (m-x)) (hN : J₀ ≤ k) (h : ¬ (Rg J J₀ n Y k ∧ J₀ + Y ≤ k ∧ 2*k + 2*Y ≤ m)) :
    ∃ a ∈ Ws m J J₀ n Y, a ≤ x ∧ x < a + 3*Y := by
  -- windows around a depth
  have near {p : ℕ} (h1 : k < p + Y) (h2 : p < k + Y) : (p + 1 - Y ≤ x ∧ x < p + 1 - Y + 3*Y) ∨ (m + 1 - p - Y ≤ x ∧ x < m + 1 - p - Y + 3*Y) := by omega
  by_cases h1 : 2*k + 2*Y ≤ m
  swap
  · exact ⟨_, mem_union_right _ (show m/2 + 1 - Y ∈ _ by simp), by omega, by omega⟩
  by_cases h3 : Rg J J₀ n Y k
  · have h4 : ¬ J₀ + Y ≤ k := fun h4 => h ⟨h3, h4, h1⟩
    rcases h3.two 0 (Nat.zero_le _) with h5 | h5 <;> rw [pow_zero, mul_one] at h5 <;> omega
  by_cases h4 : J + Y ≤ k ∨ k + Y ≤ J
  · have h5 : ∃ i ≤ n+1, ¬ (J₀ * 2^i + Y ≤ k ∨ k + Y ≤ J₀ * 2^i) := Classical.byContradiction fun h5 => h3 ⟨fun i hi => Classical.byContradiction fun h6 => h5 ⟨i, hi, h6⟩, h4⟩
    obtain ⟨i, hi, h6⟩ := h5
    have hi := mem_range.2 (Nat.lt_succ_of_le hi)
    rcases near (p:=J₀*2^i) (by omega) (by omega) with h7 | h7
    · exact ⟨_, mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi)), h7⟩
    · exact ⟨_, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi)), h7⟩
  · rcases near (p:=J) (by omega) (by omega) with h7 | h7
    · exact ⟨_, mem_union_right _ (by simp), h7⟩
    · exact ⟨_, mem_union_right _ (show m + 1 - J - Y ∈ _ by simp), h7⟩

/-- Weight of the irregular objects. -/
theorem irr_le (hω : ∀ v, 0 ≤ ω v) (hW : Wn ω Y R) (hY : 1 ≤ Y) :
    ∑ v, ω v * ind ((v.1 = 1 ∧ v.2 ∉ R₁ m J J₀ n Y) ∨ (v.1 = 2 ∧ v.2 ∉ R₂ m J J₀ n Y)) ≤ ∑ v, ω v * ind (Deep J Y v) + ∑ v, ω v * ind (Nr J₀ v) + (4*n + 18) * R := by
  have hR : 0 ≤ R := (sum_nonneg fun v _ => mul_nonneg (hω v) (ind_nonneg _)).trans (hW 0 0)
  have h1 (v : Nm m) : ω v * ind ((v.1 = 1 ∧ v.2 ∉ R₁ m J J₀ n Y) ∨ (v.1 = 2 ∧ v.2 ∉ R₂ m J J₀ n Y)) ≤ ω v * ind (Deep J Y v) + ω v * ind (Nr J₀ v) +
      ∑ a ∈ Ws m J J₀ n Y, (ω v * ind (v.1 = 1 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y) + ω v * ind (v.1 = 2 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y)) := by
    simp only [← mul_add, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hω v)
    have h0 : 0 ≤ ∑ a ∈ Ws m J J₀ n Y, (ind (v.1 = 1 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y) + ind (v.1 = 2 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y)) :=
      sum_nonneg fun _ _ => add_nonneg (ind_nonneg _) (ind_nonneg _)
    by_cases h2 : (v.1 = 1 ∧ v.2 ∉ R₁ m J J₀ n Y) ∨ (v.1 = 2 ∧ v.2 ∉ R₂ m J J₀ n Y)
    swap
    · rw [ind_neg h2]; exact add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) h0
    by_cases h3 : Deep J Y v
    · rw [ind_pos h2, ind_pos h3, add_assoc]; exact le_add_of_nonneg_right (add_nonneg (ind_nonneg _) h0)
    by_cases h3' : Nr J₀ v
    · rw [ind_pos h2, ind_neg h3, ind_pos h3', zero_add]; exact le_add_of_nonneg_right h0
    rw [ind_pos h2, ind_neg h3, ind_neg h3', zero_add, zero_add]
    have hx := Nat.lt_succ_iff.1 v.2.isLt
    have h4 : ∃ a ∈ Ws m J J₀ n Y, a ≤ v.2.val ∧ v.2.val < a + 3*Y := by
      refine not_reg hY hx rfl (Nat.le_of_not_lt h3') fun h5 => ?_
      rcases h2 with h2 | h2
      · exact h2.2 (mem_filter.2 ⟨mem_univ _, h5.1, h5.2.1, Classical.byContradiction fun h6 => h3 (.inl ⟨h2.1, by omega⟩)⟩)
      · exact h2.2 (mem_filter.2 ⟨mem_univ _, h5.1, h5.2.1, h5.2.2, Classical.byContradiction fun h6 => h3 (.inr ⟨h2.1, by omega⟩)⟩)
    obtain ⟨a, ha, h5⟩ := h4
    refine le_trans ?_ (single_le_sum (f:=fun a => ind (v.1 = 1 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y) + ind (v.1 = 2 ∧ a ≤ v.2.val ∧ v.2.val < a + 3*Y))
      (fun _ _ => add_nonneg (ind_nonneg _) (ind_nonneg _)) ha)
    rcases h2 with h2 | h2
    · dsimp only; rw [ind_pos ⟨h2.1, h5⟩]; exact le_add_of_nonneg_right (ind_nonneg _)
    · dsimp only; rw [ind_pos (p:=v.1 = 2 ∧ _) ⟨h2.1, h5⟩]; exact le_add_of_nonneg_left (ind_nonneg _)
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_comm]
  refine add_le_add_left ((sum_le_card_nsmul _ _ (2*R) fun a _ => ?_).trans ?_) _
  · rw [sum_add_distrib]; linarith only [hW 1 a, hW 2 a]
  · rw [nsmul_eq_mul]
    have h2 : ((Ws m J J₀ n Y).card : ℝ) ≤ 2*n + 9 := by exact_mod_cast Ws_card
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq (by ring))

/-- The pieces carry at least the regular objects. -/
theorem full_ge (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hω : ∀ v, 0 ≤ ω v) (hYw : 2*w + 4 ≤ Y) (hYH : H < Y) :
    ∑ y ∈ R₁ m J J₀ n Y, (1 - q - ε - 2*H/m) * ω (1, y) + ∑ d ∈ R₂ m J J₀ n Y, (Pl m J q τ d.val - ε - D - 2*H/m - 1/L) * ω (2, d) ≤
      ∑ e' : Edg m L w Lf Bk, wtE (bulk lo e m J J₀ L w H q τ c D ε) h.hw e' * Om (bulk lo e m J J₀ L w H q τ c D ε) ω e' := by
  set S := bulk lo e m J J₀ L w H q τ c D ε with hSdef
  have hS := h.ok
  rw [← hSdef] at hS
  have hL : (0:ℝ) < L := by exact_mod_cast h.L0
  have hm0 : (0:ℝ) < m := by exact_mod_cast h.rt.mpos
  have hε : 0 ≤ 1 - ε := by linarith only [h.ε1]
  have hh : (0:ℝ) ≤ H / m := by positivity
  have hJm := h.rt.Jm
  have hW (o) : 0 < Wd S o := by
    have h1 := h.W1 o
    refine lt_of_le_of_ne (Wd_nonneg _) fun h2 => ?_
    have h3 : ((univ.filter fun l => lo l = o).card : ℝ) = 0 := h2.symm
    rw [h3, mul_zero] at h1
    exact absurd h1 (by norm_num)
  -- leaves near a regular point
  have hg {t t' : ℕ} (ht : t ≤ m) (hk : Rg J J₀ n Y (min t (m-t))) (h0 : J₀ + Y ≤ min t (m-t)) (h2 : 2 * min t (m-t) + 2*Y ≤ m) (h3 : t ≤ t') (h4 : t' ≤ t + H) :
      (1-ε) * (rte m J J₀ q τ c D t - H/m) ≤ S.g t' :=
    mul_le_mul_of_nonneg_left (le_sf fun h' hh' => rte_reg h.rt ht hk h0 h2 hYH (by omega) (by omega)) hε
  have h1 := leaf_low (hw:=h.hw) (Bk:=Bk) (L:=L) hS hω hW (A₁:=R₁ m J J₀ n Y) (A₂:=R₂ m J J₀ n Y) (β:=fun d => (1-ε) * (rte m J J₀ q τ c D d - H/m)) fun d hd e' he => by
    obtain ⟨r1, r2, r3, r4⟩ := (mem_filter.1 hd).2
    have hd' := Nat.lt_succ_iff.1 d.isLt
    exact ⟨by omega, hg hd' r1 r2 r3 (Nat.le_add_right _ _) (by omega)⟩
  have h2 := blk_low (hw:=h.hw) (Lf:=Lf) (Bk:=Bk) hS hω (A₁:=R₁ m J J₀ n Y) (A₂:=R₂ m J J₀ n Y) (β₁:=fun y => (1-ε) * rmp c D J₀ (min y.val (m-y)))
    (β₂:=fun d => (1-ε) * ((1 - 1/L) * rmp c D J₀ ((m-d)/2)))
    (h.B0.imp_right fun hc => by
      have h3 (k) : rmp c D J₀ k = 0 := by rw [rmp, hc, zero_mul]
      exact ⟨fun y => by dsimp only; rw [h3, mul_zero], fun d => by dsimp only; rw [h3, mul_zero, mul_zero]⟩)
    (fun y hy => by
      obtain ⟨r1, r2, r3⟩ := (mem_filter.1 hy).2
      refine ⟨by omega, by omega, fun s h3 h4 => ?_⟩
      have h5 : S.b s = (1-ε) * (rmp c D J₀ (s/2) / L) := if_pos (by omega)
      dsimp only
      rw [h5, ← r1.rmp h.rt (k':=s/2) (by omega) (by omega)]
      refine le_of_eq ?_
      field_simp)
    (fun d hd => by
      obtain ⟨r1, r2, r3, r4⟩ := (mem_filter.1 hd).2
      have hd' := Nat.lt_succ_iff.1 d.isLt
      have r5 := r1.jj
      refine ⟨by omega, fun s h3 h4 => ?_⟩
      have h5 : S.b s = (1-ε) * (rmp c D J₀ (s/2) / L) := if_pos (by omega)
      have h6 : rmp c D J₀ ((m-d)/2) = rmp c D J₀ (s/2) := by
        rcases le_total d.val (m-d) with h7 | h7
        · rw [rmp_top h.rt (by omega), rmp_top h.rt (by omega)]
        · rw [min_eq_right h7] at r1
          exact (r1.half h.rt (k':=s) (by omega) (by omega)).symm
      dsimp only
      rw [h5, h6, Nat.cast_sub h.L0, Nat.cast_one]
      refine le_of_eq ?_
      field_simp
      ring)
  rw [sum_edge]
  refine le_trans ?_ (add_le_add h1 h2)
  have h3 : ∑ y ∈ R₁ m J J₀ n Y, (1 - q - ε - 2*H/m) * ω (1, y) ≤ ∑ y ∈ R₁ m J J₀ n Y, (S.g y + S.g (m - y)) * ω (1, y) + ∑ y ∈ R₁ m J J₀ n Y, (1-ε) * rmp c D J₀ (min y.val (m-y)) * ω (1, y) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hω _)
    obtain ⟨r1, r2, r3⟩ := (mem_filter.1 hy).2
    have hy' := Nat.lt_succ_iff.1 y.isLt
    have g1 := hg hy' r1 r2 (by omega) le_rfl (Nat.le_add_right _ _)
    have h7 : min (m - y.val) (m - (m - y.val)) = min y.val (m - y) := by omega
    have g2 := hg (t:=m-y) (Nat.sub_le _ _) (by rwa [h7]) (by rwa [h7]) (by rw [h7]; omega) le_rfl (Nat.le_add_right _ _)
    have h8 := lab_eq h.rt hy' (by omega) (by omega)
    have h9 : 0 ≤ ε * (q + 2 * (H/m)) := mul_nonneg h.ε0 (by have := h.rt.q0; positivity)
    have h10 : 2*(H:ℝ)/m = 2 * (H/m) := by ring
    rw [h10]
    have h11 : (1-ε) * (rte m J J₀ q τ c D y - H/m) + (1-ε) * (rte m J J₀ q τ c D (m-y) - H/m) + (1-ε) * rmp c D J₀ (min y.val (m-y)) = (1-ε) * (1 - q - 2 * (H/m)) := by
      rw [← h8]; ring
    linarith only [g1, g2, h9, h11]
  have h4 : ∑ d ∈ R₂ m J J₀ n Y, (Pl m J q τ d.val - ε - D - 2*H/m - 1/L) * ω (2, d) ≤ 2 * ∑ d ∈ R₂ m J J₀ n Y, (1-ε) * (rte m J J₀ q τ c D d - H/m) * ω (2, d) +
      ∑ d ∈ R₂ m J J₀ n Y, (1-ε) * ((1 - 1/L) * rmp c D J₀ ((m-d)/2)) * ω (2, d) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hω _)
    obtain ⟨r1, r2, r3, r4⟩ := (mem_filter.1 hd).2
    have hd' := Nat.lt_succ_iff.1 d.isLt
    have h8 := len_ge h.rt hd' (by omega) (by omega) r4
    have h9 := Pl_le h.rt hd'
    have h10 : 2*(H:ℝ)/m = 2 * (H/m) := by ring
    rw [h10]
    have h12 : 0 ≤ 1/(L:ℝ) := by positivity
    have h13 : 1/L * rmp c D J₀ ((m-d)/2) ≤ 1/L := mul_le_of_le_one_right h12 ((rmp_le h.rt.c0 _).trans (c_le h.rt))
    have h14 := h.rt.D0
    have h11 : (1-ε) * (Pl m J q τ d.val - D - 2 * (H/m) - 1/L) ≤ (1-ε) * (2 * rte m J J₀ q τ c D d + rmp c D J₀ ((m-d)/2) - 2 * (H/m) - 1/L * rmp c D J₀ ((m-d)/2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h8, h13]) hε
    have h15 : 0 ≤ ε * (1 - Pl m J q τ d.val + D + 2 * (H/m) + 1/L) := mul_nonneg h.ε0 (by linarith only [h9, h14, hh, h12])
    linarith only [h11, h15]
  linarith only [h3, h4]

variable {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop} {X₀ : Finset (Nm m)}

/-- **Shortfall of the bulk.** -/
theorem bulk_unc (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hYw : 2*w + 4 ≤ Y) (hYH : H < Y)
    (p1 : ∀ y : Fin (m+1), 1 ≤ y.val → pr P sel (1, y) = q) (p2 : ∀ d : Fin (m+1), 1 ≤ d.val → pr P sel (2, d) = 1 - Pl m J q τ d.val) (p3 : ∀ v, 0 ≤ pr P sel v)
    (hω : ∀ v, 0 ≤ ω v) (hω0 : ∀ x, ω (0, x) = 0) (hB : ∀ v, ω v ≤ B) (hB0 : 0 ≤ B) (hM : ∑ v, ω v ≤ M) (hW : Wn ω Y R) (hC : Clr X₀ ω R E exc) (hYm : 4*Y ≤ m) :
    ∑ v, ω v * (1 - pr P sel v - ∑ e' : Edg m L w Lf Bk, gW (bulk lo e m J J₀ L w H q τ c D ε) X₀ h.hw e' * ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) X₀ e')) ≤
      (ε + D + 2*H/m + 1/L) * M + (∑ v, ω v * ind (Deep J Y v) + ∑ v, ω v * ind (Nr J₀ v)) + ((4*n + 18) * R + (8*R + 4*δ*E + 4*B) + (8*L*R + 8*L*(E/w) + 16*L^2*(M/w + B))) := by
  set S := bulk lo e m J J₀ L w H q τ c D ε with hSdef
  have hS := h.ok
  rw [← hSdef] at hS
  have hL : (0:ℝ) < L := by exact_mod_cast h.L0
  have hR : 0 ≤ R := (sum_nonneg fun v _ => mul_nonneg (hω v) (ind_nonneg _)).trans (hW 0 0)
  have hP (k) : rmp c D J₀ k ≤ 1 := (rmp_le h.rt.c0 k).trans (c_le h.rt)
  have hg (t) : S.g t ≤ 1 := (hS.gT t 0 (Nat.zero_le _)).trans (rte_le_one h.rt t)
  have w0 (e') := wtE_nonneg (hw:=h.hw) (Bk:=Bk) hS e'
  have hJ := h.rt.J0
  -- what the good pieces carry
  have h1 : ∑ v, ω v * ∑ e' : Edg m L w Lf Bk, gW S X₀ h.hw e' * ind (v ∈ gO S X₀ e') = ∑ e' : Edg m L w Lf Bk, wtE S h.hw e' * Om S ω e' - ∑ e' : Edg m L w Lf Bk, wtE S h.hw e' * (ind (¬ Gd S X₀ e') * Om S ω e') := by
    rw [← sum_sub_distrib]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e' _ => ?_
    unfold gW gO
    by_cases hG : Gd S X₀ e'
    · simp only [if_pos hG]
      rw [ind_neg (not_not.2 hG), zero_mul, mul_zero, sub_zero, ← Gd_sum hS hG ω, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    · simp only [if_neg hG]
      rw [ind_pos hG, one_mul, sub_self]
      exact sum_eq_zero fun v _ => by rw [zero_mul, mul_zero]
  have h2 : ∑ e' : Edg m L w Lf Bk, wtE S h.hw e' * (ind (¬ Gd S X₀ e') * Om S ω e') ≤ (8*R + 4*δ*E + 4*B) + (8*L*R + 8*L*(E/w) + 16*L^2*(M/w + B)) := by
    rw [sum_edge]
    exact add_le_add (leaf_loss hS hg h.e1 hω hB hB0 hR hC h.δ0 h.site) (blk_loss hS hP hω hB hB0 hR hM hC (by have := h.rt.Jm; omega))
  have h3 := full_ge h hω hYw hYH
  rw [← hSdef] at h3
  have h4 := irr_le (J:=J) (J₀:=J₀) (n:=n) hω hW (by omega)
  -- the demand
  have hK (F : Nm m → ℝ) (h0 : ∀ x, F (0, x) = 0) : ∑ v, F v = ∑ y, F (1, y) + ∑ d, F (2, d) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, sum_eq_zero fun x _ => h0 x, zero_add]
  have h5 : ∑ v, ω v * (1 - pr P sel v) ≤ ∑ y ∈ R₁ m J J₀ n Y, (1 - q) * ω (1, y) + ∑ d ∈ R₂ m J J₀ n Y, Pl m J q τ d.val * ω (2, d) +
      ∑ v, ω v * ind ((v.1 = 1 ∧ v.2 ∉ R₁ m J J₀ n Y) ∨ (v.1 = 2 ∧ v.2 ∉ R₂ m J J₀ n Y)) := by
    rw [hK _ fun x => by rw [hω0, zero_mul], hK _ fun x => by rw [hω0, zero_mul], add_add_add_comm]
    have h6 (i : Fin 3) (A : Finset (Fin (m+1))) (F : Fin (m+1) → ℝ) (G : Fin (m+1) → Prop) (hA : ∀ x ∈ A, 1 - pr P sel (i, x) = F x) (hG : ∀ x, x ∉ A → G x) :
        ∑ x, ω (i, x) * (1 - pr P sel (i, x)) ≤ ∑ x ∈ A, F x * ω (i, x) + ∑ x, ω (i, x) * ind (G x) := by
      rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ A)]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [show univ.filter (fun x => x ∈ A) = A by ext; simp]
        exact sum_congr rfl fun x hx => by rw [hA x hx, mul_comm]
      · refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_nonneg (hω _) (ind_nonneg _))
        rw [ind_pos (hG x (mem_filter.1 hx).2)]
        exact mul_le_mul_of_nonneg_left (by linarith only [p3 (i, x)]) (hω _)
    refine add_le_add (h6 1 _ _ _ (fun y hy => ?_) fun y hy => .inl ⟨rfl, hy⟩) (h6 2 _ _ _ (fun d hd => ?_) fun d hd => .inr ⟨rfl, hd⟩)
    · obtain ⟨_, r2, _⟩ := (mem_filter.1 hy).2
      rw [p1 y (by omega)]
    · obtain ⟨_, r2, _⟩ := (mem_filter.1 hd).2
      rw [p2 d (by omega)]; ring
  have h7 : ∑ y ∈ R₁ m J J₀ n Y, ω (1, y) + ∑ d ∈ R₂ m J J₀ n Y, ω (2, d) ≤ M := by
    refine le_trans ?_ hM
    rw [hK ω hω0]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hω _) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hω _)
  have h8 : 0 ≤ ε + D + 2*H/m + 1/L := by have := h.ε0; have := h.rt.D0; positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  have h10 : ∑ y ∈ R₁ m J J₀ n Y, (1 - q) * ω (1, y) ≤ ∑ y ∈ R₁ m J J₀ n Y, (1 - q - ε - 2*H/m) * ω (1, y) + (ε + D + 2*H/m + 1/L) * ∑ y ∈ R₁ m J J₀ n Y, ω (1, y) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← add_mul]
    have h11 : 0 ≤ 1/(L:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [h11, h.rt.D0]) (hω _)
  have h11 : ∑ d ∈ R₂ m J J₀ n Y, Pl m J q τ d.val * ω (2, d) = ∑ d ∈ R₂ m J J₀ n Y, (Pl m J q τ d.val - ε - D - 2*H/m - 1/L) * ω (2, d) + (ε + D + 2*H/m + 1/L) * ∑ d ∈ R₂ m J J₀ n Y, ω (2, d) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring
  have h12 : ∑ v, ω v * (1 - pr P sel v - ∑ e' : Edg m L w Lf Bk, gW S X₀ h.hw e' * ind (v ∈ gO S X₀ e')) =
      ∑ v, ω v * (1 - pr P sel v) - ∑ v, ω v * ∑ e' : Edg m L w Lf Bk, gW S X₀ h.hw e' * ind (v ∈ gO S X₀ e') := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [h12, h1]
  linarith only [h2, h3, h4, h5, h9, h10, h11]

end LargeTrees.Place.Med

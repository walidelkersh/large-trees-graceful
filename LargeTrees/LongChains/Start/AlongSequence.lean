import LargeTrees.LongChains.Constants.ScaleArithmetic
import LargeTrees.LongChains.Start.Direction
import LargeTrees.LongChains.Start.RoadToStart

/-!
# Classes 3/4: the start along a sequence, bounded degrees near the long chains (Younso, `bounded_degree_arbitrary_chains.tex` §2)

`Scaled`: the scale `D = 2W+1 ≈ ε A`. `start_bounded`: after passing to a subsequence, every small `ε` eventually admits a start of bounded size.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree Filter
open scoped Classical

/-- `D = 2W+1` lies between `εA/2` and `εA`, `8f ∣ W`, and `n = DQ + E` with `Q` even. -/
structure Scaled {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ) (ε : ℝ) (W Q : ℕ) (E : ℤ) : Prop where
  dvd : 8*f ∣ W
  up : (2*W+1 : ℝ) ≤ ε*meanLength G
  lo : ε*meanLength G ≤ 2*(2*W+1)
  order : (n:ℤ) = (2*W+1)*Q + E
  err : |E| ≤ 2*W+1
  par : Q % 2 = 0

theorem scaled_of {n : ℕ} (G : SimpleGraph (Fin n)) {f : ℕ} (hf : 0 < f) {ε : ℝ} (h : 16*f + 1 ≤ ε*meanLength G) : ∃ W Q E, Scaled G f ε W Q E := by
  obtain ⟨y, hy⟩ : ∃ y, y = ε*meanLength G := ⟨_, rfl⟩
  rw [← hy] at h
  have hf' : (0:ℝ) < 16*f := by positivity
  have h1 := Nat.floor_le (a := (y-1)/(16*f)) (div_nonneg (by linarith) hf'.le)
  have h2 := Nat.lt_floor_add_one ((y-1)/(16*f))
  have h3 : 1 ≤ ⌊(y-1)/(16*f)⌋₊ := (Nat.one_le_floor_iff _).2 ((one_le_div hf').2 (by linarith))
  rw [le_div_iff₀ hf'] at h1
  rw [div_lt_iff₀ hf'] at h2
  have h3' : (1:ℝ) ≤ ⌊(y-1)/(16*f)⌋₊ := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_right h3' hf'.le
  obtain ⟨Q, E, e1, e2, e3⟩ := scale_even n (8*f*⌊(y-1)/(16*f)⌋₊)
  exact ⟨_, Q, E, dvd_mul_right _ _, by rw [← hy]; push_cast; linarith, by rw [← hy]; push_cast; linarith, e1, e2, e3⟩

theorem cop_of {g d W : ℕ} (h2 : g ≠ 2) (hd : g ≤ d) (hW : 8*d.factorial ∣ W) : IsCoprime ((g:ℤ) - 2) ((2*W+1 : ℕ) : ℤ) := by
  have h1 : ((g:ℤ) - 2) ∣ W := by
    rcases Nat.lt_or_ge g 2 with h | h
    · have h3 : ((8:ℕ):ℤ) ∣ W := Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).trans hW)
      refine dvd_trans ?_ h3
      interval_cases g <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g-2, by omega⟩
      have h3 : k ∣ W := (Nat.dvd_factorial (by omega) (by omega)).trans ((dvd_mul_left _ _).trans hW)
      have h4 := Int.natCast_dvd_natCast.2 h3
      push_cast; simpa using h4
  obtain ⟨q, hq⟩ := h1
  exact ⟨-2*q, 1, by push_cast; rw [hq]; ring⟩

theorem StartOK.mono {n : ℕ} {G : SimpleGraph (Fin n)} {r d X X' N₁ L₁ Q : ℕ} {W e b : ℤ} (hX : X' ≤ X) : StartOK G r d X N₁ L₁ Q W e b → StartOK G r d X' N₁ L₁ Q W e b := by
  rintro ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5⟩; exact ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, hX.trans h4, h5⟩

/-- Many inner ranks: `Q` tends to infinity. -/
theorem Scaled.q_large {n : ℕ} {G : SimpleGraph (Fin n)} {f : ℕ} {ε : ℝ} {W Q : ℕ} {E : ℤ} (h : Scaled G f ε W Q E) (hε : 0 < ε) (hm : 0 < m G) {K : ℕ} (hK : ε*(K+1) ≤ m G) : K ≤ Q := by
  have hm' : (0:ℝ) < m G := by exact_mod_cast hm
  have h1 : meanLength G*m G = n - 1 := by rw [meanLength, div_mul_cancel₀ _ hm'.ne']
  have h2 : (n:ℤ) ≤ (2*W+1)*(Q+1) := by rw [h.order]; have := (abs_le.1 h.err).2; linarith
  have h2' : (n:ℝ) ≤ (2*W+1)*(Q+1) := by exact_mod_cast h2
  have hD : (0:ℝ) < 2*W+1 := by positivity
  have h3 : (2*W+1 : ℝ)*(ε*(K+1)) ≤ (ε*meanLength G)*m G := mul_le_mul h.up hK (by positivity) (hD.le.trans h.up)
  have h4 : ε*((2*W+1 : ℝ)*(K+1)) < ε*((2*W+1)*(Q+1)) := by
    calc ε*((2*W+1 : ℝ)*(K+1)) = (2*W+1 : ℝ)*(ε*(K+1)) := by ring
      _ ≤ (ε*meanLength G)*m G := h3
      _ = ε*(n-1) := by rw [mul_assoc, h1]
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hε
  have h5 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h4 hε.le) hD.le
  have h6 : K + 1 < Q + 1 := by exact_mod_cast h5
  omega

/-- Degrees within skeleton distance `t` of the end of any chain of at least mean length are at most `d`. -/
def NearDeg {n : ℕ} (G : SimpleGraph (Fin n)) (t d : ℕ) : Prop := ∀ z (R : Prune.Rooted G z), z ∈ skel G → ∀ v ∈ skel G, v ≠ z → n - 1 ≤ upLen R (skel G) v*m G → ∀ x ∈ ball G t {v}, G.degree x ≤ d

/-- The road of a tree. -/
theorem road_exists {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) {d t : ℕ} (hd : NearDeg G (t+2) d) (hd2 : 2 ≤ d) (hm : 2*(1+d)^t ≤ m G) (hn : 2 ≤ n) :
    ∃ P s, Road G P s t d ∧ meanLength G ≤ (s 1 : ℝ) - s 0 ∧ ∀ i, 1 ≤ i → i ≤ t → (s (i+1) : ℝ) - s i ≤ 4*(1+d)^t*meanLength G := by
  obtain ⟨z, hz, R, w, -, h1, h2, h3⟩ := start_path hG hd hd2 hm hn
  have hm0 : 0 < m G := lt_of_lt_of_le (by positivity) hm
  have hm' : (0:ℝ) < m G := by exact_mod_cast hm0
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine ⟨_, _, road_of R hz h2, ?_, fun i i1 i2 => ?_⟩
  · beta_reduce
    rw [sum_range_one, sum_range_zero, Nat.cast_zero, sub_zero, meanLength, div_le_iff₀ hm', ← hn1]; exact_mod_cast h1
  · rw [sum_range_succ, Nat.cast_add, add_sub_cancel_left, meanLength, ← mul_div_assoc, le_div_iff₀ hm', ← hn1]; exact_mod_cast h3 i i1 i2

set_option maxHeartbeats 1000000 in
/-- **Start, bounded degrees.** -/
theorem start_bounded {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) {r d : ℕ} (X K₁ : ℕ) (hd2 : 2 ≤ d) (hdeg : ∀ j, NearDeg (S.G j) (2*r+4) d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ N₁ : ℕ, ∀ᶠ j in atTop, ∀ W Q E, Scaled (S.G (φ j)) d.factorial ε W Q E →
      StartOK (S.G (φ j)) r d X N₁ (K₁*(2*W+1)) Q W 18 0 := by
  -- a tail of the sequence where the road exists
  have hev : ∀ᶠ j in atTop, 2*(1+d)^(2*r+2) ≤ m (S.G j) ∧ 1 ≤ meanLength (S.G j) := (hg.1.eventually_ge_atTop _).and (hg.2.eventually_ge_atTop _)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  have hA1 : ∀ j, 1 ≤ meanLength (S.G (j+j₀)) := fun j => (hj₀ _ (by omega)).2
  have hroad : ∀ j, ∃ P s, Road (S.G (j+j₀)) P s (2*r+2) d ∧ meanLength (S.G (j+j₀)) ≤ (s 1 : ℝ) - s 0 ∧ ∀ i, 1 ≤ i → i ≤ 2*r+2 → (s (i+1) : ℝ) - s i ≤ 4*(1+d)^(2*r+2)*meanLength (S.G (j+j₀)) := fun j => by
    refine road_exists (hT _) (hdeg _) hd2 (hj₀ _ (by omega)).1 ?_
    by_contra hc
    have h1 := hA1 j
    have h2 : (S.N (j+j₀) : ℝ) ≤ 1 := by exact_mod_cast (show S.N (j+j₀) ≤ 1 by omega)
    have h3 : meanLength (S.G (j+j₀)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  choose P s hR hs1 hs2 using hroad
  obtain ⟨Al, hAl⟩ : ∃ Al : ℕ → ℝ, Al = fun j => meanLength (S.G (j+j₀)) := ⟨_, rfl⟩
  have hAl1 : ∀ j, 1 ≤ Al j := fun j => by rw [hAl]; exact hA1 j
  have hAl0 : ∀ j, 0 < Al j := fun j => by have := hAl1 j; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℝ, a = fun j i => ((s j (i+1) : ℝ) - s j i)/Al j := ⟨_, rfl⟩
  have ha' : ∀ j i, (s j (i+1) : ℝ) - s j i = a j i*Al j := fun j i => by rw [ha]; exact (div_mul_cancel₀ _ (hAl0 j).ne').symm
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℝ, Zr = 4*(1+d)^(2*r+2) := ⟨_, rfl⟩
  have hZr0 : 0 ≤ Zr := by rw [hZr]; positivity
  have h0 : ∀ j, 1 ≤ a j 0 := fun j => by rw [ha]; exact (one_le_div (hAl0 j)).2 (by rw [hAl]; exact hs1 j)
  have hZ : ∀ j i, 1 ≤ i → i ≤ 2*r+1 → a j i ≤ Zr := fun j i i1 i2 => by rw [ha]; exact (div_le_iff₀ (hAl0 j)).2 (by rw [hAl, hZr]; exact hs2 j i i1 (by omega))
  -- constants
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = 7*(6*Kc (d+1)) + 6*(X + 4*Kb (2*r+2) + 3) + 7 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 7*(6*Kc (d+r+3)) + 6*(X + 2*Kb 0 + 3) + 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (κ + 6 + 12*(r+1))*(2*(r+1)+3) + 2 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨φ, hφ, M, ε₀, hε₀, hmain⟩ := scale_choice hZr0 h0 hZ (C₂ := ((20*N₀+40+K₁ : ℕ) : ℝ)) (C₃ := 2*C + 2 + K₁) (δ := 1/(2*((2*r+2 : ℕ):ℝ))) (by positivity) (by positivity) (by positivity)
  refine ⟨fun j => φ j + j₀, fun i j hij => Nat.add_lt_add_right (hφ hij) _, ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℕ, U₁ = ⌈2*(M + (2*r+1)*Zr)/ε⌉₊ := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℕ, U₂ = ⌈C*(M/ε+1)^2⌉₊ := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = (11*N₀ + U₁ + d + (2*r+2) + 20) + (2*U₂ + d + r + 8) := ⟨_, rfl⟩
  have hφT : Tendsto (fun j => φ j + j₀) atTop atTop := (tendsto_add_atTop_nat j₀).comp hφ.tendsto_atTop
  have hm1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hg.1.comp hφT)
  have hA2 := hg.2.comp hφT
  refine ⟨N₁, ?_⟩
  filter_upwards [hmain ε hε hεε, hm1.eventually_ge_atTop (ε*((2*N₁ : ℕ)+1)), hA2.eventually_ge_atTop (2*(2*(36+d+4)+1)/ε)] with j h1 h2 h3 W Q E hSc
  have h2 : ε*((2*N₁ : ℕ)+1) ≤ m (S.G (φ j+j₀)) := h2
  have h3 : 2*(2*(36+d+4)+1)/ε ≤ meanLength (S.G (φ j+j₀)) := h3
  have hm0 : 0 < m (S.G (φ j+j₀)) := lt_of_lt_of_le (by positivity) (hj₀ (φ j+j₀) (by omega)).1
  have hNQ := hSc.q_large hε hm0 h2
  have hAe : meanLength (S.G (φ j+j₀)) = Al (φ j) := by rw [hAl]
  have hup := hSc.up; have hlo := hSc.lo
  rw [hAe] at hup hlo h3
  have hWd : 36 + d + 4 ≤ W := by
    rw [div_le_iff₀ hε] at h3
    have h4 : ((36+d+4 : ℕ):ℝ) ≤ W := by push_cast; linarith
    exact_mod_cast h4
  obtain ⟨D, hD⟩ : ∃ D, D = 2*W+1 := ⟨_, rfl⟩
  have hD' : (D:ℝ) = 2*W+1 := by rw [hD]; push_cast; ring
  have hDz : (D:ℤ) = 2*(W:ℤ)+1 := by rw [hD]; push_cast; ring
  rw [← hD'] at hup hlo
  have hDp : (0:ℝ) < D := by rw [hD']; positivity
  have hdm := fun i => ha' (φ j) i
  have hs0 := (hR (φ j)).s0
  have hmo := (hR (φ j)).mono
  have hcop : ∀ v, (S.G (φ j+j₀)).degree v ≠ 2 → (S.G (φ j+j₀)).degree v ≤ d → IsCoprime (((S.G (φ j+j₀)).degree v:ℤ) - 2) D := fun v v1 v2 => hD ▸ cop_of v1 v2 hSc.dvd
  have hord : ((S.N (φ j+j₀) : ℕ):ℤ) = D*Q + E := by rw [hDz]; exact hSc.order
  have hAp := hAl0 (φ j)
  -- a length bound by a multiple of `A` is a bound by a multiple of `D`
  have conv2 : ∀ y : ℝ, 0 ≤ y → y*Al (φ j) ≤ 2*y/ε*D := fun y hy => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    calc y*Al (φ j)*ε = y*(ε*Al (φ j)) := by ring
      _ ≤ y*(2*D) := mul_le_mul_of_nonneg_left hlo hy
      _ = _ := by ring
  rw [← hD]
  rcases h1 with ⟨J, J1, J2, b1, b2, b3, b4⟩ | ⟨i₀, i1, b, b0, b1, b2, b3⟩
  · -- forward
    have long : ∀ i, ((20*N₀+40+K₁ : ℕ):ℝ)*ε ≤ a (φ j) i → s (φ j) i ≤ s (φ j) (i+1) → s (φ j) i + (20*N₀+40+K₁)*D ≤ s (φ j) (i+1) := fun i hi _ => by
      have h4 : ((20*N₀+40+K₁ : ℕ):ℝ)*D ≤ a (φ j) i*Al (φ j) := by
        calc ((20*N₀+40+K₁ : ℕ):ℝ)*D ≤ ((20*N₀+40+K₁ : ℕ):ℝ)*(ε*Al (φ j)) := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg _)
          _ = (((20*N₀+40+K₁ : ℕ):ℝ)*ε)*Al (φ j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hi hAp.le
      rw [← hdm i] at h4
      have h5 : ((s (φ j) i + (20*N₀+40+K₁)*D : ℕ):ℝ) ≤ s (φ j) (i+1) := by push_cast at h4 ⊢; linarith
      exact_mod_cast h5
    have hK : (20*N₀+40+K₁)*D = (20*N₀+40)*D + K₁*D := by ring
    have hM0 : 0 ≤ M := by have := h0 (φ j); linarith
    have hsum : ∀ i ≤ J, (s (φ j) i : ℝ) ≤ (M + i*Zr)*Al (φ j) := fun i => by
      induction i with
      | zero => intro _; rw [hs0]; push_cast; positivity
      | succ i ih =>
        intro hi
        have h4 := hdm i
        rcases Nat.eq_zero_or_pos i with rfl | h5
        · rw [hs0] at h4
          have h6 := mul_le_mul_of_nonneg_right b1 hAp.le
          have h7 : 0 ≤ Zr*Al (φ j) := by positivity
          push_cast at h4 ⊢; rw [zero_add] at *; linarith
        · have h6 := mul_le_mul_of_nonneg_right (hZ (φ j) i h5 (by omega)) hAp.le
          have h7 := ih (by omega)
          push_cast; linarith
    have hsJ : s (φ j) J/D ≤ U₁ := by
      refine Nat.div_le_of_le_mul ?_
      have hJr : (J:ℝ) ≤ 2*r+1 := by exact_mod_cast J2
      have h4 : (s (φ j) J : ℝ) ≤ D*U₁ := by
        calc (s (φ j) J : ℝ) ≤ (M + J*Zr)*Al (φ j) := hsum J le_rfl
          _ ≤ (M + (2*r+1)*Zr)*Al (φ j) := mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_right hJr hZr0; linarith) hAp.le
          _ ≤ 2*(M + (2*r+1)*Zr)/ε*D := conv2 _ (by positivity)
          _ ≤ U₁*D := mul_le_mul_of_nonneg_right (hU₁ ▸ Nat.le_ceil _) hDp.le
          _ = _ := mul_comm _ _
      exact_mod_cast h4
    have hst := (hR (φ j)).forward (hT _) hd2 (D := D) (Q := Q) (W := W) (e := 18) (b := 0) (E := E) hDz (by norm_num) le_rfl (by omega) hord hSc.err (by omega) hcop
      (X := X + 4*Kb (2*r+2) + 3) (N₀ := N₀) (L₁ := K₁*D) (J := J) (N₁ := N₁) (by omega) (by omega) (by rw [hN₀]) (by omega) (by omega)
      (by have := long 0 b2 (hmo 0 (by omega)).le; rw [hs0, hK] at this; have h0' : s (φ j) (0+1) = s (φ j) 1 := rfl
          omega) (by have := long J b3 (hmo J (by omega)).le; rw [hK] at this; exact this) (fun i i1 i2 => by
        rcases b4 i i1 i2 with h4 | h4
        · left
          have h5 : (s (φ j) (i+1) : ℝ) - s (φ j) i ≤ D/((2*r+2 : ℕ):ℝ) := by
            rw [hdm i]
            calc a (φ j) i*Al (φ j) ≤ (1/(2*((2*r+2 : ℕ):ℝ))*ε)*Al (φ j) := mul_le_mul_of_nonneg_right h4 hAp.le
              _ = 1/(2*((2*r+2 : ℕ):ℝ))*(ε*Al (φ j)) := by ring
              _ ≤ 1/(2*((2*r+2 : ℕ):ℝ))*(2*D) := mul_le_mul_of_nonneg_left hlo (by positivity)
              _ = _ := by field_simp; ring
          rw [le_div_iff₀ (by positivity)] at h5
          have h6 : (((2*r+2)*(s (φ j) (i+1) - s (φ j) i) : ℕ):ℝ) ≤ D := by
            rw [Nat.cast_mul, Nat.cast_sub (hmo i (by omega)).le, mul_comm]; exact h5
          exact_mod_cast h6
        · right
          have := long i h4 (hmo i (by omega)).le
          rw [hK] at this; omega) (by rw [hN₁]; omega) hNQ
    obtain ⟨N, q, l, A, g, EA, a₀, c1, c2, c3, c4, c5, c6, c7, ⟨B, c8, c9, c10⟩, c11⟩ := hst
    exact ⟨N, q, l, A, g, EA, a₀, c1, c2, c3, by omega, c5, c6, c7, ⟨B, c8, by omega, c10⟩, c11⟩
  · -- backward
    obtain ⟨Bm, hBm⟩ : ∃ Bm : ℕ, Bm = ⌈2*((r+1)*b)/ε⌉₊ := ⟨_, rfl⟩
    have hBm1 : 2*((r+1)*b)/ε ≤ Bm := hBm ▸ Nat.le_ceil _
    have hBm2 : (Bm:ℝ) < 2*((r+1)*b)/ε + 1 := hBm ▸ Nat.ceil_lt_add_one (by positivity)
    obtain ⟨y, hy⟩ : ∃ y, y = b/ε := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hBy : 2*((r+1)*b)/ε = 2*(r+1)*y := by rw [hy]; ring
    rw [hBy] at hBm1 hBm2
    obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = (κ + 6*Bm)*(Bm+2) + 2 := ⟨_, rfl⟩
    have hN₂C : (N₂:ℝ) ≤ C*(y+1)^2 := by
      have g1 : (κ:ℝ) + 6*Bm ≤ (κ + 6 + 12*(r+1))*(y+1) := by
        have : 0 ≤ ((κ:ℝ) + 6)*y := by positivity
        have : 0 ≤ 12*((r:ℝ)+1) := by positivity
        linarith
      have g2 : (Bm:ℝ) + 2 ≤ (2*(r+1)+3)*(y+1) := by
        have : 0 ≤ 2*((r:ℝ)+1) := by positivity
        linarith
      have g3 := mul_le_mul g1 g2 (by positivity) (by positivity)
      have g4 : (1:ℝ) ≤ (y+1)^2 := one_le_pow₀ (by linarith)
      rw [hN₂, hC]; push_cast
      calc ((κ:ℝ) + 6*Bm)*(Bm+2) + 2 ≤ (κ + 6 + 12*(r+1))*(y+1)*((2*(r+1)+3)*(y+1)) + 2*(y+1)^2 := by linarith
        _ = _ := by ring
    have hN₂U : N₂ ≤ U₂ := by
      have g1 : y ≤ M/ε := by rw [hy]; exact div_le_div_of_nonneg_right b1 hε.le
      have g2 : C*(y+1)^2 ≤ C*(M/ε+1)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC0.le
      have g3 : (N₂:ℝ) ≤ U₂ := (hN₂C.trans g2).trans (hU₂ ▸ Nat.le_ceil _)
      exact_mod_cast g3
    have hlong : s (φ j) i₀ + ((2*N₂+2)*D + K₁*D) ≤ s (φ j) (i₀+1) := by
      have g1 : (2*C+2+K₁)*(b+ε)^2/ε = ((2*C+2+K₁)*(y+1)^2)*ε := by rw [hy]; field_simp; ring
      rw [g1] at b3
      have g4 : (1:ℝ) ≤ (y+1)^2 := one_le_pow₀ (by linarith)
      have g5 : ((2*N₂+2+K₁ : ℕ):ℝ) ≤ (2*C+2+K₁)*(y+1)^2 := by
        have : ((2:ℝ)+K₁)*1 ≤ (2+K₁)*(y+1)^2 := mul_le_mul_of_nonneg_left g4 (by positivity)
        push_cast; linarith
      have g6 : ((2*N₂+2+K₁ : ℕ):ℝ)*D ≤ a (φ j) i₀*Al (φ j) := by
        calc ((2*N₂+2+K₁ : ℕ):ℝ)*D ≤ ((2*C+2+K₁)*(y+1)^2)*(ε*Al (φ j)) := mul_le_mul g5 hup hDp.le (by positivity)
          _ = (((2*C+2+K₁)*(y+1)^2)*ε)*Al (φ j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right b3 hAp.le
      rw [← hdm i₀] at g6
      have g7 : ((s (φ j) i₀ + ((2*N₂+2)*D + K₁*D) : ℕ):ℝ) ≤ s (φ j) (i₀+1) := by push_cast at g6 ⊢; linarith
      exact_mod_cast g7
    have hshort : s (φ j) (i₀+r+2) - s (φ j) (i₀+1) ≤ Bm*D := by
      have g1 : ∀ k ≤ r+1, (s (φ j) (i₀+1+k) : ℝ) ≤ s (φ j) (i₀+1) + k*b*Al (φ j) := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have g2 := ih (by omega)
          have g3 := hdm (i₀+1+k)
          have g4 := mul_le_mul_of_nonneg_right (b2 (i₀+1+k) (by omega) (by omega)) hAp.le
          rw [show i₀+1+(k+1) = i₀+1+k+1 by ring]; push_cast; linarith
      have g2 := g1 (r+1) le_rfl
      have g3 := conv2 ((r+1)*b) (by positivity)
      rw [hBy] at g3
      have g4 : 2*((r:ℝ)+1)*y*D ≤ Bm*D := mul_le_mul_of_nonneg_right hBm1 hDp.le
      have g5 : (s (φ j) (i₀+r+2) : ℝ) ≤ ((Bm*D + s (φ j) (i₀+1) : ℕ):ℝ) := by
        rw [show i₀+r+2 = i₀+1+(r+1) by ring]; push_cast at g2 ⊢; linarith
      have g6 : s (φ j) (i₀+r+2) ≤ Bm*D + s (φ j) (i₀+1) := by exact_mod_cast g5
      omega
    exact StartOK.mono (show X ≤ X + 2*Kb 0 + 3 + Bm by omega) ((hR (φ j)).backward (hT _) hd2 (D := D) (Q := Q) (W := W) (e := 18) (b := 0) (E := E) hDz (by norm_num) le_rfl (by omega) hord hSc.err (by omega) hcop
      (X := X + 2*Kb 0 + 3 + Bm) (N₀ := N₂) (L₁ := K₁*D) (i₀ := i₀) (r := r) (Bm := Bm) (N₁ := N₁) (by omega) hshort (by omega) (by omega)
      (by rw [hN₂, hκ]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hlong (by rw [hN₁]; omega) hNQ)

end LargeTrees.LongChains

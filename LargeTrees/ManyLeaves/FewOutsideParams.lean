import LargeTrees.ManyLeaves.FewOutside
import LargeTrees.ManyLeaves.Reserve

/-!
# Parameters for trees whose leaves are nearly all at one vertex

`graceful_of_few_outside`: for every `α > 0` there is `η > 0` such that every large tree on `n` vertices
with `αn` leaves at one vertex and at most `ηn` other leaves is graceful.
-/

open Finset RandomTree

namespace LargeTrees.ManyLeaves

open Anchor

theorem exists_large (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ n ≥ k, a ≤ ε * (n : ℝ) :=
  ⟨⌈a / ε⌉₊, fun n hn => by
    have h : a / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rwa [div_le_iff₀' hε] at h⟩

/-- A fixed odd modulus with a reserve, larger than `1 / δ`. -/
theorem exists_modulus {δ : ℝ} (hδ : 0 < δ) : ∃ L m : ℕ, L = 2 ^ m - 1 ∧ 1 ≤ m ∧ 1 ≤ δ * (L : ℝ) ∧
    ∃ R : Finset (ZMod L), 0 ∉ R ∧ (∀ x ∈ R, 2 * x ∈ R) ∧ (∀ x ∈ R, -x ∈ R) ∧
      (R.card : ℝ) ≤ δ * L ∧ ∀ V S : ZMod L, ∃ Y : ZMod L,
        Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R := by
  obtain ⟨m₀, hm₀⟩ := exists_reserve δ hδ
  obtain ⟨k, hk⟩ := exists_large 1 hδ
  refine ⟨2 ^ (m₀ + k + 1) - 1, m₀ + k + 1, rfl, by omega, hk _ ?_, hm₀ _ (by omega)⟩
  have := Nat.lt_two_pow_self (n := m₀ + k + 1)
  omega

/-- All that is needed about the anchor's constants, with the literals hidden: arithmetic tactics
overflow the stack when they unfold them. -/
theorem exists_const : ∃ κ : ℝ, 0 < κ ∧
    (∀ c n : ℕ, ¬ Cst * c < n → (n : ℝ) ≤ 16388 * κ * c) ∧
    (∀ (s : ℕ) (F : ℤ), κ * (3 * s + 1) < F + 1 → kap * (3 * (s : ℤ) + 1) ≤ F) ∧
    ∀ (s : ℕ) (F : ℤ), κ * (3 * s + 1) < F + 1 → 3 ^ 21 * (4 * (s : ℤ) + 8) + s ≤ F := by
  have key : ∀ (s : ℕ) (F : ℤ), (2 ^ 31 * 3 ^ 21 : ℝ) * (3 * s + 1) < F + 1 →
      (2 ^ 31 * 3 ^ 21 : ℤ) * (3 * (s : ℤ) + 1) ≤ F := fun s F h =>
    Int.lt_add_one_iff.1 (by exact_mod_cast h)
  refine ⟨2 ^ 31 * 3 ^ 21, by positivity, fun c n h => ?_, fun s F h => key s F h, fun s F h => ?_⟩
  · have h1 : n ≤ 16388 * (2 ^ 31 * 3 ^ 21) * c := not_lt.1 h
    exact_mod_cast h1
  · have h1 := key s F h
    have h0 : (0 : ℤ) ≤ s := by positivity
    linarith only [h0, h1]
/-- The largest odd multiple of `H` with `(w + 9) M ≤ x`, up to `2H`. -/
theorem exists_odd_multiple {H : ℕ} (hH : 0 < H) {W x : ℝ} (hW : 0 < W) (hx : 2 * (W * H) ≤ x) :
    ∃ j : ℕ, Odd j ∧ W * (H * j) ≤ x ∧ x - 2 * (W * H) ≤ W * (H * j) := by
  have hWH : 0 < W * H := by positivity
  have h2 : 2 ≤ ⌊x / (W * H)⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hWH]; exact_mod_cast hx)
  have h3 := Nat.floor_le (div_nonneg (by linarith) hWH.le : 0 ≤ x / (W * H))
  have h4 := (Nat.lt_floor_add_one (x / (W * H))).le
  rw [le_div_iff₀ hWH] at h3
  rw [div_le_iff₀ hWH] at h4
  set t := ⌊x / (W * H)⌋₊
  obtain ⟨j, hj, h5, h6⟩ : ∃ j, Odd j ∧ j ≤ t ∧ t ≤ j + 1 :=
    ⟨2 * ((t - 1) / 2) + 1, ⟨_, rfl⟩, by omega, by omega⟩
  have h5' : (j : ℝ) ≤ t := by exact_mod_cast h5
  have h6' : (t : ℝ) ≤ j + 1 := by exact_mod_cast h6
  exact ⟨j, hj, by nlinarith, by nlinarith⟩

open scoped Classical in
set_option maxHeartbeats 1000000 in
theorem graceful_of_few_outside {α : ℝ} (hα : 0 < α) : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ (z : Fin n) (E : Finset (Fin n)),
      (∀ v ∈ E, G.Adj z v ∧ G.degree v = 1) → α * n ≤ E.card →
      (leafCount G : ℝ) ≤ E.card + η * n → Graceful G := by
  obtain ⟨δ, hδ0, hδ1, hδα⟩ : ∃ δ : ℝ, 0 < δ ∧ 16 * δ ≤ 1 ∧ 16 * δ ≤ α :=
    ⟨min α 1 / 16, div_pos (lt_min hα one_pos) (by norm_num), by linarith [min_le_right α 1],
      by linarith [min_le_left α 1]⟩
  obtain ⟨L, m, hLm, hm1, hLδ, R, h0R, hR2, hRn, hRc, hR⟩ := exists_modulus hδ0
  have hL1 : (1 : ℝ) ≤ L := by nlinarith
  have hL0 : 0 < L := by exact_mod_cast (zero_lt_one.trans_le hL1)
  obtain ⟨κ, hκ0, hCst, hkap, hkap'⟩ := exists_const
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = δ / (24000 * L * κ) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ' : σ * (24000 * L * κ) = δ := by rw [hσ]; field_simp
  -- the number of layers
  obtain ⟨u₁, hu₁⟩ := exists_large (3200 * L) hδ0
  obtain ⟨u₂, hu₂⟩ := exists_large 96 hσ0
  obtain ⟨u, hu3, hu1, hu2⟩ : ∃ u : ℕ, 3 ≤ u ∧ 3200 * (L : ℝ) ≤ δ * u ∧ 96 ≤ σ * (u : ℝ) :=
    ⟨u₁ + u₂ + 3, by omega, hu₁ _ (by omega), hu₂ _ (by omega)⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * u := ⟨_, rfl⟩
  have hwR : (w : ℝ) = 2 * u := by exact_mod_cast hw
  have hu3' : (3 : ℝ) ≤ u := by exact_mod_cast hu3
  obtain ⟨e, he⟩ : ∃ e, e = m * u := ⟨_, rfl⟩
  have heu : u ≤ e := by rw [he]; exact Nat.le_mul_of_pos_left u hm1
  have heu' : (u : ℝ) ≤ e := by exact_mod_cast heu
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (2 * e) - 1 := ⟨_, rfl⟩
  have hH1 : H + 1 = 2 ^ (2 * e) := by rw [hH]; exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hHe : (e : ℝ) * e ≤ H := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul h1 h1
    rw [← pow_add, ← two_mul, ← hH1] at h2
    have h3 : e * e ≤ H := by nlinarith
    exact_mod_cast h3
  have hH0 : 0 < H := by
    have h1 : 1 < 2 ^ (2 * e) := Nat.one_lt_two_pow (by omega)
    omega
  have hHodd : Odd H := by
    have h1 : Even (H + 1) := by rw [hH1]; exact (even_two).pow_of_ne_zero (by omega)
    exact (Nat.even_add_one.1 h1 |> Nat.not_even_iff_odd.1)
  have hLH : L ∣ H := by
    have h1 := nat_sub_dvd_pow_sub_pow (2 ^ m) 1 (2 * u)
    rw [one_pow, ← pow_mul, show m * (2 * u) = 2 * e by rw [he]; ring, ← hH, ← hLm] at h1
    exact h1
  have hpH : (2 : ZMod H) ^ (2 * e) = 1 := by
    have h1 : ((H + 1 : ℕ) : ZMod H) = ((2 ^ (2 * e) : ℕ) : ZMod H) := by rw [hH1]
    push_cast at h1
    rw [← h1, ZMod.natCast_self, zero_add]
  have hη : 0 < σ / (32 * (2 * w + 50)) := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_large (8 * (2 * w + 51)) hσ0
  obtain ⟨n₂, hn₂⟩ := exists_large (8000 * L * (κ + 1)) hδ0
  obtain ⟨n₃, hn₃⟩ := exists_large (64 * ((w + 9) * H)) hδ0
  refine ⟨σ / (32 * (2 * w + 50)), hη, n₁ + n₂ + n₃ + 1, fun n hn G ht z E hE hEα hD => ?_⟩
  have b₁ := hn₁ n (by omega)
  have b₂ := hn₂ n (by omega)
  have b₃ := hn₃ n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hEn : E.card ≤ n := by simpa using card_le_univ E
  by_cases hbig : Cst * (n - E.card) < n
  · exact graceful_of_big_pile ht z E hE hbig
  obtain ⟨c, hc⟩ : ∃ c, c = n - E.card := ⟨_, rfl⟩
  have hcR : (c : ℝ) = n - E.card := by rw [hc, Nat.cast_sub hEn]
  have hcn : (c : ℝ) ≤ (1 - 16 * δ) * n := by nlinarith
  have hnc : (n : ℝ) ≤ 16388 * κ * c := hCst c n (by rw [hc]; exact hbig)
  clear hbig
  obtain ⟨D, hDd⟩ : ∃ D, D = leafCount G - E.card := ⟨_, rfl⟩
  have hDR : (D : ℝ) * (32 * (2 * w + 50)) ≤ σ * n := by
    have h1 : (D : ℝ) ≤ σ / (32 * (2 * w + 50)) * n := by
      rcases le_total (leafCount G) E.card with h | h
      · rw [hDd, Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
      · rw [hDd, Nat.cast_sub h]; linarith
    calc (D : ℝ) * (32 * (2 * w + 50)) ≤ σ / (32 * (2 * w + 50)) * n * (32 * (2 * w + 50)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = σ * n := by field_simp
  -- the modulus
  have hw9 : (0 : ℝ) < w + 9 := by positivity
  obtain ⟨j, hj, hj1, hj2⟩ := exists_odd_multiple hH0 hw9 (x := (1 - δ) * n) (by nlinarith)
  obtain ⟨M, hM⟩ : ∃ M, M = H * j := ⟨_, rfl⟩
  have hMR : (M : ℝ) = H * j := by exact_mod_cast hM
  rw [← hMR] at hj1 hj2
  have hj0 : 0 < j := hj.pos
  have hMH : M / H = j := by rw [hM, Nat.mul_div_cancel_left j hH0]
  obtain ⟨k, hk⟩ : L ∣ M := hLH.trans ⟨j, hM⟩
  have hkR : (M : ℝ) = L * k := by exact_mod_cast hk
  have hML : M / L = k := by rw [hk, Nat.mul_div_cancel_left k hL0]
  -- the number of sections
  obtain ⟨q, hq⟩ : ∃ q, q = c / (2 * w + 50) := ⟨_, rfl⟩
  have hqc : (q : ℝ) * (2 * w + 50) ≤ c := by
    have := Nat.div_mul_le_self c (2 * w + 50)
    rw [← hq] at this; exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hδn : 0 ≤ δ * (n : ℝ) := by positivity
  have hcn' : (c : ℝ) ≤ n := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊σ * n⌋₊ := ⟨_, rfl⟩
  have hsR : (s : ℝ) ≤ σ * n := by rw [hs]; exact Nat.floor_le (by positivity)
  have hs0 : (0 : ℝ) ≤ s := by positivity
  -- the scale of the anchor
  obtain ⟨F, hF⟩ : ∃ F, F = ⌊δ * n / (4000 * L)⌋ := ⟨_, rfl⟩
  have h4L : (0 : ℝ) < 4000 * L := by positivity
  have hF1 : (F : ℝ) * (4000 * L) ≤ δ * n := by
    rw [← le_div_iff₀ h4L, hF]; exact Int.floor_le _
  have hF2 : δ * n < (F + 1) * (4000 * L) := by
    rw [← div_lt_iff₀ h4L, hF]; exact Int.lt_floor_add_one _
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = ((n : ℤ) - 1) / (2 * L) := ⟨_, rfl⟩
  have h2L : (0 : ℤ) < 2 * L := by positivity
  have hA1 : 2 * (L : ℤ) * A ≤ n - 1 := by rw [hA]; exact Int.mul_ediv_self_le h2L.ne'
  have hA2 : (n : ℤ) - 1 < 2 * L * A + 2 * L := by
    rw [hA]; exact Int.lt_mul_ediv_self_add h2L
  have hA2' : (n : ℝ) - 1 < 2 * L * A + 2 * L := by exact_mod_cast hA2
  have hκL : 8000 * (L : ℝ) ≤ δ * n := by
    have := mul_pos (zero_lt_one.trans_le hL1) hκ0
    linarith
  have hδn1 : 16 * (δ * (n : ℝ)) ≤ n := by
    have := mul_le_mul_of_nonneg_right hδ1 hnpos.le
    linarith only [this]
  have hLnn : (0 : ℝ) ≤ L := zero_le_one.trans hL1
  -- the bound on `g`
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = L * (400 * (q + 1)) := ⟨_, rfl⟩
  have hgR : (g : ℝ) = L * (400 * (q + 1)) := by rw [hg]; push_cast; ring
  have hg1 : (g : ℝ) ≤ δ * n / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hu1 hq0
    have h2 : δ * ((q : ℝ) * (2 * w + 50)) ≤ δ * n := mul_le_mul_of_nonneg_left (hqc.trans hcn') hδ0.le
    have h3 : 0 ≤ δ * (q : ℝ) := by positivity
    rw [hwR] at h2
    rw [hgR]; linarith only [h1, h2, h3, hκL, hδn]
  have hFs : κ * (3 * s + 1) < F + 1 := by
    have h1 : κ * (3 * s + 1) * (4000 * L) < (F + 1) * (4000 * L) := by
      have h2 : κ * (3 * s) * (4000 * L) ≤ κ * (3 * (σ * n)) * (4000 * L) := by gcongr
      have h3 : κ * (3 * (σ * n)) * (4000 * L) = δ * n / 2 := by rw [← hσ']; ring
      linarith only [h2, h3, b₂, hF2, hL1]
    exact lt_of_mul_lt_mul_right h1 h4L.le
  refine graceful_of_params ht z E hE (L := L) (H := H) (M := M) (w := w) (p := 2 * e) (s := s) (q := q)
    (c := c) (D := D) hL0 hLH ⟨j, hM⟩ (by rw [hM]; exact hHodd.mul hj) (by rw [hM]; positivity)
    ⟨u, by omega⟩ (by omega) (by omega) hpH R h0R hR2 hRn hR hc hDd hq ?_ ?_ ?_ F A g (hkap s F hFs) ?_
    (hkap' s F hFs) hg.ge ?_ ?_ (by omega)
  · -- capacity
    have hRL : (R.card : ℝ) + 1 ≤ 2 * δ * L := by linarith only [hRc, hLδ]
    have hRL' : R.card + 1 ≤ L := by
      have h1 := mul_le_mul_of_nonneg_right hδ1 hLnn
      have : (R.card : ℝ) + 1 ≤ L := by linarith only [h1, hRL, hLnn]
      exact_mod_cast this
    rw [hML]
    have key : (2 : ℝ) * q ≤ k * (L - (R.card + 1)) := by
      have h1 : (M : ℝ) * (1 - 2 * δ) ≤ k * (L - (R.card + 1)) := by
        have : (k : ℝ) * (R.card + 1) ≤ k * (2 * δ * L) := mul_le_mul_of_nonneg_left hRL k.cast_nonneg
        rw [hkR]; linarith only [this]
      refine le_trans ?_ h1
      have h2 : ((w : ℝ) + 9) * (2 * q) ≤ (1 - 16 * δ) * n := by linarith only [hqc, hcn, hq0]
      have h3 : (1 - δ) * n - δ * n / 32 ≤ (w + 9) * M := by linarith only [hj2, b₃]
      have h4 : ((1 - δ) * n - δ * n / 32) * (1 - 2 * δ) ≤ (w + 9) * M * (1 - 2 * δ) :=
        mul_le_mul_of_nonneg_right h3 (by linarith only [hδ1, hδ0])
      have h5 : (1 - 16 * δ) * n ≤ ((1 - δ) * n - δ * n / 32) * (1 - 2 * δ) := by
        have := mul_nonneg hδ0.le hδn
        linarith only [this, hδn]
      refine le_of_mul_le_mul_left ?_ hw9
      linarith only [h2, h4, h5]
    have : ((2 * q : ℕ) : ℝ) ≤ ((k * (L - (R.card + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul k, Nat.cast_sub hRL']; push_cast; exact key
    exact_mod_cast this
  · -- the compressed order
    rw [hMH, hs]
    refine Nat.le_floor ?_
    push_cast
    have h1 : 43 * (q : ℝ) ≤ σ * n / 8 := by
      have h2 : σ * ((q : ℝ) * (2 * w + 50)) ≤ σ * n := mul_le_mul_of_nonneg_left (hqc.trans hcn') hσ0.le
      have h3 : 96 * (q : ℝ) ≤ σ * u * q := mul_le_mul_of_nonneg_right hu2 hq0
      have h4 : 0 ≤ σ * (q : ℝ) := by positivity
      rw [hwR] at h2; linarith only [h2, h3, h4, hq0]
    have h2 : (2 * (w : ℝ) + 50) * (2 * e * j) ≤ σ * n / 8 := by
      have h3 : 96 * (e : ℝ) ≤ σ * H := by
        have h5 : 96 * (e : ℝ) ≤ σ * e * e :=
          mul_le_mul_of_nonneg_right (hu2.trans (mul_le_mul_of_nonneg_left heu' hσ0.le)) e.cast_nonneg
        have h6 := mul_le_mul_of_nonneg_left hHe hσ0.le
        linarith only [h5, h6]
      have h4 : 96 * (e : ℝ) * ((w + 9) * j) ≤ σ * H * ((w + 9) * j) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h5 : σ * H * ((w + 9) * j) ≤ σ * n := by
        have h6 : σ * ((w + 9) * M) ≤ σ * n :=
          mul_le_mul_of_nonneg_left (by linarith only [hj1, hδn]) hσ0.le
        rw [hMR] at h6; linarith only [h6]
      have h7 : (2 * (w : ℝ) + 50) * (2 * e * j) ≤ 6 * (w + 9) * (2 * e * j) :=
        mul_le_mul_of_nonneg_right (by linarith only [(w.cast_nonneg : (0 : ℝ) ≤ w)]) (by positivity)
      linarith only [h4, h5, h7]
    linarith only [h1, h2, hDR, b₁]
  · -- the core is larger
    have h1 : σ * (16388 * κ) ≤ δ := by
      have h0 := mul_pos hσ0 hκ0
      have := mul_le_mul_of_nonneg_left hL1 h0.le
      linarith only [this, h0, hσ']
    have h2 : σ * n ≤ σ * (16388 * κ * c) := mul_le_mul_of_nonneg_left hnc hσ0.le
    have hc0 : (0 : ℝ) < c := by
      by_contra h
      have : (c : ℝ) = 0 := le_antisymm (not_lt.1 h) c.cast_nonneg
      rw [this, mul_zero] at hnc; exact absurd hnc (not_le.2 hnpos)
    have h3 := mul_le_mul_of_nonneg_right h1 hc0.le
    have h4 := mul_le_mul_of_nonneg_right hδ1 hc0.le
    have h5 : (s : ℝ) < c := by linarith only [hsR, h2, h3, h4, hc0]
    exact_mod_cast h5
  · -- `A`
    have h1 : (4097 * F : ℝ) * (2 * L) ≤ A * (2 * L) := by
      linarith only [hF1, hA2', hκL, hδn1, hL1, hδn]
    have h2 := le_of_mul_le_mul_right h1 (by positivity)
    exact_mod_cast h2
  · have h1 : ((w : ℝ) + 9) * M + g ≤ 2 * L * (A - 901 * F) := by
      linarith only [hj1, hg1, hA2', hF1, hκL, hL1, hδn]
    exact_mod_cast h1
  · have h1 : 2 * (L : ℝ) * (61 * F) + g ≤ (w + 1) * M := by
      have h2 : ((w : ℝ) + 9) * M ≤ 3 * ((w + 1) * M) := by
        have := mul_nonneg (by linarith only [hwR, hu3'] : (0 : ℝ) ≤ w - 3) (M.cast_nonneg : (0 : ℝ) ≤ M)
        linarith only [this]
      linarith only [h2, hj2, b₃, hF1, hg1, hδn1, hδn, hnpos]
    exact_mod_cast h1

end LargeTrees.ManyLeaves

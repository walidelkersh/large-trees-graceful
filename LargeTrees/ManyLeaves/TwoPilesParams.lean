import LargeTrees.ManyLeaves.FewOutsideParams
import LargeTrees.ManyLeaves.TwoPilesPortCases

/-!
# Two linear piles

`graceful_of_two_piles`: for every `β > 0` there is `η > 0` such that every large tree on `n` vertices
with `βn` leaves at each of two vertices and at most `ηn` leaf parents is graceful.
-/

open Finset RandomTree

namespace LargeTrees.ManyLeaves

/-- A fixed modulus `2 ^ m - 1` with a reserve, large compared with `m`. -/
theorem exists_modulus₂ {δ : ℝ} (hδ : 0 < δ) : ∃ L m : ℕ, 2 ^ m = L + 1 ∧ 1 ≤ m ∧
    2 * (m : ℝ) + 2 ≤ δ * L ∧ ∃ R : Finset (ZMod L), 0 ∉ R ∧ (∀ x ∈ R, 2 * x ∈ R) ∧
      (∀ x ∈ R, -x ∈ R) ∧ (R.card : ℝ) ≤ δ * L ∧ ∀ V S : ZMod L, ∃ Y : ZMod L,
        Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R := by
  obtain ⟨m₀, hm₀⟩ := exists_reserve δ hδ
  obtain ⟨k, hk⟩ := exists_large 6 hδ
  obtain ⟨e, he⟩ : ∃ e, e = m₀ + k + 1 := ⟨_, rfl⟩
  have h1 : 2 ^ (2 * e) = (2 ^ (2 * e) - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  refine ⟨2 ^ (2 * e) - 1, 2 * e, h1, by omega, ?_, hm₀ _ (by omega)⟩
  have h2 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  have h3 := Nat.mul_le_mul h2 h2
  rw [← pow_add, ← two_mul, h1] at h3
  have h4 : e * e ≤ 2 ^ (2 * e) - 1 := by nlinarith
  have h5 : (e : ℝ) * e ≤ (2 ^ (2 * e) - 1 : ℕ) := by exact_mod_cast h4
  have h6 := hk e (by omega)
  have h7 : (1 : ℝ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
  have h8 := mul_le_mul_of_nonneg_right h6 (zero_le_one.trans h7)
  have h9 := mul_le_mul_of_nonneg_left h5 hδ.le
  push_cast at h9 ⊢
  linarith only [h7, h8, h9]

open scoped Classical in
set_option maxHeartbeats 2000000 in
theorem graceful_of_two_piles {β : ℝ} (hβ : 0 < β) : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ u v : Fin n, u ≠ v →
      β * n ≤ pile G u → β * n ≤ pile G v → ((leafParents G).card : ℝ) ≤ η * n → Graceful G := by
  obtain ⟨δ, hδ0, hδ1, hδβ⟩ : ∃ δ : ℝ, 0 < δ ∧ 100 * δ ≤ 1 ∧ 100 * δ ≤ β :=
    ⟨min β 1 / 100, div_pos (lt_min hβ one_pos) (by norm_num), by linarith [min_le_right β 1],
      by linarith [min_le_left β 1]⟩
  obtain ⟨L, m, hLm, hm1, hLδ, R, h0R, hR2, hRn, hRc, hR⟩ := exists_modulus₂ hδ0
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hL1 : (1 : ℝ) ≤ L := by
    have : (0 : ℝ) < δ * L := by linarith
    have h1 : (0 : ℝ) < L := pos_of_mul_pos_right this hδ0.le |> fun h => h
    exact_mod_cast (by exact_mod_cast h1 : 0 < L)
  have hL0 : 0 < L := by exact_mod_cast (zero_lt_one.trans_le hL1)
  obtain ⟨J, hJ1, hJβ⟩ : ∃ J : ℕ, 1 ≤ J ∧ 2 ≤ β * (J : ℝ) := by
    obtain ⟨k, hk⟩ := exists_large 2 hβ
    exact ⟨k + 1, by omega, hk _ (by omega)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 20 * (J + 1) ^ 3 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ K := by rw [hK]; have := Nat.one_le_pow 3 (J + 1) (by omega); omega
    exact_mod_cast this
  have hLK : (1 : ℝ) ≤ L * K := one_le_mul_of_one_le_of_one_le hL1 hK1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = δ / (100000 * (L * K)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ' : 100000 * (σ * (L * K)) = δ := by rw [hσ]; field_simp; ring
  have hσL : 100000 * (σ * L) ≤ δ := by
    have := mul_le_mul_of_nonneg_left hK1 (by positivity : 0 ≤ σ * L)
    linarith only [this, hσ']
  have hσδ : 100000 * σ ≤ δ := by
    have := mul_le_mul_of_nonneg_left hL1 hσ0.le
    linarith only [this, hσL]
  -- the number of layers
  obtain ⟨u₂, hu₂⟩ := exists_large 96 hσ0
  obtain ⟨t, ht3, ht2⟩ : ∃ t : ℕ, 3 ≤ t ∧ 96 ≤ σ * (t : ℝ) := ⟨u₂ + 3, by omega, hu₂ _ (by omega)⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * t := ⟨_, rfl⟩
  have hwR : (w : ℝ) = 2 * t := by exact_mod_cast hw
  have ht3' : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  obtain ⟨e, he⟩ : ∃ e, e = m * t := ⟨_, rfl⟩
  have het : t ≤ e := by rw [he]; exact Nat.le_mul_of_pos_left t hm1
  have het' : (t : ℝ) ≤ e := by exact_mod_cast het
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
  have hLm' : L = 2 ^ m - 1 := by omega
  have hLH : L ∣ H := by
    have h1 := nat_sub_dvd_pow_sub_pow (2 ^ m) 1 (2 * t)
    rw [one_pow, ← pow_mul, show m * (2 * t) = 2 * e by rw [he]; ring, ← hH, ← hLm'] at h1
    exact h1
  have hpH : (2 : ZMod H) ^ (2 * e) = 1 := by
    have h1 : ((H + 1 : ℕ) : ZMod H) = ((2 ^ (2 * e) : ℕ) : ZMod H) := by rw [hH1]
    push_cast at h1
    rw [← h1, ZMod.natCast_self, zero_add]
  have hη : 0 < σ / (32 * (2 * w + 20)) := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_large (56 * (2 * w + 21)) hσ0
  obtain ⟨n₂, hn₂⟩ := exists_large (100000 * (L * K)) hδ0
  obtain ⟨n₃, hn₃⟩ := exists_large (2 * ((w + 9) * H)) hδ0
  refine ⟨σ / (32 * (2 * w + 20)), hη, n₁ + n₂ + n₃ + 1, fun n hn G ht u v huv hu hv hk => ?_⟩
  have b₁ := hn₁ n (by omega)
  have b₂ := hn₂ n (by omega)
  have b₃ := hn₃ n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδn : 0 ≤ δ * (n : ℝ) := by positivity
  have hδn1 : 100 * (δ * (n : ℝ)) ≤ n := by
    have := mul_le_mul_of_nonneg_right hδ1 hnpos.le
    linarith only [this]
  have hδβn : 100 * (δ * (n : ℝ)) ≤ β * n := by
    have := mul_le_mul_of_nonneg_right hδβ hnpos.le
    linarith only [this]
  have b₂L : 100000 * (L : ℝ) ≤ δ * n := by
    have := mul_le_mul_of_nonneg_left hK1 (zero_le_one.trans hL1)
    linarith only [this, b₂]
  -- the core
  obtain ⟨C, C1, C2, C3, C4, C5⟩ := exists_core G {u, v}
  have hCu := C2 u (by simp)
  have hCv := C2 v (by simp)
  have hCa : ∀ x : Fin n, (univ.filter fun y => y ∉ C ∧ G.Adj x y).card = pile G x →
      C.card + pile G x ≤ n := fun x hx => by
    rw [← hx, ← card_union_of_disjoint (disjoint_left.2 fun y h1 h2 => (mem_filter.1 h2).2.1 h1)]
    simpa using card_le_univ (C ∪ univ.filter fun y => y ∉ C ∧ G.Adj x y)
  have hcu := hCa u hCu
  have hcv := hCa v hCv
  obtain ⟨c, hc⟩ : ∃ c, c = C.card := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = (leafParents G).card := ⟨_, rfl⟩
  rw [← hc] at hcu hcv
  rw [← hkd] at hk
  have hcuR : (c : ℝ) + pile G u ≤ n := by exact_mod_cast hcu
  have hcvR : (c : ℝ) + pile G v ≤ n := by exact_mod_cast hcv
  have hc0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have hcn : (c : ℝ) ≤ n := by
    have := (pile G u).cast_nonneg (α := ℝ); linarith only [this, hcuR]
  have hcn' : (c : ℝ) ≤ (1 - 100 * δ) * n := by linarith only [hcuR, hu, hδβn]
  have hkR : (k : ℝ) * (32 * (2 * w + 20)) ≤ σ * n := by
    calc (k : ℝ) * (32 * (2 * w + 20)) ≤ σ / (32 * (2 * w + 20)) * n * (32 * (2 * w + 20)) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = σ * n := by field_simp
  -- the modulus
  have hw9 : (0 : ℝ) < w + 9 := by positivity
  obtain ⟨j, hj, hj1, hj2⟩ := exists_odd_multiple hH0 hw9 (x := (1 - 8 * δ) * n)
    (by linarith only [b₃, hδn1, hδn, hnpos])
  obtain ⟨M, hM⟩ : ∃ M, M = H * j := ⟨_, rfl⟩
  have hMR : (M : ℝ) = H * j := by exact_mod_cast hM
  rw [← hMR] at hj1 hj2
  have hj0 : 0 < j := hj.pos
  have hMH : M / H = j := by rw [hM, Nat.mul_div_cancel_left j hH0]
  obtain ⟨μ, hμ⟩ : L ∣ M := hLH.trans ⟨j, hM⟩
  have hμR : (M : ℝ) = L * μ := by exact_mod_cast hμ
  have hML : M / L = μ := by rw [hμ, Nat.mul_div_cancel_left μ hL0]
  have hMlow : (1 - 9 * δ) * n ≤ (w + 9) * M := by linarith only [hj2, b₃]
  -- the number of sections
  obtain ⟨q, hq⟩ : ∃ q, q = c / (2 * w + 20) := ⟨_, rfl⟩
  have hqc : (q : ℝ) * (2 * w + 20) ≤ c := by
    have := Nat.div_mul_le_self c (2 * w + 20)
    rw [← hq] at this; exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have hqσ : 16 * (q : ℝ) ≤ σ * n := by
    have h2 : σ * ((q : ℝ) * (2 * w + 20)) ≤ σ * n := mul_le_mul_of_nonneg_left (hqc.trans hcn) hσ0.le
    have h3 : 96 * (q : ℝ) ≤ σ * t * q := mul_le_mul_of_nonneg_right ht2 hq0
    have h4 : 0 ≤ σ * (q : ℝ) := by positivity
    rw [hwR] at h2; linarith only [h2, h3, h4, hq0]
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊σ * n⌋₊ := ⟨_, rfl⟩
  have hsR : (s : ℝ) ≤ σ * n := by rw [hs]; exact Nat.floor_le (by positivity)
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hσn : 0 ≤ σ * (n : ℝ) := by positivity
  have hLnn : (0 : ℝ) ≤ L := zero_le_one.trans hL1
  have hLs : (L : ℝ) * s ≤ L * (σ * n) := mul_le_mul_of_nonneg_left hsR hLnn
  have hLq : 16 * ((L : ℝ) * q) ≤ L * (σ * n) := by
    have := mul_le_mul_of_nonneg_left hqσ hLnn; linarith only [this]
  have hLσ : 100000 * ((L : ℝ) * (σ * n)) ≤ δ * n := by
    have := mul_le_mul_of_nonneg_right hσL hnpos.le; linarith only [this]
  have hσδn : 100000 * (σ * n) ≤ δ * n := by
    have := mul_le_mul_of_nonneg_right hσδ hnpos.le; linarith only [this]
  -- the window and the top
  obtain ⟨W, hW⟩ : ∃ W, W = ⌊δ * n⌋₊ := ⟨_, rfl⟩
  have hW1 : (W : ℝ) ≤ δ * n := by rw [hW]; exact Nat.floor_le hδn
  have hW2 : δ * n < W + 1 := by rw [hW]; exact Nat.lt_floor_add_one _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌊(n - 3 * W : ℝ) / (4 * L)⌋₊ := ⟨_, rfl⟩
  have h4L : (0 : ℝ) < 4 * L := by positivity
  have hτ1 : 4 * (L : ℝ) * τ ≤ n - 3 * W := by
    have h1 : (τ : ℝ) ≤ (n - 3 * W : ℝ) / (4 * L) := by
      rw [hτ]; exact Nat.floor_le (div_nonneg (by linarith only [hW1, hδn1, hδn]) h4L.le)
    rw [le_div_iff₀ h4L] at h1; linarith only [h1]
  have hτ2 : (n : ℝ) - 3 * W < 4 * L * τ + 4 * L := by
    have h1 : (n - 3 * W : ℝ) / (4 * L) < τ + 1 := by rw [hτ]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ h4L] at h1; linarith only [h1]
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * L * τ := ⟨_, rfl⟩
  have hPR : (P : ℝ) = 4 * L * τ := by exact_mod_cast hP
  rw [← hPR] at hτ1 hτ2
  have hPL : P / L = 4 * τ := by
    rw [hP, show 4 * L * τ = L * (4 * τ) by ring, Nat.mul_div_cancel_left _ hL0]
  have hPlow : (1 - 4 * δ) * n ≤ P := by linarith only [hτ2, hW1, b₂L, hδn, hL1]
  -- the residues
  have h10 : (0 : ℝ) < (1 - 10 * δ) * n := mul_pos (by linarith only [hδ1, hδ0]) hnpos
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = c / ((1 - 10 * δ) * n) := ⟨_, rfl⟩
  have hξ' : ξ * ((1 - 10 * δ) * n) = c := by rw [hξ]; exact div_mul_cancel₀ _ h10.ne'
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have hξ1 : ξ ≤ 1 - 90 * δ := by
    rw [hξ, div_le_iff₀ h10]
    have := mul_nonneg (mul_nonneg hδ0.le hδ0.le) hnpos.le
    linarith only [hcn', this]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ⌈ξ * L / 2⌉₊ := ⟨_, rfl⟩
  have hζ1 : ξ * L ≤ 2 * ζ := by
    have := Nat.le_ceil (ξ * L / 2); rw [← hζ] at this; linarith only [this]
  have hζ2 : 2 * (ζ : ℝ) < ξ * L + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ξ * L / 2 by positivity); rw [← hζ] at this
    linarith only [this]
  have hξL : ξ * L ≤ (1 - 90 * δ) * L := mul_le_mul_of_nonneg_right hξ1 hLnn
  obtain ⟨Z, Z1, Z2, Z3, Z4, Z5, Z6⟩ := exists_residues hLm hm1 R h0R hR2 hRn (m + ζ) (by
    have : (2 * (m + ζ) + (R.card + 1) : ℝ) ≤ L := by
      linarith only [hζ2, hξL, hLδ, hRc, hm1']
    exact_mod_cast this)
  have Z5R : (Z.card : ℝ) ≤ 2 * (m + ζ) := by exact_mod_cast Z5
  have Z6R : 2 * (ζ : ℝ) ≤ Z.card := by
    have : 2 * ζ ≤ Z.card := by omega
    exact_mod_cast this
  have hRZ : (R.card : ℝ) + Z.card ≤ (2 * δ + ξ) * L := by linarith only [Z5R, hζ2, hLδ, hRc]
  have hRZL : R.card + Z.card ≤ L := by
    have : (R.card : ℝ) + Z.card ≤ L := by
      have := mul_nonneg hδ0.le hLnn
      linarith only [hRZ, hξL, this]
    exact_mod_cast this
  -- slack
  have slack : ∀ a : ℕ, β * n ≤ a → c + a ≤ n → n - c - a +
      K * (4 * L * (256 * s + 1032) + (3 * (s + 6 * q) + 4) + L) ≤
        (L - R.card - Z.card) * (P / L) := fun a ha hca => by
    have h1 : ((n - c - a : ℕ) : ℝ) = n - c - a := by
      rw [Nat.sub_sub, Nat.cast_sub hca]; push_cast; ring
    have h2 : ((L - R.card - Z.card : ℕ) : ℝ) = L - R.card - Z.card := by
      rw [Nat.sub_sub, Nat.cast_sub hRZL]; push_cast; ring
    have h3 : (K : ℝ) * (4 * L * (256 * s + 1032) + (3 * (s + 6 * q) + 4) + L) ≤ δ * n := by
      have h4 : (4 * L * (256 * s + 1032) + (3 * (s + 6 * q) + 4) + L : ℝ) ≤
          L * (1100 * (σ * n) + 5000) := by
        have h5 := mul_le_mul_of_nonneg_right hL1 hσn
        linarith only [hLs, hLq, h5, hsR, hqσ, hL1, hσn]
      have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hK1)
      have h6 : (K : ℝ) * (L * (1100 * (σ * n) + 5000)) =
          1100 * (σ * (L * K)) * n + 5000 * (L * K) := by ring
      have h7 : 1100 * (σ * (L * K)) * n = 11 / 1000 * (δ * n) := by rw [← hσ']; ring
      linarith only [h5, h6, h7, b₂, hδn]
    have h4 : (n : ℝ) - c - a + δ * n ≤ (L - R.card - Z.card) * (4 * τ) := by
      have h5 : (1 - 2 * δ - ξ) * L ≤ L - R.card - Z.card := by linarith only [hRZ]
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 4 * τ)
      have h7 : (1 - 2 * δ - ξ) * L * (4 * τ) = (1 - 2 * δ - ξ) * P := by rw [hPR]; ring
      have h8 := mul_le_mul_of_nonneg_left hPlow
        (by linarith only [hξ1, hδ0] : (0 : ℝ) ≤ 1 - 2 * δ - ξ)
      have h9 : 0 ≤ δ * n * (1 - 90 * δ - ξ) := mul_nonneg hδn (by linarith only [hξ1])
      have h10 : 0 ≤ δ * (δ * n) := mul_nonneg hδ0.le hδn
      linarith only [h6, h7, h8, h9, h10, hξ', ha, hδβn, hδn]
    rw [hPL]
    have h5 : ((n - c - a + K * (4 * L * (256 * s + 1032) + (3 * (s + 6 * q) + 4) + L) : ℕ) : ℝ) ≤
        ((L - R.card - Z.card) * (4 * τ) : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul (L - R.card - Z.card), h1, h2]
      push_cast
      linarith only [h3, h4]
    exact_mod_cast h5
  have avg : ∀ b : ℕ, β * n ≤ b → n + J * (2 * (s + 6 * q) + 1) ≤ J * b := fun b hb => by
    have h1 : (2 * (s + 6 * q) + 1 : ℝ) ≤ β * n / 2 := by
      linarith only [hsR, hqσ, hσδn, hδβn, b₂L, hL1, hδn]
    have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
    have h2 := mul_le_mul_of_nonneg_left h1 hJ0
    have h3 := mul_le_mul_of_nonneg_left hb hJ0
    have h4 := mul_le_mul_of_nonneg_right hJβ hnpos.le
    have : (n + J * (2 * (s + 6 * q) + 1) : ℝ) ≤ J * b := by linarith only [h2, h3, h4]
    exact_mod_cast this
  have two : ∀ b : ℕ, β * n ≤ b → 2 ≤ b := fun b hb => by
    have : (2 : ℝ) ≤ b := by linarith only [hb, hδβn, b₂L, hL1]
    exact_mod_cast this
  have hparams : PileParams n C.card (leafParents G).card M H w (2 * e) q P W s J R Z := by
    rw [← hc, ← hkd]
    exact
      { hL := hL0, hLH := hLH, hHM := ⟨j, hM⟩, hM := by rw [hM]; exact hHodd.mul hj
        hM0 := by rw [hM]; positivity
        hw := ⟨t, by omega⟩, hw5 := by omega, hp := by omega, hpH := hpH, hR := hR, hRZ := Z1
        hRn := hRn, hZ2 := Z3, hZn := Z4, h0R := h0R, h0Z := Z2, hq := hq
        hqZ := by
          rw [hML]
          have key : (2 : ℝ) * q ≤ μ * Z.card := by
            have h1 : ((w : ℝ) + 9) * (2 * q) ≤ c := by linarith only [hqc, hq0]
            have h2 : (1 - 9 * δ) * n * (ξ * L) ≤ (w + 9) * M * Z.card :=
              mul_le_mul hMlow (hζ1.trans Z6R) (by positivity) (by positivity)
            have h3 : 0 ≤ δ * n * (ξ * L) := by positivity
            have h4 : (c : ℝ) * L = ξ * ((1 - 10 * δ) * n) * L := by rw [hξ']
            have h5 := mul_le_mul_of_nonneg_right h1 hLnn
            rw [hμR] at h2
            refine le_of_mul_le_mul_left ?_ (mul_pos hw9 (zero_lt_one.trans_le hL1))
            linarith only [h2, h3, h4, h5]
          exact_mod_cast key
        hs := by
          rw [hMH, hs]
          refine Nat.le_floor ?_
          push_cast
          have h2 : (2 * (w : ℝ) + 20) * (2 * e * j) ≤ σ * n / 8 := by
            have h3 : 96 * (e : ℝ) ≤ σ * H := by
              have h5 : 96 * (e : ℝ) ≤ σ * e * e :=
                mul_le_mul_of_nonneg_right (ht2.trans (mul_le_mul_of_nonneg_left het' hσ0.le))
                  e.cast_nonneg
              have h6 := mul_le_mul_of_nonneg_left hHe hσ0.le
              linarith only [h5, h6]
            have h4 : 96 * (e : ℝ) * ((w + 9) * j) ≤ σ * H * ((w + 9) * j) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
            have h5 : σ * H * ((w + 9) * j) ≤ σ * n := by
              have h6 : σ * ((w + 9) * M) ≤ σ * n :=
                mul_le_mul_of_nonneg_left (by linarith only [hj1, hδn]) hσ0.le
              rw [hMR] at h6; linarith only [h6]
            have h7 : (2 * (w : ℝ) + 20) * (2 * e * j) ≤ 6 * (w + 9) * (2 * e * j) :=
              mul_le_mul_of_nonneg_right (by linarith only [(w.cast_nonneg : (0 : ℝ) ≤ w)])
                (by positivity)
            linarith only [h4, h5, h7]
          linarith only [h2, hqσ, hkR, b₁]
        hPL := ⟨τ, hP⟩
        hW := by
          have : (L * (1000 * (s + 6 * q + 1)) : ℝ) ≤ W := by
            linarith only [hLs, hLq, hLσ, b₂L, hW2, hL1, hδn]
          exact_mod_cast this
        hWs := by
          have : (16 * L * (256 * s + 1032) : ℝ) ≤ W := by
            linarith only [hLs, hLσ, b₂L, hW2, hL1, hδn]
          exact_mod_cast this
        hWP := by
          have : (8 * W : ℝ) < P := by linarith only [hPlow, hW1, hδn1, hδn, hnpos]
          exact_mod_cast this
        hU := by
          have : ((w + 9) * M + L * (400 * (q + 1)) + 2 * W : ℝ) ≤ P := by
            linarith only [hj1, hLq, hLσ, b₂L, hPlow, hW1, hδn]
          exact_mod_cast this
        hc := by
          have : (2 * W + L * (400 * (q + 1)) : ℝ) ≤ (w + 1) * M := by
            have h2 : ((w : ℝ) + 9) * M ≤ 3 * ((w + 1) * M) := by
              have := mul_nonneg (by linarith only [hwR, ht3'] : (0 : ℝ) ≤ w - 3)
                (M.cast_nonneg : (0 : ℝ) ≤ M)
              linarith only [this]
            linarith only [h2, hMlow, hW1, hLq, hLσ, b₂L, hδn1, hδn, hnpos]
          exact_mod_cast this
        hPn := by
          have : (P + 2 * W : ℝ) < n := by linarith only [hτ1, hW2, b₂L, hL1]
          exact_mod_cast this
        hJ := hJ1 }
  refine graceful_of_piles ht u v huv (two _ hu) (two _ hv) C C1 hCu hCv
    (fun x h1 h2 => C3 x (by simp [h1, h2])) (fun x h1 h2 h3 => C4 x (by simp [h1, h2]) h3) C5 hparams ?_ ?_
  · rw [← hc]; exact ⟨avg _ hv, hK ▸ slack _ hu hcu⟩
  · rw [← hc]; exact ⟨avg _ hu, hK ▸ slack _ hv hcv⟩

end LargeTrees.ManyLeaves

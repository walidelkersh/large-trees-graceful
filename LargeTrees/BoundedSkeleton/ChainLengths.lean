import LargeTrees.BoundedSkeleton.Allocation
import LargeTrees.BoundedSkeleton.AssemblyCounts

/-!
# Class 1 assembly: from a starting tree to the target chain lengths

`fixed.tex` F.4–F.6 put together: band widths (`widths`), exact allocation (`alloc`), eligible
positions (`positions`), preparation (`prepAll`), layer zero with switches (`layer0Sw`) and the
final tree (`final`). Long chains `e β` (`β < k`) grow from `L (e β)` to `ℓ (e β)`; the others keep
their length.
-/

namespace LargeTrees.BoundedSkeleton

theorem IsChains.congrL {m : ℕ} {π L L' : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ}
    (hC : IsChains m π L c R N) (hπ : ∀ i, π i ≤ i) (h : ∀ i < m, L i = L' i) :
    IsChains m π L' c R N where
  start i hi := by
    rw [hC.start i hi, skl, skl]
    split_ifs with h0
    · rfl
    · rw [h (π i - 1) (by have := hπ i; omega)]
  labels := by
    rw [← hC.labels]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  lengths := by
    rw [← hC.lengths]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- Units of layer `j` without switches (half the length it adds, preparation included). -/
def costF (H' H : ℕ → ℕ) (j : ℕ) : ℤ :=
  2 * (H' j : ℤ) + cons0 (2 * (H 0 : ℤ)) (fun r => 2 * (H (r + 1) : ℤ) + 4 * r + 2 + 4 * H 0 +
    4 * ∑ k ∈ Finset.range r, (H (k + 1) : ℤ)) j

theorem band_cost {a p : ℕ} (H' H : ℕ → ℕ) (κ : ℕ → ℕ) (c₀ : ℕ → ℕ) (w : ℕ) (hw : w = 2 * H 0)
    (hc₀ : ∀ r < a, (c₀ r : ℤ) = 4 * (r + 1) + 4 * w + 2 * (V p κ (2 * a - r) + V p κ (r + 1)))
    {j : ℕ} (hj : j ≤ a) :
    ((4 * H' j + bandLen H c₀ j : ℕ) : ℤ) = 2 * (costF H' H j + sv a p κ j) := by
  rcases j with _ | r
  · simp only [bandLen, costF, cons0_zero, sv, if_pos rfl]
    push_cast; ring
  · have hr : r < a := by omega
    simp only [bandLen, costF, cons0_succ, sv, if_neg (Nat.succ_ne_zero r)]
    push_cast
    rw [hc₀ r hr, hw, ← Finset.mul_sum]
    push_cast
    ring

theorem sum_sv {a p : ℕ} (hp : 2 * a + 1 = 5 * p) (κ : ℕ → ℕ) :
    ∑ j ∈ Finset.range (a + 1), sv a p κ j = 0 := by
  have hG : 2 * ((p - 1) / 2) < p := by omega
  have h := sum_layers hp hG (fun g i => (κ g : ℤ) * unit i)
  have hu : ∑ i ∈ Finset.range 5, unit i = 0 := by simp [Finset.sum_range_succ, unit]
  simp only [← Finset.mul_sum, hu, mul_zero, Finset.sum_const_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hja : j ≤ a := by rw [Finset.mem_range] at hj; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp [sv]
  · rw [sv_eq hp κ hj1 hja]
    by_cases hg : 1 ≤ grp p j
    · have := (grp_spec hp hja).1
      rw [if_pos hg, if_pos ⟨hj1, hg, by omega⟩]
    · rw [if_neg hg, if_neg (fun h => hg h.2.1)]

theorem sum_long {m k : ℕ} (e : ℕ → ℕ) (hem : ∀ β < k, e β < m)
    (heinj : ∀ β < k, ∀ β' < k, e β = e β' → β = β') (f : ℕ → ℤ)
    (hf : ∀ i < m, (∀ β < k, e β ≠ i) → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ β ∈ Finset.range k, f (e β) := by
  classical
  rw [← Finset.sum_image (s := Finset.range k) (g := e) (f := f) (by
    intro β hβ β' hβ' h
    exact heinj β (Finset.mem_range.1 hβ) β' (Finset.mem_range.1 hβ') h)]
  symm
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (hem β (Finset.mem_range.1 hβ))
  · intro i hi hni
    exact hf i (Finset.mem_range.1 hi) fun β hβ h =>
      hni (Finset.mem_image.2 ⟨β, Finset.mem_range.2 hβ, h⟩)

theorem cut_of_layer0 {a : ℕ} (H : ℕ → ℕ) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h : Cut ((a : ℤ) * (a + 1) + (2 * a + 1) * ((2 * H 0 : ℕ) : ℤ)) a s c₀
      (lat ((a : ℤ) * (a + 1)) (2 * a + 1) (2 * H 0))
      (latS ((a : ℤ) * (a + 1)) (2 * a + 1) (2 * H 0))) :
    Cut (org a (fun j => 2 * H j) 0 + str a 0 * ((2 * H 0 : ℕ) : ℤ)) a s c₀
      (lat (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0))
      (latS (org a (fun j => 2 * H j) 0) (str a 0) (2 * H 0)) := by
  have hs : str a 0 = 2 * (a : ℤ) + 1 := by simp [str]
  rw [hs]
  exact h

theorem cost_bound {a H0 Y T1 : ℕ} (H' H : ℕ → ℕ) (hH0 : H 0 = H0)
    (hHr : ∀ r < a, H (r + 1) ≤ T1) (hT1 : 1 ≤ T1)
    (hbig : 2 * Y + 2 * T1 + 8 * (a * T1) + 8 ≤ 2 * H0) (hH' : ∀ j ≤ a, H' j ≤ Y)
    {j : ℕ} (hj : j ≤ a) :
    0 ≤ costF H' H j ∧ costF H' H j ≤ 12 * ((H0 / 2 : ℕ) : ℤ) := by
  have h2 : (H0 : ℤ) ≤ 2 * ((H0 / 2 : ℕ) : ℤ) + 1 := by omega
  have hb : ((2 * Y + 2 * T1 + 8 * (a * T1) + 8 : ℕ) : ℤ) ≤ ((2 * H0 : ℕ) : ℤ) := by
    exact_mod_cast hbig
  push_cast at hb
  have hYz : (H' j : ℤ) ≤ Y := by exact_mod_cast hH' j hj
  have haT : (0 : ℤ) ≤ a * T1 := by positivity
  have hT1z : (0 : ℤ) ≤ T1 := by positivity
  rcases j with _ | r
  · simp only [costF, cons0_zero, hH0]
    constructor
    · positivity
    · linarith
  · have hr : r < a := by omega
    simp only [costF, cons0_succ, hH0]
    have hS : ∑ k ∈ Finset.range r, (H (k + 1) : ℤ) ≤ a * T1 := by
      have h1 : ∑ k ∈ Finset.range r, (H (k + 1) : ℤ) ≤ ∑ k ∈ Finset.range r, (T1 : ℤ) :=
        Finset.sum_le_sum fun k hk => by
          exact_mod_cast hHr k (by rw [Finset.mem_range] at hk; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h3 : (r : ℤ) * T1 ≤ a * T1 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hT1z
      linarith
    have hHr' : (H (r + 1) : ℤ) ≤ T1 := by exact_mod_cast hHr r hr
    have hra : (r : ℤ) ≤ a * T1 := by
      have h1 : (a : ℤ) ≤ a * T1 := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hT1)
      have h3 : (r : ℤ) ≤ a := by exact_mod_cast hr.le
      linarith
    constructor
    · positivity
    · linarith

set_option maxHeartbeats 2000000 in
/-- **Class 1 assembly.** From a starting tree with chains `L`, long chains `e β` (`β < k`) of
length `≥ 2D` grow to `ℓ (e β)`, provided the long chains are much longer than everything else. -/
theorem core_of_start {m : ℕ} {π L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R M : ℕ}
    (hC : IsChains m π L c R M) (hπ : ∀ i, π i ≤ i) (hL1 : ∀ i, 1 ≤ L i)
    {a p D k X N : ℕ} (hp : 2 * a + 1 = 5 * p) (hD : 2 * a + 1 = D) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (hG : 24 * (k - 1) < p)
    (e : ℕ → ℕ) (hem : ∀ β < k, e β < m) (heL : ∀ β < k, 2 * D ≤ L (e β))
    (heinj : ∀ β < k, ∀ β' < k, e β = e β' → β = β')
    (ℓ : ℕ → ℕ) (hℓ : ∀ i < m, (∀ β < k, e β ≠ i) → ℓ i = L i)
    (hℓe : ∀ β < k, L (e β) ≤ ℓ (e β) ∧ 2 ∣ ℓ (e β) - L (e β))
    (hNs : N = ∑ i ∈ Finset.range m, ℓ i) (h4 : 4 ∣ N - M) (hMN : M ≤ N)
    (hX : M + D + 10 ≤ X)
    (hNX : 7500 * D ^ 2 * 401 ^ (a + 1) * (600 * D + 1) ^ a * X ≤ N)
    (hlong : ∀ β < k, 240 * k * N + D * X ≤ D * ℓ (e β)) :
    ∃ c' R', IsChains m π ℓ c' R' N := by
  classical
  have hMs := hC.card_eq
  have hLM : ∀ i < m, L i ≤ M := fun i hi => by
    rw [hMs]
    exact Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  -- base preparation sizes and the width scale `Y`
  obtain ⟨SHb, hSHb⟩ : ∃ S, S = ∑ j ∈ Finset.range (a + 1), 1000 * X * 401 ^ j := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ P, P = X * 401 ^ (a + 1) := ⟨_, rfl⟩
  have hgeo := geomK 400 (a + 1)
  norm_num at hgeo
  have hSb : 400 * SHb + 1000 * X = 1000 * PX := by
    rw [hSHb, hPX, ← Finset.mul_sum, ← hgeo]; ring
  have hXP : X ≤ PX := by rw [hPX]; exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = M + 4 * SHb := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 100 * (Mb + 4 * D + 10) := ⟨_, rfl⟩
  have hY1100 : 1100 ≤ Y := by omega
  have hYP : Y ≤ 1500 * PX := by omega
  have hKpos : 1 ≤ (600 * D + 1) ^ a := Nat.one_le_pow _ _ (by omega)
  have hYK : ∀ t, Y ≤ Y * (600 * D + 1) ^ t := fun t =>
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hNw : 5 * D ^ 2 * (Y * (600 * D + 1) ^ a) ≤ N := by
    calc 5 * D ^ 2 * (Y * (600 * D + 1) ^ a) ≤ 5 * D ^ 2 * (1500 * PX * (600 * D + 1) ^ a) := by
          gcongr
      _ = 7500 * D ^ 2 * 401 ^ (a + 1) * (600 * D + 1) ^ a * X := by rw [hPX]; ring
      _ ≤ N := hNX
  have hMbY : Mb ≤ Y * (600 * D + 1) ^ a := le_trans (by omega) (hYK a)
  have h4' : (4 : ℤ) ∣ (N : ℤ) - Mb := by
    obtain ⟨q, hq⟩ := h4
    exact ⟨q - SHb, by rw [hMb]; push_cast; omega⟩
  obtain ⟨ex, H0, W, hex, hH0, h4DH, hWN, hW⟩ := widths hD ha hY1100 hMbY h4' hNw
  obtain ⟨H, hH⟩ : ∃ H, H = bandH H0 Y (600 * D + 1) a := ⟨_, rfl⟩
  rw [← hH] at hW
  have hH0eq : H 0 = H0 := by rw [hH]; rfl
  have hHs : ∀ r, H (r + 1) = Y * (600 * D + 1) ^ (a - (r + 1)) := fun r => by rw [hH]; rfl
  have hHj : ∀ j ≤ a, Y * (600 * D + 1) ^ (a - j) ≤ H j := by
    intro j hj
    rcases j with _ | r
    · rw [hH0eq, Nat.sub_zero]
      have : Y * (600 * D + 1) ^ a ≤ D * (Y * (600 * D + 1) ^ a) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [hHs r]
  have hH1100 : ∀ j ≤ a, 1100 ≤ H j := fun j hj => le_trans hY1100 (le_trans (hYK _) (hHj j hj))
  -- preparation sizes
  obtain ⟨H', hH'⟩ : ∃ H' : ℕ → ℕ, H' = fun j => 1000 * X * 401 ^ j + if j = a then ex else 0 :=
    ⟨_, rfl⟩
  have hprep : ∀ j ≤ a, 100 * (M + 4 * ∑ k ∈ Finset.range j, H' k + 10) + 200 * D ≤ H' j := by
    intro j hj; rw [hH']; exact prep_sizes hX j hj
  have hSumH' : ∑ k ∈ Finset.range (a + 1), H' k = SHb + ex := by
    rw [hH', hSHb, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hH'Y : ∀ j ≤ a, H' j ≤ Y := by
    intro j hj
    have h1 : 1000 * X * 401 ^ j ≤ SHb := by
      rw [hSHb]
      exact Finset.single_le_sum (f := fun j => 1000 * X * 401 ^ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    rw [hH']
    dsimp only
    split_ifs <;> omega
  -- the cost bound
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = Y * (600 * D + 1) ^ (a - 1) := ⟨_, rfl⟩
  have hKa : Y * (600 * D + 1) ^ a = 1200 * (a * T1) + 601 * T1 := by
    have e1 : (600 * D + 1) ^ a = (600 * D + 1) ^ (a - 1) * (600 * D + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [e1, hT1, ← hD]; ring
  have hYT1 : Y ≤ T1 := by rw [hT1]; exact hYK _
  have hHr : ∀ r < a, H (r + 1) ≤ T1 := fun r hr => by
    rw [hHs r, hT1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hbig : 2 * Y + 2 * T1 + 8 * (a * T1) + 8 ≤ 2 * H0 := by
    have : Y * (600 * D + 1) ^ a ≤ D * (Y * (600 * D + 1) ^ a) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hc : ∀ j ≤ a, 0 ≤ costF H' H j ∧ costF H' H j ≤ 12 * ((H0 / 2 : ℕ) : ℤ) :=
    fun j hj => cost_bound H' H hH0eq hHr (by omega) hbig hH'Y hj
  -- the units each long chain needs
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ℤ, τ = fun β => ((ℓ (e β) : ℤ) - L (e β)) / 2 := ⟨_, rfl⟩
  have hτ2 : ∀ β < k, 2 * τ β = (ℓ (e β) : ℤ) - L (e β) := by
    intro β hβ
    obtain ⟨q, hq⟩ := (hℓe β hβ).2
    have := (hℓe β hβ).1
    rw [hτdef]
    dsimp only
    omega
  have hτ : ∀ β < k, 720 * (k : ℤ) * ((H0 / 2 : ℕ) : ℤ) ≤ τ β := by
    intro β hβ
    have hLX : L (e β) ≤ X := le_trans (hLM _ (hem β hβ)) (by omega)
    have hl := hlong β hβ
    have hDL : D * L (e β) ≤ D * X := Nat.mul_le_mul_left _ hLX
    have h1 : D * (960 * (k * H0)) ≤ D * (ℓ (e β) - L (e β)) := by
      have hk' : 240 * k * (4 * D * H0) ≤ 240 * k * N := Nat.mul_le_mul_left _ h4DH
      rw [Nat.mul_sub]
      have : D * (960 * (k * H0)) = 240 * k * (4 * D * H0) := by ring
      omega
    have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < D)
    have h3 : k * (2 * (H0 / 2)) ≤ k * H0 := Nat.mul_le_mul_left _ (by omega)
    have h2z : ((960 * (k * H0) : ℕ) : ℤ) ≤ (ℓ (e β) : ℤ) - L (e β) := by
      have := (hℓe β hβ).1
      push_cast [← Nat.cast_sub this]
      exact_mod_cast h2
    have h3z : (k : ℤ) * (2 * ((H0 / 2 : ℕ) : ℤ)) ≤ (k : ℤ) * H0 := by exact_mod_cast h3
    push_cast at h2z
    have h5 := hτ2 β hβ
    have h6 : (0 : ℤ) ≤ k * H0 := by positivity
    linarith only [h2z, h3z, h5, h6]
  -- total units: the bands have total length `2W`
  have hsum : ∑ β ∈ Finset.range k, τ β = ∑ j ∈ Finset.range (a + 1), costF H' H j := by
    obtain ⟨c00, hcut0, hc00⟩ := layer0Sw hp (2 * H 0) 0 (by omega) (fun _ => 0) (fun _ => le_rfl)
    have hb := sum_bandLen a H hH1100 (cut_of_layer0 H hcut0) W hW
    have hs1 : ∑ j ∈ Finset.range (a + 1), ((4 * H' j + bandLen H c00 j : ℕ) : ℤ) =
        2 * ∑ j ∈ Finset.range (a + 1), costF H' H j := by
      rw [Finset.sum_congr rfl fun j hj => band_cost H' H _ c00 (2 * H 0) rfl hc00
        (by rw [Finset.mem_range] at hj; omega), ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_sv hp, add_zero]
    have hs2 : ∑ j ∈ Finset.range (a + 1), ((4 * H' j + bandLen H c00 j : ℕ) : ℤ) =
        4 * ((SHb + ex : ℕ) : ℤ) + 2 * W := by
      rw [← Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hSumH']; push_cast; ring
    have hs3 : 2 * ∑ β ∈ Finset.range k, τ β = (N : ℤ) - M := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun β hβ => hτ2 β (Finset.mem_range.1 hβ),
        ← sum_long e hem heinj (fun i => (ℓ i : ℤ) - L i)
          (fun i hi hn => by show (ℓ i : ℤ) - L i = 0; rw [hℓ i hi hn]; ring),
        Finset.sum_sub_distrib, hNs, hMs]
      push_cast; ring
    have hs4 : (N : ℤ) - M = 4 * ((SHb + ex : ℕ) : ℤ) + 2 * W := by push_cast; omega
    linarith
  -- allocation, layer zero, positions, preparation
  obtain ⟨chA, κ, hchA, hκ, hτeq⟩ := alloc hp hk hG (costF H' H) hc τ hτ hsum
  obtain ⟨c₀, hcut, hc₀⟩ := layer0Sw hp (2 * H 0) (H0 / 2) (by rw [hH0eq]; omega) κ hκ
  obtain ⟨pe, hpe, hpinj⟩ := positions hC D a (by omega) (fun j => e (chA j))
    (fun j hj => hem _ (hchA j hj)) (fun j hj => heL _ (hchA j hj))
  obtain ⟨Ln, cn, Rn, pos, u, v, hCn, hLn, hpos, -, hinjp⟩ :=
    prepAll hC a D (fun j => e (chA j)) pe H' (fun j => 2 * (a - j) + 1)
      (fun j => -Pw a (fun j => 2 * H j) j) (fun j hj => hem _ (hchA j hj))
      (fun j hj => ⟨(hpe j hj).1, (hpe j hj).2.1⟩) (fun j hj => (hpe j hj).2.2) hpinj
      (fun j hj => ⟨show (2 * (a - j) + 1) % 2 = 1 by omega, show 2 * (a - j) + 1 ≤ D by omega⟩)
      hprep (a + 1) le_rfl
  have hLn1 : ∀ i, 1 ≤ Ln i := fun i => by rw [hLn i]; have := hL1 i; omega
  have hvM : ∀ j ≤ a, v j ≤ M + 4 * ∑ k ∈ Finset.range (a + 1), H' k := by
    intro j hj
    obtain ⟨hpl, hor, -⟩ := hpos j (by omega)
    have hm := hem _ (hchA j hj)
    rcases hor with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [← h2]; exact hCn.label_le' hπ hLn1 hm (by omega)
    · rw [← h1]; exact hCn.label_le' hπ hLn1 hm (by omega)
  have h0f : futShift H' a (a + 1) = 0 := by simp [futShift]
  have hxy : ∀ j, ∃ xv yv : ℤ, j ≤ a →
      ((2 * (a - j) + 1 : ℕ) : ℤ) * xv = u j + Pw a (fun j => 2 * H j) j ∧
      ((2 * (a - j) + 1 : ℕ) : ℤ) * yv = v j + Pw a (fun j => 2 * H j) j := by
    intro j
    by_cases hj : j ≤ a
    · obtain ⟨-, -, -, hdu, hdv⟩ := hpos j (by omega)
      rw [h0f] at hdu hdv
      obtain ⟨xv, hxv⟩ := hdu
      obtain ⟨yv, hyv⟩ := hdv
      exact ⟨xv, yv, fun _ => ⟨by linarith, by linarith⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose x y hxyd using hxy
  have hAex : ∀ j, ∃ A : ℤ, j ≤ a → 79 * (H j : ℤ) ≤ 100 * A ∧ 100 * A ≤ 81 * (H j : ℤ) ∧
      (A + (y j + 1)) % 2 = 0 := by
    intro j
    by_cases hj : j ≤ a
    · obtain ⟨A, h1, h2, h3⟩ := chooseA (H := H j) (by have := hH1100 j hj; omega) (y j + 1)
      exact ⟨A, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using hAex
  have hPwb : ∀ i, 1 ≤ i → i ≤ a →
      (fun j => 2 * H j) i = 2 * (Y * (600 * D + 1) ^ (a - i)) := by
    intro i hi _
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
    show 2 * H (r + 1) = _
    rw [hHs r]
  have hMp : M + 4 * ∑ k ∈ Finset.range (a + 1), H' k ≤ Mb + 4 * D := by
    rw [hSumH']; omega
  have hloc : ∀ j ≤ a, LocOK (x j) (y j) (H j) 1 (A j) := by
    intro j hj
    obtain ⟨-, -, huv, -, -⟩ := hpos j (by omega)
    obtain ⟨hx1, hy1⟩ := hxyd j hj
    have hl : (1 : ℤ) ≤ ((2 * (a - j) + 1 : ℕ) : ℤ) := by push_cast; omega
    have hP0 : 0 ≤ Pw a (fun j => 2 * H j) j := Pw_nonneg a _ (a - j) j (by omega)
    have hPb := P_bound hD (by omega : 1 ≤ Y) (fun j => 2 * H j) hPwb (a - j) j (by omega)
    have hHjz : ((Y * (600 * D + 1) ^ (a - j) : ℕ) : ℤ) ≤ H j := by exact_mod_cast hHj j hj
    have hYz : ((Y : ℕ) : ℤ) ≤ ((Y * (600 * D + 1) ^ (a - j) : ℕ) : ℤ) := by exact_mod_cast hYK _
    push_cast at hHjz hYz
    have hvz : (v j : ℤ) ≤ ((Mb + 4 * D : ℕ) : ℤ) := by exact_mod_cast le_trans (hvM j hj) hMp
    have hYv : ((100 * (Mb + 4 * D + 10) : ℕ) : ℤ) = Y := by exact_mod_cast hY.symm
    push_cast at hvz hYv
    have huvz : (u j : ℤ) < v j := by exact_mod_cast huv
    have hu0 : (0 : ℤ) ≤ u j := by positivity
    have hl0 : (0 : ℤ) < ((2 * (a - j) + 1 : ℕ) : ℤ) := by linarith only [hl]
    have hxnn : 0 ≤ x j :=
      le_of_mul_le_mul_left (by rw [mul_zero, hx1]; linarith only [hu0, hP0]) hl0
    have hxy' : x j < y j :=
      lt_of_mul_lt_mul_left (by rw [hx1, hy1]; linarith only [huvz]) hl0.le
    have hyle : y j ≤ v j + Pw a (fun j => 2 * H j) j := by
      rw [← hy1]; exact le_mul_of_one_le_left (by linarith only [hxnn, hxy']) hl
    exact ⟨hxnn, hxy', by linarith only [hyle, hvz, hPb, hHjz, hYz, hYv], le_rfl,
      by linarith only [hxy'], (hA j hj).1, (hA j hj).2.1, by have := (hA j hj).2.2; omega⟩
  have hstr : ∀ j ≤ a, str a j = ((2 * (a - j) + 1 : ℕ) : ℤ) := fun j _ => by
    simp only [str]; push_cast; ring
  have hu : ∀ j ≤ a, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + x j) = W + u j := by
    intro j hj
    have h1 := (hxyd j hj).1
    simp only [Pw] at h1
    rw [hW]
    rw [hstr j hj] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination h1
  have hv : ∀ j ≤ a, org a (fun j => 2 * H j) j + str a j * (2 * (H j : ℤ) + y j) = W + v j := by
    intro j hj
    have h1 := (hxyd j hj).2
    simp only [Pw] at h1
    rw [hW]
    rw [hstr j hj] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination h1
  obtain ⟨L', c', hC', hL'⟩ := final hCn a H (cut_of_layer0 H hcut) x y (fun _ => 1) A hloc W hW
    (fun j => e (chA j)) pos u v (fun j hj => hem _ (hchA j hj)) hu hv hvM
    (fun j hj => ⟨(hpos j (by omega)).1, (hpos j (by omega)).2.1⟩) hinjp
  have hMpN : 2 * W + (M + 4 * ∑ k ∈ Finset.range (a + 1), H' k) = N := by
    rw [hSumH']; omega
  rw [hMpN] at hC'
  refine ⟨c', Rn + W, hC'.congrL hπ fun i hi => ?_⟩
  rw [hL' i, hLn i]
  by_cases hie : ∃ β < k, e β = i
  · obtain ⟨β, hβ, rfl⟩ := hie
    have hsumeq : ((∑ j ∈ Finset.range (a + 1), (if e (chA j) = e β then 4 * H' j else 0) : ℕ) : ℤ) +
        ((∑ j ∈ Finset.range (a + 1), (if e (chA j) = e β then bandLen H c₀ j else 0) : ℕ) : ℤ) =
        2 * τ β := by
      rw [hτeq β hβ, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≤ a := by rw [Finset.mem_range] at hj; omega
      by_cases hc : chA j = β
      · have he' : e (chA j) = e β := by rw [hc]
        rw [if_pos he', if_pos he', if_pos hc]
        have := band_cost H' H κ c₀ (2 * H 0) rfl hc₀ hja
        push_cast at this ⊢
        linarith
      · have he' : e (chA j) ≠ e β := fun h => hc (heinj _ (hchA j hja) _ hβ h)
        rw [if_neg he', if_neg he', if_neg hc]
        simp
    have := hτ2 β hβ
    have := (hℓe β hβ).1
    omega
  · push_neg at hie
    have hz : ∀ j ∈ Finset.range (a + 1), e (chA j) ≠ i := fun j hj =>
      hie _ (hchA j (by rw [Finset.mem_range] at hj; omega))
    rw [Finset.sum_eq_zero fun j hj => if_neg (hz j hj),
      Finset.sum_eq_zero fun j hj => if_neg (hz j hj), hℓ i hi hie, add_zero, add_zero]

/-- Chain lengths for the starting tree: long chains cut to `2D + (ℓ - 2D) % 4`. -/
noncomputable def trimL (k D : ℕ) (e ℓ : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if ∃ β < k, e β = i then 2 * D + (ℓ i - 2 * D) % 4 else ℓ i

/-- **Class 1 core.** A skeleton `π` with chain lengths `ℓ`, whose chain `0 = e 0` and the other long
chains `e β` are long enough, has a graceful chain labelling. -/
theorem chainsCore {m : ℕ} {π ℓ : ℕ → ℕ} (hπ : ∀ i, π i ≤ i) (hℓ1 : ∀ i, 1 ≤ ℓ i) (hm : 1 ≤ m)
    {a p D k X N : ℕ} (hp : 2 * a + 1 = 5 * p) (hD : 2 * a + 1 = D) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (hG : 24 * (k - 1) < p)
    (e : ℕ → ℕ) (hem : ∀ β < k, e β < m) (he0 : e 0 = 0)
    (heinj : ∀ β < k, ∀ β' < k, e β = e β' → β = β')
    (hNs : N = ∑ i ∈ Finset.range m, ℓ i)
    (hX : 256 * (2 * (2048 ^ m * (2 + ∑ i ∈ Finset.range m, (trimL k D e ℓ i + 1))) + D + 1) +
      D + 10 ≤ X)
    (hNX : 7500 * D ^ 2 * 401 ^ (a + 1) * (600 * D + 1) ^ a * X ≤ N)
    (hlong : ∀ β < k, 240 * k * N + D * X ≤ D * ℓ (e β)) :
    ∃ c R, IsChains m π ℓ c R N := by
  classical
  have hlg : ∀ i, (∃ β < k, e β = i) → trimL k D e ℓ i = 2 * D + (ℓ i - 2 * D) % 4 :=
    fun i h => by simp only [trimL, if_pos h]
  have hsh : ∀ i, ¬ (∃ β < k, e β = i) → trimL k D e ℓ i = ℓ i :=
    fun i h => by simp only [trimL, if_neg h]
  have htr1 : ∀ i, 1 ≤ trimL k D e ℓ i := by
    intro i
    by_cases h : ∃ β < k, e β = i
    · rw [hlg i h]; omega
    · rw [hsh i h]; exact hℓ1 i
  obtain ⟨L, c, R, M, hC, hL0, hL0m, hLi, hM⟩ := start hπ htr1 hm D (ℓ 0)
  have hXge : ∀ β < k, X ≤ ℓ (e β) := fun β hβ => by
    have := hlong β hβ
    have h1 : D * X ≤ D * ℓ (e β) := by omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hMX : M + D + 10 ≤ X := by omega
  have h2DX : 2 * D + 4 ≤ X := by omega
  have hLM : ∀ i < m, L i ≤ M := fun i hi => by
    rw [hC.card_eq]
    exact Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  -- every long chain: `L ≤ ℓ` and `ℓ - L ≡ 0 (mod 4)`
  have hlong4 : ∀ β < k, L (e β) ≤ ℓ (e β) ∧ 4 ∣ ℓ (e β) - L (e β) := by
    intro β hβ
    have hl := hXge β hβ
    by_cases h0 : e β = 0
    · have := hLM _ (hem β hβ)
      rw [h0] at hl this ⊢
      refine ⟨by omega, ?_⟩
      exact (Nat.modEq_iff_dvd' (by omega)).1 hL0m
    · rw [hLi _ h0, hlg _ ⟨β, hβ, rfl⟩]
      refine ⟨by omega, ?_⟩
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have hL1 : ∀ i, 1 ≤ L i := by
    intro i
    by_cases h0 : i = 0
    · rw [h0]; omega
    · rw [hLi i h0]; exact htr1 i
  have hshort : ∀ i < m, (∀ β < k, e β ≠ i) → ℓ i = L i := by
    intro i hi hn
    have h0 : i ≠ 0 := fun h => hn 0 hk (by rw [he0, h])
    rw [hLi i h0, hsh i (fun ⟨β, hβ, h⟩ => hn β hβ h)]
  have hdiff : (N : ℤ) - M = ∑ β ∈ Finset.range k, ((ℓ (e β) : ℤ) - L (e β)) := by
    rw [← sum_long e hem heinj (fun i => (ℓ i : ℤ) - L i)
      (fun i hi hn => by show (ℓ i : ℤ) - L i = 0; rw [hshort i hi hn]; ring),
      Finset.sum_sub_distrib, hNs, hC.card_eq]
    push_cast; ring
  have hMN : M ≤ N := by
    have : (0 : ℤ) ≤ ∑ β ∈ Finset.range k, ((ℓ (e β) : ℤ) - L (e β)) :=
      Finset.sum_nonneg fun β hβ => by
        have := (hlong4 β (Finset.mem_range.1 hβ)).1; omega
    omega
  have h4 : 4 ∣ N - M := by
    have : (4 : ℤ) ∣ (N : ℤ) - M := by
      rw [hdiff]
      refine Finset.dvd_sum fun β hβ => ?_
      obtain ⟨h1, q, hq⟩ := hlong4 β (Finset.mem_range.1 hβ)
      exact ⟨q, by omega⟩
    obtain ⟨q, hq⟩ := this
    exact ⟨q.toNat, by omega⟩
  have heL : ∀ β < k, 2 * D ≤ L (e β) := by
    intro β hβ
    by_cases h0 : e β = 0
    · rw [h0]; exact hL0
    · rw [hLi _ h0, hlg _ ⟨β, hβ, rfl⟩]; omega
  have hℓe : ∀ β < k, L (e β) ≤ ℓ (e β) ∧ 2 ∣ ℓ (e β) - L (e β) := fun β hβ =>
    ⟨(hlong4 β hβ).1, dvd_trans ⟨2, rfl⟩ (hlong4 β hβ).2⟩
  exact core_of_start hC hπ hL1 hp hD ha hk hG e hem heL heinj ℓ hshort hℓe hNs h4 hMN hMX hNX
    hlong

end LargeTrees.BoundedSkeleton

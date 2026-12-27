import Mathlib

/-!
# Class 4: the constants chosen first

Absolute numbers: `r₁ = 1/50`, `ρ₁ = 10⁻⁷`, `q' = 10⁻²⁸`, `η = 10⁻³⁰`, `r₀ = 10⁻³⁰/4`, `θ` in `[10⁻¹⁴/2, 10⁻¹⁴]`, `q = 500`, `L = 108000*1022`.
The share `a` of the strings has to be this small: `Bal` gives `g ≤ |V 1|`, and `g θ = 28 L |An|`.
**`pre4_scaled`**: the constants of `Pre4` exist, with a scale; **`mid4_exists`**: those of `Mid4` for all bounds of the rows; `scales_small`: number of scales.
-/

noncomputable section
namespace LargeTrees.LongChains
/-- **Constants that do not depend on the bounds of the rows.** `ρ₁`: coarse loss, `ρ₂`: fine loss, `β`: share of the finish, `X₀, X₁`: profile, `u`: length of the strings. -/
structure Pre4 (kB U₀ U₁ u m : ℕ) (ρ c₁ β ρ₁ ρ₂ X₀ X₁ : ℝ) : Prop where
  kB1 : 1 ≤ kB
  U01 : U₀ + 10^22 ≤ U₁
  ρ0 : 0 < ρ
  c0 : 0 < c₁
  β0 : 0 < β
  β1 : β ≤ 1
  b1 : 300*((kB:ℝ)+2)^2*β < c₁
  b2 : 300*((kB:ℝ)+2)^2*β ≤ ρ/6
  r1 : ρ₁ = 1/10^7
  r20 : 0 < ρ₂
  r21 : ρ₂ ≤ 1/10^66
  r22 : ρ₂ ≤ β/1000
  m1 : 10^30 ≤ (m:ℝ)
  x1 : 40*((m:ℝ)+1) ≤ X₀
  x2 : X₀ < X₁
  ln : ∀ x : ℝ, 1 ≤ x → x ≤ X₀ + 1 → 0 ≤ Real.log x / Real.log (X₁/X₀) ∧ Real.log x / Real.log (X₁/X₀) ≤ ρ₂/1000
  u1 : 2*X₁ + 3 ≤ ρ₂/48*(20*u)
  u2 : 3 ≤ β*u
  u3 : 10^15*(2*(m:ℝ)+1) ≤ u

/-- **Constants that depend on the bounds of the rows** (`r`, `W`, `yc`): numbers of windows `n, Nl, Nb`, fine error `εD`, first late scale `j₀`. -/
structure Mid4 (u r W yc n Nl Nb T₁ j₀ : ℕ) (β ρ₂ εD : ℝ) : Prop where
  n1 : 10^10 ≤ n
  N1 : Nl ≤ n
  N2 : Nb ≤ n
  nl : 60 < Nl*(ρ₂/100)
  nb : 20*(u:ℝ) + 6 ≤ Nb*(ρ₂/100)
  e0 : 0 < εD
  e1 : εD ≤ 1/10^19
  e2 : 8*Nl*εD ≤ ρ₂/100
  e3 : Nb*εD ≤ ρ₂/100
  e4 : 100*(n*W*εD) ≤ β
  j1 : T₁ ≤ 2^j₀
  j2 : 2*10^6 ≤ ρ₂^2*2^j₀
  j3 : 120*Nl*(1 + (yc:ℝ)) ≤ ρ₂/100*2^j₀

/-- The constants with a scale `s`: `β` and `1/m` are small against `s`, and `ρ₂` against `(β s)²`; the small terms of the profile also against a number `rt`. -/
theorem pre4_rt {kB rt : ℕ} (U₀ : ℕ) {ρ c₁ s : ℝ} (hk : 1 ≤ kB) (h0 : 0 < ρ) (h1 : 0 < c₁) (s0 : 0 < s) (s1 : s ≤ 1) (hr : 1 ≤ rt) : ∃ (β ρ₂ X₀ X₁ : ℝ) (u m : ℕ), Pre4 kB U₀ (U₀ + 10^22) u m ρ c₁ β (1/10^7) ρ₂ X₀ X₁ ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ 10^30*(rt:ℝ)^2 ≤ (m:ℝ)*s ∧ β ≤ s/10^30 ∧
    (∀ x : ℝ, 1 ≤ x → x ≤ X₀ + 1 → rt*(Real.log x / Real.log (X₁/X₀)) ≤ ρ₂/10^5) ∧ 10^5 ≤ m*ρ₂ ∧ 10^15*(2*(m:ℝ)+1)*rt ≤ u := by
  have rR : (1:ℝ) ≤ rt := by exact_mod_cast hr
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 300*((kB:ℝ)+2)^2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (s/10^30) (min (c₁/(2*K)) (ρ/(6*K))) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have βs : β ≤ s/10^30 := by rw [hβ]; exact min_le_left _ _
  have β1 : β ≤ 1 := by linarith only [βs, s1]
  have β2 : K*β < c₁ := by
    have h : β ≤ c₁/(2*K) := by rw [hβ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity)).1 h
    linarith only [h2, h1]
  have β3 : K*β ≤ ρ/6 := by
    have h : β ≤ ρ/(6*K) := by rw [hβ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity)).1 h
    linarith only [h2]
  obtain ⟨ρ₂, hρ⟩ : ∃ ρ₂ : ℝ, ρ₂ = min ((β*s)^2/10^66) (β/1000) := ⟨_, rfl⟩
  have r0 : 0 < ρ₂ := by rw [hρ]; exact lt_min (by positivity) (by positivity)
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, (10:ℝ)^30*rt^2/s + 10^5/ρ₂ ≤ m := exists_nat_ge _
  have hmr : (10:ℝ)^30*rt^2 ≤ (m:ℝ)*s := (div_le_iff₀ s0).1 (by linarith only [hm', (by positivity : 0 ≤ 10^5/ρ₂)])
  have hmρ : (10:ℝ)^5 ≤ (m:ℝ)*ρ₂ := (div_le_iff₀ r0).1 (by linarith only [hm', (by positivity : 0 ≤ (10:ℝ)^30*rt^2/s)])
  have hms : (10:ℝ)^30 ≤ (m:ℝ)*s := le_trans (by linarith only [one_le_pow₀ (n := 2) rR]) hmr
  have hm : (10:ℝ)^30 ≤ m := hms.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) s1)
  have sr : ρ₂ ≤ (β*s)^2/10^66 := by rw [hρ]; exact min_le_left _ _
  have s2 : (β*s)^2 ≤ 1 := pow_le_one₀ (by positivity) (mul_le_one₀ β1 s0.le s1)
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = 40*((m:ℝ)+1) := ⟨_, rfl⟩
  have X1 : 1 ≤ X₀ := by rw [hX]; linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have X0 : 0 < X₀ := one_pos.trans_le X1
  have l0 : 0 < Real.log (X₀+1) := Real.log_pos (by linarith only [X0])
  have e0 : 0 < Real.log (X₀+1) / (ρ₂/(10^5*rt)) := by positivity
  obtain ⟨X₁, hX1⟩ : ∃ X₁ : ℝ, X₁ = X₀*Real.exp (Real.log (X₀+1) / (ρ₂/(10^5*rt))) := ⟨_, rfl⟩
  have hL : Real.log (X₁/X₀) = Real.log (X₀+1) / (ρ₂/(10^5*rt)) := by rw [hX1, mul_div_cancel_left₀ _ X0.ne', Real.log_exp]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (2*X₁+3)/(ρ₂/48*20) + 3/β + 10^15*(2*(m:ℝ)+1)*rt ≤ u := exists_nat_ge _
  have X2 : X₀ < X₁ := by rw [hX1]; exact lt_mul_of_one_lt_right X0 (Real.one_lt_exp_iff.2 e0)
  have p1 : 0 ≤ (2*X₁+3)/(ρ₂/48*20) := div_nonneg (by linarith only [X2, X0]) (by positivity)
  have p2 : 0 ≤ 3/β := by positivity
  have p3 : (0:ℝ) ≤ 10^15*(2*(m:ℝ)+1)*rt := by positivity
  have ur : 10^15*(2*(m:ℝ)+1)*rt ≤ u := by linarith only [hu, p1, p2]
  have ln (x : ℝ) (x1 : 1 ≤ x) (x2 : x ≤ X₀+1) : 0 ≤ Real.log x / Real.log (X₁/X₀) ∧ rt*(Real.log x / Real.log (X₁/X₀)) ≤ ρ₂/10^5 := by
    rw [hL]
    refine ⟨div_nonneg (Real.log_nonneg x1) e0.le, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ e0, show ρ₂/10^5*(Real.log (X₀+1) / (ρ₂/(10^5*rt))) = rt*Real.log (X₀+1) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [x1]) x2) (by linarith only [rR])
  refine ⟨β, ρ₂, X₀, X₁, u, m, ⟨hk, le_rfl, h0, h1, β0, β1, by rw [← hK]; exact β2, by rw [← hK]; exact β3, rfl, r0, by linarith only [sr, s2], by rw [hρ]; exact min_le_right _ _, hm, hX.ge, X2, fun x x1 x2 => ⟨(ln x x1 x2).1, ((le_mul_of_one_le_left (ln x x1 x2).1 rR).trans (ln x x1 x2).2).trans (by linarith only [r0])⟩, ?_, ?_, (le_mul_of_one_le_right (by positivity) rR).trans ur⟩, sr, hmr, βs, fun x x1 x2 => (ln x x1 x2).2, hmρ, ur⟩
  · have h := (div_le_iff₀ (by positivity : 0 < ρ₂/48*20)).1 (show (2*X₁+3)/(ρ₂/48*20) ≤ u by linarith only [hu, p2, p3])
    linarith only [h]
  · have h := (div_le_iff₀ β0).1 (show 3/β ≤ u by linarith only [hu, p1, p3])
    linarith only [h]

theorem pre4_scaled {kB : ℕ} (U₀ : ℕ) {ρ c₁ s : ℝ} (hk : 1 ≤ kB) (h0 : 0 < ρ) (h1 : 0 < c₁) (s0 : 0 < s) (s1 : s ≤ 1) : ∃ (β ρ₂ X₀ X₁ : ℝ) (u m : ℕ), Pre4 kB U₀ (U₀ + 10^22) u m ρ c₁ β (1/10^7) ρ₂ X₀ X₁ ∧ ρ₂ ≤ (β*s)^2/10^66 ∧ 10^30 ≤ (m:ℝ)*s ∧ β ≤ s/10^30 := by
  obtain ⟨β, ρ₂, X₀, X₁, u, m, h, h2, h3, h4, -⟩ := pre4_rt U₀ hk h0 h1 s0 s1 le_rfl
  exact ⟨β, ρ₂, X₀, X₁, u, m, h, h2, by simpa using h3, h4⟩

theorem mid4_exists {u r W yc : ℕ} {β ρ₂ : ℝ} (β0 : 0 < β) (r0 : 0 < ρ₂) : ∃ (n Nl Nb : ℕ) (εD : ℝ), 0 < εD ∧ ∀ T₁ : ℕ, ∃ j₀ : ℕ, Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD := by
  obtain ⟨Nl, h1⟩ := exists_nat_gt (60/(ρ₂/100))
  obtain ⟨Nb, h2⟩ := exists_nat_gt ((20*(u:ℝ)+6)/(ρ₂/100))
  obtain ⟨n, hn⟩ : ∃ n, n = 10^10 + Nl + Nb := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 8*Nl + Nb + 100*(n*W) + 1 := ⟨_, rfl⟩
  have S1 : 0 < S := by rw [hS]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (1/10^19) (min (ρ₂/100) β) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min (by positivity) (lt_min (by positivity) β0)
  have key : ∀ x : ℝ, x ≤ S → x*(μ/S) ≤ μ := fun x hx => by
    rw [← mul_div_assoc, div_le_iff₀ S1, mul_comm]; exact mul_le_mul_of_nonneg_left hx μ0.le
  have a0 : (0:ℝ) ≤ Nl := Nat.cast_nonneg _
  have a1 : (0:ℝ) ≤ Nb := Nat.cast_nonneg _
  have a2 : (0:ℝ) ≤ (n:ℝ)*W := by positivity
  have m1 : μ ≤ 1/10^19 := by rw [hμ]; exact min_le_left _ _
  have m2 : μ ≤ ρ₂/100 := by rw [hμ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have m3 : μ ≤ β := by rw [hμ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨n, Nl, Nb, μ/S, by positivity, fun T₁ => ?_⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀ : ℕ, (T₁:ℝ) + 2*10^6/ρ₂^2 + 120*Nl*(1+(yc:ℝ))/(ρ₂/100) < 2^j₀ := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((T₁:ℝ) + 2*10^6/ρ₂^2 + 120*Nl*(1+(yc:ℝ))/(ρ₂/100))
    exact ⟨k, hk.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
  have p1 : 0 ≤ 2*10^6/ρ₂^2 := by positivity
  have p2 : 0 ≤ 120*Nl*(1+(yc:ℝ))/(ρ₂/100) := by positivity
  have p3 : (0:ℝ) ≤ T₁ := Nat.cast_nonneg _
  refine ⟨j₀, by omega, by omega, by omega, (div_lt_iff₀ (by positivity)).1 h1, ((div_lt_iff₀ (by positivity)).1 h2).le, by positivity, ?_, (key _ (by linarith only [hS, a1, a2])).trans m2, (key _ (by linarith only [hS, a0, a2])).trans m2, ?_, ?_, ?_, ?_⟩
  · have := key 1 (by linarith only [hS, a0, a1, a2]); linarith only [this, m1]
  · have := key (100*(n*W)) (by linarith only [hS, a0, a1]); linarith only [this, m3]
  · have h : (T₁:ℝ) < 2^j₀ := by linarith only [hj, p1, p2]
    exact_mod_cast h.le
  · have h := (div_le_iff₀ (by positivity : 0 < ρ₂^2)).1 (show 2*10^6/ρ₂^2 ≤ 2^j₀ by linarith only [hj, p2, p3]); linarith only [h]
  · have h := (div_le_iff₀ (by positivity : 0 < ρ₂/100)).1 (show 120*Nl*(1+(yc:ℝ))/(ρ₂/100) ≤ 2^j₀ by linarith only [hj, p1, p3]); linarith only [h]

/-- **Two errors.** `εB` (late bundles, at most `Wb` packets each) is chosen before the size `r`, `W` of the main rows, `εD` (families) after it. -/
theorem mid4_two {u : ℕ} {β ρ₂ : ℝ} (β0 : 0 < β) (r0 : 0 < ρ₂) (Wb : ℕ) : ∃ (n Nl Nb : ℕ) (εB : ℝ), 0 < εB ∧ ∀ r W yc : ℕ, ∃ εD : ℝ, 0 < εD ∧ 2*εD ≤ εB ∧ ∀ T₁ : ℕ, ∃ j₀ : ℕ, Mid4 u r W yc n Nl Nb T₁ j₀ β ρ₂ εD ∧ Mid4 u r Wb yc n Nl Nb T₁ j₀ β ρ₂ εB := by
  obtain ⟨n, Nl, Nb, εB, e0, h⟩ := mid4_exists (u := u) (r := 0) (W := Wb) (yc := 0) β0 r0
  refine ⟨n, Nl, Nb, εB, e0, fun r W yc => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (εB/2) (β/(100*(n*W)+1)) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by positivity)
  have d1 : δ ≤ εB/2 := by rw [hδ]; exact min_le_left _ _
  have d2 : δ*(100*(n*W)+1) ≤ β := by rw [← le_div_iff₀ (by positivity), hδ]; exact min_le_right _ _
  refine ⟨δ, d0, by linarith only [d1], fun T₁ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (120*Nl*(1+(yc:ℝ))/(ρ₂/100))
  obtain ⟨j₀, Q⟩ := h (T₁ + k)
  have j3 : 120*Nl*(1+(yc:ℝ)) ≤ ρ₂/100*2^j₀ := by
    have h1 : (k:ℝ) ≤ 2^j₀ := by exact_mod_cast (Nat.le_add_left k T₁).trans Q.j1
    exact (div_le_iff₀' (by positivity)).1 (hk.trans h1)
  have j1 := (Nat.le_add_right T₁ k).trans Q.j1
  have d3 : δ ≤ εB := by linarith only [d1, e0]
  exact ⟨j₀, ⟨Q.n1, Q.N1, Q.N2, Q.nl, Q.nb, d0, d3.trans Q.e1, (mul_le_mul_of_nonneg_left d3 (by positivity)).trans Q.e2, (mul_le_mul_of_nonneg_left d3 (by positivity)).trans Q.e3, by linarith only [d2, d0], j1, Q.j2, j3⟩,
    ⟨Q.n1, Q.N1, Q.N2, Q.nl, Q.nb, e0, Q.e1, Q.e2, Q.e3, Q.e4, j1, Q.j2, j3⟩⟩

/-- The number of scales is small against the length. -/
theorem scales_small (C : ℝ) {ε : ℝ} (hC : 0 ≤ C) (h0 : 0 < ε) : ∃ B : ℕ, ∀ mJ H : ℕ, 2^mJ ≤ 4*H → B ≤ H → C*((mJ:ℝ)+1) ≤ ε*H := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (show 0 < ε/(8*(C+1)) by positivity))
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.1 t
  obtain ⟨B, hB⟩ := exists_nat_ge ((C*((n₀:ℝ)+2))/ε)
  refine ⟨B, fun mJ H h1 h2 => ?_⟩
  have h3 : (B:ℝ) ≤ H := Nat.cast_le.2 h2
  have hB' := (div_le_iff₀ h0).1 hB
  have h4 := mul_le_mul_of_nonneg_right h3 h0.le
  rcases le_total mJ (n₀+1) with h5 | h5
  · have h6 : (mJ:ℝ) ≤ n₀+1 := by exact_mod_cast h5
    have h7 := mul_le_mul_of_nonneg_left h6 hC
    linarith only [h7, hB', h4]
  · have h6 := hn mJ (by omega)
    rw [pow_one, div_lt_iff₀ (by positivity)] at h6
    have h7 : (2:ℝ)^mJ ≤ 4*H := by exact_mod_cast h1
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ ε/(8*(C+1)) by positivity)
    have h9 : (mJ:ℝ)*(8*(C+1)) ≤ ε*(4*H) := by
      have := mul_le_mul_of_nonneg_right (h6.le.trans h8) (show 0 ≤ 8*(C+1) by positivity)
      rwa [show ε/(8*(C+1))*(4*(H:ℝ))*(8*(C+1)) = ε*(4*H) by field_simp] at this
    have h10 : (1:ℝ) ≤ mJ := by exact_mod_cast (by omega : 1 ≤ mJ)
    have h11 := mul_le_mul_of_nonneg_left h10 hC
    linarith only [h9, h11, h10]

end LargeTrees.LongChains

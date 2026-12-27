import Mathlib

/-!
# Classes 3/4: two opposite tilts keep the blocks uniform

`x + θψ(x)` and `x - θψ(x)` with a centred window of `2m+1` blocks: together they hit every block `2 + O(θ² + 1/m)` times on average.
-/

open Finset

namespace LargeTrees.LongChains

/-- Slope and curvature bounds for a displacement. -/
structure Disp (ψ : ℝ → ℝ) (lo hi B Λ : ℝ) : Prop where
  B0 : 0 ≤ B
  Λ0 : 0 ≤ Λ
  lohi : lo ≤ hi
  zlo : ψ lo = 0
  zhi : ψ hi = 0
  size : ∀ x, lo ≤ x → x ≤ hi → |ψ x| ≤ B
  lip : ∀ x y, |ψ x - ψ y| ≤ |x - y|
  curv : ∀ x y u, |(ψ (x+u) - ψ x) - (ψ (y+u) - ψ y)| ≤ Λ * |u| * |x - y|

variable {ψ : ℝ → ℝ} {lo hi B Λ θ : ℝ}

/-- `x + θψ(x)` is increasing with slope in `[1-θ, 1+θ]`. -/
theorem Disp.mono (h : Disp ψ lo hi B Λ) (h0 : 0 ≤ θ) {x y : ℝ} (hxy : x ≤ y) (s : ℝ) (hs : |s| = 1) :
    (1-θ)*(y-x) ≤ (y + s*θ*ψ y) - (x + s*θ*ψ x) ∧ (y + s*θ*ψ y) - (x + s*θ*ψ x) ≤ (1+θ)*(y-x) := by
  have h1 := h.lip y x
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h1
  have h2 : |s*θ*(ψ y - ψ x)| ≤ θ*(y-x) := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h1 h0
  have h3 := abs_le.1 h2
  constructor <;> nlinarith [h3.1, h3.2]

theorem Disp.lt_iff (h : Disp ψ lo hi B Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (s : ℝ) (hs : |s| = 1) (p q : ℝ) : p + s*θ*ψ p < q + s*θ*ψ q ↔ p < q := by
  constructor
  · intro hpq; by_contra hc
    have := (h.mono h0 (not_lt.1 hc) s hs).1
    nlinarith [not_lt.1 hc]
  · intro hpq
    have := (h.mono h0 hpq.le s hs).1
    nlinarith

/-- Every value between the ends is attained between the ends. -/
theorem Disp.pre (h : Disp ψ lo hi B Λ) (s : ℝ) {a : ℝ} (ha : lo ≤ a) (ha' : a ≤ hi) : ∃ x, lo ≤ x ∧ x ≤ hi ∧ x + s*θ*ψ x = a := by
  have hc : Continuous ψ := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact h.lip x y).continuous
  have hc' : ContinuousOn (fun x => x + s*θ*ψ x) (Set.Icc lo hi) := (continuous_id.add (continuous_const.mul hc)).continuousOn
  obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc h.lohi hc' (show a ∈ Set.Icc _ _ from ⟨by simpa [h.zlo] using ha, by simpa [h.zhi] using ha'⟩)
  exact ⟨x, hx.1, hx.2, hxa⟩

/-- **Opposite tilts.** The two preimages of an interval have total length twice its length, up to a factor `1 + O(θ²)`. -/
theorem Disp.pair (h : Disp ψ lo hi B Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {a b x x' z z' : ℝ} (hab : a ≤ b) (hxl : lo ≤ x) (hxh : x ≤ hi) (hzl : lo ≤ z) (hzh : z ≤ hi)
    (ha : x + θ*ψ x = a) (hb : x' + θ*ψ x' = b) (ha' : z - θ*ψ z = a) (hb' : z' - θ*ψ z' = b) :
    |(x' - x) + (z' - z) - 2*(b-a)| ≤ (4 + 4*Λ*B)*θ^2*(b-a) := by
  have hx : x ≤ x' := by
    by_contra hc
    have := (h.mono h0 (not_le.1 hc).le 1 (by norm_num)).1
    nlinarith [not_le.1 hc]
  have hz : z ≤ z' := by
    by_contra hc
    have := (h.mono h0 (not_le.1 hc).le (-1) (by norm_num)).1
    nlinarith [not_le.1 hc]
  have e1 := h.mono h0 hx 1 (by norm_num)
  have e2 := h.mono h0 hz (-1) (by norm_num)
  have u1 : x' - x ≤ 2*(b-a) := by nlinarith [e1.1]
  have u2 : z' - z ≤ 2*(b-a) := by nlinarith [e2.1]
  -- the increments differ by `O(θ)`
  have d1 : |(x'-x) - (z'-z)| ≤ 4*θ*(b-a) := by
    have p1 := abs_le.1 ((h.lip x' x).trans_eq (abs_of_nonneg (sub_nonneg.2 hx)))
    have p2 := abs_le.1 ((h.lip z' z).trans_eq (abs_of_nonneg (sub_nonneg.2 hz)))
    have q : (x'-x) - (z'-z) = -θ*((ψ x' - ψ x) + (ψ z' - ψ z)) := by linarith
    rw [q, abs_mul, abs_neg, abs_of_nonneg h0]
    have : |(ψ x' - ψ x) + (ψ z' - ψ z)| ≤ 4*(b-a) := abs_le.2 ⟨by linarith [p1.1, p2.1], by linarith [p1.2, p2.2]⟩
    calc θ * _ ≤ θ*(4*(b-a)) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have d2 : |x - z| ≤ 2*θ*B := by
    have p1 := abs_le.1 (h.size x hxl hxh); have p2 := abs_le.1 (h.size z hzl hzh)
    have q : x - z = -θ*(ψ x + ψ z) := by linarith
    rw [q, abs_mul, abs_neg, abs_of_nonneg h0]
    have : |ψ x + ψ z| ≤ 2*B := abs_le.2 ⟨by linarith [p1.1, p2.1], by linarith [p1.2, p2.2]⟩
    calc θ * _ ≤ θ*(2*B) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have q : (x' - x) + (z' - z) - 2*(b-a) = -θ*((ψ x' - ψ x) - (ψ z' - ψ z)) := by linarith
  -- compare over the same increment
  have c1 := h.curv x z (x'-x)
  rw [add_sub_cancel, abs_of_nonneg (sub_nonneg.2 hx)] at c1
  have c2 := h.lip (z + (x'-x)) z'
  rw [show z + (x'-x) - z' = (x'-x) - (z'-z) by ring] at c2
  have hB := h.B0; have hΛ := h.Λ0
  have c3 : Λ*(x'-x)*|x-z| ≤ Λ*(2*(b-a))*(2*θ*B) := mul_le_mul (mul_le_mul_of_nonneg_left u1 hΛ) d2 (abs_nonneg _) (mul_nonneg hΛ (by linarith))
  have key : |(ψ x' - ψ x) - (ψ z' - ψ z)| ≤ (4 + 4*Λ*B)*θ*(b-a) := by
    calc |(ψ x' - ψ x) - (ψ z' - ψ z)| = |((ψ x' - ψ x) - (ψ (z + (x'-x)) - ψ z)) + (ψ (z + (x'-x)) - ψ z')| := by congr 1; ring
      _ ≤ _ := abs_add _ _
      _ ≤ Λ*(2*(b-a))*(2*θ*B) + 4*θ*(b-a) := add_le_add (c1.trans c3) (c2.trans d1)
      _ = _ := by ring
  rw [q, abs_mul, abs_neg, abs_of_nonneg h0]
  calc θ * _ ≤ θ*((4 + 4*Λ*B)*θ*(b-a)) := mul_le_mul_of_nonneg_left key h0
    _ = _ := by ring

/-- Integers in a half-open interval. -/
theorem card_Ico_real {a b : ℝ} (hab : a ≤ b) {S : Finset ℤ} (hS : ∀ i : ℤ, i ∈ S ↔ a ≤ i ∧ (i:ℝ) < b) : |(S.card : ℝ) - (b-a)| ≤ 1 := by
  have e : S = Ico ⌈a⌉ ⌈b⌉ := by ext i; rw [hS, mem_Ico, Int.ceil_le, Int.lt_ceil]
  have h := Int.ceil_mono hab
  have h1 : ((S.card : ℕ) : ℝ) = (⌈b⌉:ℝ) - ⌈a⌉ := by
    rw [e, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h)]; push_cast; ring
  rw [h1, abs_le]
  constructor <;> linarith [Int.le_ceil a, Int.ceil_lt_add_one a, Int.le_ceil b, Int.ceil_lt_add_one b]

/-- The tilted positions falling in the window `[a,b)`, both signs together. -/
theorem Disp.window (h : Disp ψ lo hi B Λ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {a b : ℝ} (hab : a ≤ b) (hla : lo ≤ a) (hbh : b ≤ hi) {S S' : Finset ℤ}
    (hS : ∀ i : ℤ, i ∈ S ↔ a ≤ i + θ*ψ i ∧ i + θ*ψ i < b) (hS' : ∀ i : ℤ, i ∈ S' ↔ a ≤ i - θ*ψ i ∧ i - θ*ψ i < b) :
    |(S.card + S'.card : ℝ) - 2*(b-a)| ≤ (4 + 4*Λ*B)*θ^2*(b-a) + 2 := by
  have e1 : ∀ p : ℝ, p + θ*ψ p = p + 1*θ*ψ p := fun p => by ring
  have e2 : ∀ p : ℝ, p - θ*ψ p = p + (-1)*θ*ψ p := fun p => by ring
  obtain ⟨x, hxl, hxh, hx⟩ := h.pre (θ := θ) 1 hla (hab.trans hbh)
  obtain ⟨x', -, -, hx'⟩ := h.pre (θ := θ) 1 (hla.trans hab) hbh
  obtain ⟨z, hzl, hzh, hz⟩ := h.pre (θ := θ) (-1) hla (hab.trans hbh)
  obtain ⟨z', -, -, hz'⟩ := h.pre (θ := θ) (-1) (hla.trans hab) hbh
  have iff₁ := h.lt_iff h0 h1 1 (by norm_num)
  have iff₂ := h.lt_iff h0 h1 (-1) (by norm_num)
  have hxx : x ≤ x' := not_lt.1 fun hc => by have := (iff₁ _ _).2 hc; rw [hx, hx'] at this; linarith
  have hzz : z ≤ z' := not_lt.1 fun hc => by have := (iff₂ _ _).2 hc; rw [hz, hz'] at this; linarith
  have k1 := card_Ico_real hxx (S := S) fun i => by rw [hS, e1, ← hx, ← hx', iff₁, ← not_lt, iff₁, not_lt]
  have k2 := card_Ico_real hzz (S := S') fun i => by rw [hS', e2, ← hz, ← hz', iff₂, ← not_lt, iff₂, not_lt]
  have k3 := h.pair h0 h1 hab hxl hxh hzl hzh (by rw [e1, hx]) (by rw [e1, hx']) (by rw [e2, hz]) (by rw [e2, hz'])
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

/-! ### The displacement used -/

/-- Its slope: `1 - 4x/N` on the left half, mirrored on the right half. -/
noncomputable def slope (N x : ℝ) : ℝ := min 1 (|4*x/N - 2| - 1)

theorem abs_slope (N x : ℝ) : |slope N x| ≤ 1 := abs_le.2 ⟨le_min (by norm_num) (by linarith [abs_nonneg (4*x/N - 2)]), min_le_left _ _⟩

theorem slope_lip {N : ℝ} (hN : 0 < N) (x y : ℝ) : |slope N x - slope N y| ≤ 4/N*|x-y| := by
  have h := abs_min_sub_min_le_max (1:ℝ) (|4*x/N - 2| - 1) 1 (|4*y/N - 2| - 1)
  refine h.trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  have h1 := abs_abs_sub_abs_le (4*x/N - 2) (4*y/N - 2)
  rw [show |4*x/N - 2| - 1 - (|4*y/N - 2| - 1) = |4*x/N - 2| - |4*y/N - 2| by ring]
  refine h1.trans_eq ?_
  rw [show 4*x/N - 2 - (4*y/N - 2) = 4/N*(x-y) by ring, abs_mul, abs_of_pos (by positivity : 0 < 4/N)]

theorem slope_cont {N : ℝ} : Continuous (slope N) := by unfold slope; fun_prop

/-- The displacement. -/
noncomputable def dsp (N x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, slope N t

theorem dsp_sub (N x y : ℝ) : dsp N y - dsp N x = ∫ t in x..y, slope N t :=
  intervalIntegral.integral_interval_sub_left (slope_cont.intervalIntegrable _ _) (slope_cont.intervalIntegrable _ _)

theorem dsp_left {N x : ℝ} (hN : 0 < N) (h0 : 0 ≤ x) (hx : x ≤ N/2) : dsp N x = x*(1 - 2*x/N) := by
  have h : ∀ t ∈ Set.uIcc 0 x, slope N t = 1 - 4/N*t := fun t ht => by
    rw [Set.uIcc_of_le h0] at ht
    have h1 : 4*t/N ≤ 2 := by rw [div_le_iff₀ hN]; linarith [ht.2]
    have h2 : 0 ≤ 4*t/N := div_nonneg (by linarith [ht.1]) hN.le
    rw [slope, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  rw [dsp, intervalIntegral.integral_congr h, intervalIntegral.integral_sub intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem dsp_right {N x : ℝ} (hN : 0 < N) (h0 : N/2 ≤ x) (hx : x ≤ N) : dsp N x = -((N-x)*(1 - 2*(N-x)/N)) := by
  have h : ∀ t ∈ Set.uIcc (N/2) x, slope N t = 4/N*t - 3 := fun t ht => by
    rw [Set.uIcc_of_le h0] at ht
    have h1 : 2 ≤ 4*t/N := by rw [le_div_iff₀ hN]; linarith [ht.1]
    have h2 : 4*t/N ≤ 4 := by rw [div_le_iff₀ hN]; linarith [ht.2]
    rw [slope, abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
  have h1 := dsp_sub N (N/2) x
  rw [dsp_left hN (by linarith) le_rfl, intervalIntegral.integral_congr h, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id] at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  field_simp at h1 ⊢; linarith

theorem dsp_disp {N : ℝ} (hN : 0 < N) : Disp (dsp N) 0 N (N/8) (4/N) where
  B0 := by positivity
  Λ0 := by positivity
  lohi := hN.le
  zlo := by simp [dsp]
  zhi := by rw [dsp_right hN (by linarith) le_rfl]; ring
  size x h0 hx := by
    have q : ∀ y, 0 ≤ y → y ≤ N/2 → |y*(1 - 2*y/N)| ≤ N/8 := fun y hy hy' => by
      have h1 : 2*y/N ≤ 1 := by rw [div_le_one hN]; linarith
      rw [abs_of_nonneg (mul_nonneg hy (by linarith))]
      have h2 : y*(1 - 2*y/N) = N/8 - 2/N*(y - N/4)^2 := by field_simp; ring
      rw [h2]; have : 0 ≤ 2/N*(y - N/4)^2 := by positivity
      linarith
    rcases le_total x (N/2) with h | h
    · rw [dsp_left hN h0 h]; exact q x h0 h
    · rw [dsp_right hN h hx, abs_neg]; exact q _ (by linarith) (by linarith)
  lip x y := by
    rw [dsp_sub, ← one_mul |x - y|, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by rw [Real.norm_eq_abs]; exact abs_slope N t
  curv x y u := by
    have e : ∀ z, dsp N (z+u) - dsp N z = ∫ t in (0:ℝ)..u, slope N (z+t) := fun z => by rw [dsp_sub, intervalIntegral.integral_comp_add_left (slope N) z, add_zero]
    have i : ∀ z, IntervalIntegrable (fun t => slope N (z+t)) MeasureTheory.volume 0 u := fun z => (slope_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [e, e, ← intervalIntegral.integral_sub (i x) (i y), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4/N*|x-y|) fun t _ => ?_).trans_eq (by rw [sub_zero]; ring)
    rw [Real.norm_eq_abs]; exact (slope_lip hN _ _).trans_eq (by rw [add_sub_add_right_eq_sub])

/-- The two displacements: `false` for tilted leaves and connectors, `true` for tilted hub children (`x(1-x/N)/2`, even). -/
noncomputable def slk (c : Bool) (N x : ℝ) : ℝ := cond c (slope (2*N) x/2) (slope N x)
noncomputable def dsk (c : Bool) (N x : ℝ) : ℝ := cond c (dsp (2*N) x/2) (dsp N x)

variable {c : Bool}

theorem abs_slk (c : Bool) (N x : ℝ) : |slk c N x| ≤ 1 := by
  cases c
  · exact abs_slope N x
  · have := abs_le.1 (abs_slope (2*N) x); show |slope (2*N) x/2| ≤ 1; rw [abs_le]; constructor <;> linarith

theorem slk_lip {N : ℝ} (hN : 0 < N) (x y : ℝ) : |slk c N x - slk c N y| ≤ 4/N*|x-y| := by
  cases c
  · exact slope_lip hN x y
  · have h := slope_lip (by linarith : 0 < 2*N) x y
    have h0 : 0 ≤ 4/N*|x-y| := by positivity
    show |slope (2*N) x/2 - slope (2*N) y/2| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show (4:ℝ)/(2*N) = 4/N/2 by rw [mul_comm 2 N, div_div]] at h
    linarith

theorem slk_cont {N : ℝ} : Continuous (slk c N) := by
  cases c
  · exact slope_cont
  · exact slope_cont.div_const 2

theorem dsk_sub (N x y : ℝ) : dsk c N y - dsk c N x = ∫ t in x..y, slk c N t := by
  cases c
  · exact dsp_sub N x y
  · show dsp (2*N) y/2 - dsp (2*N) x/2 = ∫ t in x..y, slope (2*N) t/2
    rw [intervalIntegral.integral_div, ← dsp_sub]; ring

theorem dsk_disp {N : ℝ} (hN : 0 < N) : Disp (dsk c N) 0 N (N/8) (4/N) := by
  cases c
  · exact dsp_disp hN
  · have h := dsp_disp (by linarith : 0 < 2*N)
    have a2 (x : ℝ) : |x/2| = |x|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine ⟨by positivity, by positivity, hN.le, ?_, ?_, fun x h0 h1 => ?_, fun x y => ?_, fun x y u => ?_⟩
    · show dsp (2*N) 0/2 = 0; rw [h.zlo, zero_div]
    · show dsp (2*N) N/2 = 0; rw [dsp_left (by linarith) hN.le (by linarith)]; field_simp
    · show |dsp (2*N) x/2| ≤ _; rw [a2]; linarith [h.size x h0 (by linarith)]
    · show |dsp (2*N) x/2 - dsp (2*N) y/2| ≤ _; rw [← sub_div, a2]; linarith [h.lip x y, abs_nonneg (x-y)]
    · show |(dsp (2*N) (x+u)/2 - dsp (2*N) x/2) - (dsp (2*N) (y+u)/2 - dsp (2*N) y/2)| ≤ _
      rw [← sub_div, ← sub_div, ← sub_div, a2]
      have h1 := h.curv x y u
      have h0 : 0 ≤ 4/N*|u| * |x-y| := by positivity
      rw [show (4:ℝ)/(2*N) = 4/N/2 by rw [mul_comm 2 N, div_div]] at h1
      linarith

/-- **Both tilts together are uniform up to `6θ²` and the ends of the window.** -/
theorem tilt_window {N θ a b : ℝ} (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ N) {S S' : Finset ℤ}
    (hS : ∀ i : ℤ, i ∈ S ↔ a ≤ i + θ*dsk c N i ∧ i + θ*dsk c N i < b) (hS' : ∀ i : ℤ, i ∈ S' ↔ a ≤ i - θ*dsk c N i ∧ i - θ*dsk c N i < b) :
    |(S.card + S'.card : ℝ) - 2*(b-a)| ≤ 6*θ^2*(b-a) + 2 := by
  have h := (dsk_disp hN).window h0 h1 hab ha hb hS hS'
  rwa [show 4 + 4*(4/N)*(N/8) = (6:ℝ) by field_simp; norm_num] at h

/-- **One tilt alone** has density `1 + θτ` (sign `-`): the source of the excess of lengths. -/
theorem tilt_one {N θ a b : ℝ} (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ N) {S : Finset ℤ}
    (hS : ∀ i : ℤ, i ∈ S ↔ a ≤ i - θ*dsk c N i ∧ i - θ*dsk c N i < b) :
    |(S.card : ℝ) - (b-a)*(1 + θ*slk c N a)| ≤ (3*θ^2 + 16*θ*(b-a)/N)*(b-a) + 1 := by
  have h := dsk_disp (c := c) hN
  have e2 : ∀ p : ℝ, p - θ*dsk c N p = p + (-1)*θ*dsk c N p := fun p => by ring
  obtain ⟨z, hzl, hzh, hz⟩ := h.pre (θ := θ) (-1) ha (hab.trans hb)
  obtain ⟨z', -, -, hz'⟩ := h.pre (θ := θ) (-1) (ha.trans hab) hb
  have iff₂ := h.lt_iff h0 h1 (-1) (by norm_num)
  have hzz : z ≤ z' := not_lt.1 fun hc => by have := (iff₂ _ _).2 hc; rw [hz, hz'] at this; linarith
  have k := card_Ico_real hzz (S := S) fun i => by rw [hS, e2, ← hz, ← hz', iff₂, ← not_lt, iff₂, not_lt]
  have m := h.mono h0 hzz (-1) (by norm_num)
  rw [hz, hz'] at m
  have u : z' - z ≤ 2*(b-a) := by nlinarith [m.1]
  have hba : 0 ≤ b - a := by linarith
  have ha1 : |z - a| ≤ θ*(N/8) := by
    rw [show z - a = θ*dsk c N z by linarith, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (h.size z hzl hzh) h0
  -- the slope hardly changes between `a` and the preimages
  have q1 : |(dsk c N z' - dsk c N z) - slk c N a*(z'-z)| ≤ 4/N*(θ*(N/8) + 2*(b-a))*(z'-z) := by
    have e : (dsk c N z' - dsk c N z) - slk c N a*(z'-z) = ∫ t in z..z', (slk c N t - slk c N a) := by
      rw [intervalIntegral.integral_sub (slk_cont.intervalIntegrable _ _) intervalIntegrable_const, ← dsk_sub, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.2 hzz)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hzz] at ht
    rw [Real.norm_eq_abs]
    refine (slk_lip hN t a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc |t - a| = |(t - z) + (z - a)| := by congr 1; ring
      _ ≤ |t - z| + |z - a| := abs_add _ _
      _ ≤ 2*(b-a) + θ*(N/8) := add_le_add (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]) ha1
      _ = _ := by ring
  have q2 : |(z'-z) - (b-a)| ≤ θ*(2*(b-a)) := by
    rw [show (z'-z) - (b-a) = θ*(dsk c N z' - dsk c N z) by linarith, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left ((h.lip z' z).trans (by rw [abs_of_nonneg (by linarith)]; exact u)) h0
  have q3 : |(z'-z) - (b-a)*(1 + θ*slk c N a)| ≤ (3*θ^2 + 16*θ*(b-a)/N)*(b-a) := by
    have e : (z'-z) - (b-a)*(1 + θ*slk c N a) = θ*((dsk c N z' - dsk c N z) - slk c N a*(z'-z)) + θ*slk c N a*((z'-z) - (b-a)) := by
      have : (z'-z) - (b-a) = θ*(dsk c N z' - dsk c N z) := by linarith
      linear_combination this
    have r1 : 4/N*(θ*(N/8) + 2*(b-a))*(z'-z) ≤ 4/N*(θ*(N/8) + 2*(b-a))*(2*(b-a)) := mul_le_mul_of_nonneg_left u (by positivity)
    rw [e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
    have r2 : θ*|slk c N a| * |(z'-z) - (b-a)| ≤ θ*1*(θ*(2*(b-a))) := mul_le_mul (mul_le_mul_of_nonneg_left (abs_slk c N a) h0) q2 (abs_nonneg _) (by linarith)
    have r3 := mul_le_mul_of_nonneg_left (q1.trans r1) h0
    refine (add_le_add r3 r2).trans_eq ?_
    field_simp; ring
  rw [abs_le] at k q3 ⊢
  constructor <;> linarith [k.1, k.2, q3.1, q3.2]

end LargeTrees.LongChains

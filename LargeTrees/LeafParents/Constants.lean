import LargeTrees.LeafParents.SiteLayout
import LargeTrees.Place.LayoutSums
import LargeTrees.Place.TilesSpread

/-!
# Constants

`site_graceful`: with constants chosen in the right order, every large tree with a site is graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Struct
open scoped Classical

theorem mul_le_aux {a b x : ℝ} (h : a ≤ b) (hx : 0 ≤ x) : a*x ≤ b*x := mul_le_mul_of_nonneg_right h hx

set_option maxHeartbeats 2000000 in
/-- **Large trees with a site are graceful.** -/
theorem site_graceful {q d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/300) (hd : 0 < d) (hd1 : d ≤ 1) (hqd : q ≤ d/64) :
    ∃ ρR : ℝ, 0 < ρR ∧ ∀ β : ℝ, 0 < β → β ≤ ρR → ∃ ρS : ℝ, 0 < ρS ∧ ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧
    ∀ (tx L r H Ah : ℕ) (K₀ : ℝ), 1 ≤ r → 0 < K₀ → ∃ (B : ℕ) (θ ν : ℝ), 0 < B ∧ 0 < θ ∧ (H+1)*θ ≤ q ∧ 0 < ν ∧
    ∃ w m₀ : ℕ, 100 ≤ w ∧ ∀ m ≥ m₀, ∀ (E : Env m H) (Cx Tx V ρ : Type) [Fintype Cx] [DecidableEq Cx] [Fintype Tx]
      (X Rz O : Finset (Fin (m+1))) (rep : Fin (m+1) → Fin (m+1)) (A : ℕ) (rm : Fin (m+1) → ρ) (Rr : Finset (Fin (m+1)))
      (nb : Fin (m+1) → Fin (m+1)) (e : Cx → V → Fin (m+1)) (cr : Cx → ρ) (D₀ : Finset (Fin (m+1))) (μ : Fin (m+1) → Fin (m+1))
      (J₀ Jc C lam : ℕ), Fintype.card Tx = tx → E.C.B = B → E.C.q = q → E.C.θ = θ → (∀ j, E.C.a j ≤ Ah) →
      Site E X Rz O rep L A rm Rr nb e cr D₀ μ Tx w r J₀ Jc C lam d β ρR ρS γ η ν K₀ → Graceful E.G := by
  obtain ⟨K, hK⟩ : ∃ K, K = 409600/d^2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨τ₀, τ0, g1⟩ := graceful_of_sums hq (by linarith only [hq1]) K0.le
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min τ₀ (d^2/409600) := ⟨_, rfl⟩
  have t0 : 0 < τ := by rw [hτ]; exact lt_min τ0 (by positivity)
  have t1 : τ ≤ τ₀ := by rw [hτ]; exact min_le_left _ _
  have t2 : τ ≤ d^2/409600 := by rw [hτ]; exact min_le_right _ _
  have t3 : K*τ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left t2 K0.le
    have h2 : K*(d^2/409600) = 1 := by rw [hK]; field_simp
    linarith only [h1, h2]
  have dd : d^2 ≤ d := by nlinarith only [hd, hd1]
  have t4 : τ ≤ d/409600 := by linarith only [t2, dd]
  have t5 : τ ≤ 1/409600 := by linarith only [t4, hd1]
  have Kττ : K*τ^2 ≤ τ := by nlinarith only [t3, t0]
  obtain ⟨u, hu⟩ : ∃ u, u = q*(K*τ^2) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have uτ : u ≤ τ := by
    have h1 := mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith only [hq1]) (show 0 ≤ K*τ^2 by positivity)
    rw [hu]; linarith only [h1, Kττ]
  have qτ : 2*q*τ ≤ 1 := by nlinarith only [hq1, t5, t0, hq]
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = 8*q*τ/d := ⟨_, rfl⟩
  have sl0 : 0 ≤ sl := by rw [hsl]; positivity
  have sl1 : sl ≤ q/32 := by
    rw [hsl, div_le_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_left t4 hq.le
    have h2 := mul_pos hq hd
    nlinarith only [h1, h2]
  have sl2 : 200*sl^2 ≤ u/32 := by
    have h1 : 200*sl^2 = q*(u/32) := by rw [hsl, hu, hK]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith only [hq1]) (show 0 ≤ u/32 by positivity)
    linarith only [h1, h2]
  obtain ⟨ρ₁, ρ0, g2⟩ := g1 τ t0 t1
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = min ρ₁ 1 := ⟨_, rfl⟩
  have p0 : 0 < ρ' := by rw [hρ']; exact lt_min ρ0 one_pos
  have p1 : ρ' ≤ 1 := by rw [hρ']; exact min_le_right _ _
  have p2 : ρ' ≤ ρ₁ := by rw [hρ']; exact min_le_left _ _
  obtain ⟨ρR, hρR⟩ : ∃ ρR, ρR = min (u/64) (min (ρ'/512) (min (d/64) (1/64))) := ⟨_, rfl⟩
  have R0 : 0 < ρR := by rw [hρR]; positivity
  have R1 : ρR ≤ u/64 := by rw [hρR]; exact min_le_left _ _
  have R2 : ρR ≤ ρ'/512 := by rw [hρR]; exact (min_le_right _ _).trans (min_le_left _ _)
  have R3 : ρR ≤ d/64 := by rw [hρR]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have R4 : ρR ≤ 1/64 := by rw [hρR]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρR, R0, fun β β0 hβ => ?_⟩
  obtain ⟨la, hla⟩ : ∃ la, la = min (q/200) (min (β/100) (u/200)) := ⟨_, rfl⟩
  have la0 : 0 < la := by rw [hla]; positivity
  have la1 : la ≤ q/200 := by rw [hla]; exact min_le_left _ _
  have la2 : la ≤ β/100 := by rw [hla]; exact (min_le_right _ _).trans (min_le_left _ _)
  have la3 : la ≤ u/200 := by rw [hla]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l, hl⟩ := exists_nat_gt (1/la)
  have l0' : (0:ℝ) < l := lt_trans (by positivity) hl
  have l0 : 0 < l := by exact_mod_cast l0'
  have l1 : 1/(l:ℝ) ≤ la := by
    rw [div_le_iff₀ l0']; rw [div_lt_iff₀ la0] at hl; linarith only [hl]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2^l := ⟨_, rfl⟩
  have pp1 : 1 ≤ p := by rw [hp]; exact one_le_pow₀ (by norm_num)
  have pp0 : 0 < p := by linarith only [pp1]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = β/(8*p) := ⟨_, rfl⟩
  have x0 : 0 < ξ := by rw [hξ]; positivity
  have xp : β = 8*p*ξ := by rw [hξ]; field_simp
  have x1 : ξ ≤ 1/512 := by
    have h1 : 8*ξ ≤ β := by rw [xp]; nlinarith only [pp1, x0]
    linarith only [h1, hβ, R4]
  refine ⟨ρ'*ξ/128, by positivity, fun γ γ0 => ?_⟩
  obtain ⟨ηs, s0, g3⟩ := g2 ξ x0 (by linarith only [x1]) γ γ0
  obtain ⟨η, hη⟩ : ∃ η, η = min (u/256) (min (d/64) (min (ρ'*ξ/16384) (ηs/64))) := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [hη]; positivity
  have e1 : η ≤ u/256 := by rw [hη]; exact min_le_left _ _
  have e2 : η ≤ d/64 := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ ρ'*ξ/16384 := by rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ ηs/64 := by rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, e0, fun tx L r H Ah K₀ r1 K₀0 => ?_⟩
  obtain ⟨B₀, g4⟩ := g3 H r Ah (max 1 K₀) (2+tx) (max 2 tx) 12 r1 (lt_max_of_lt_left one_pos) (by positivity)
    (lt_max_of_lt_left two_pos) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = max B₀ 1 := ⟨_, rfl⟩
  have B1 : 0 < B := by rw [hB]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = min (q/16) (min (β/16) (min (u/64) (min (ρ'/64) (ηs/16)))) := ⟨_, rfl⟩
  have f0 : 0 < φ := by rw [hφ]; positivity
  have f1 : φ ≤ q/16 := by rw [hφ]; exact min_le_left _ _
  have f2 : φ ≤ β/16 := by rw [hφ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have f3 : φ ≤ u/64 := by rw [hφ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have f4 : φ ≤ ρ'/64 := by
    rw [hφ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have f5 : φ ≤ ηs/16 := by
    rw [hφ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = φ/(H+1) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θH : (H+1)*θ = φ := by rw [hθ]; field_simp
  obtain ⟨νs, ν0, w₀, m₀, g5⟩ := g4 B (by rw [hB]; exact le_max_left _ _) B1 θ θ0
  obtain ⟨w, w1, w2, w3, w4⟩ : ∃ w : ℕ, w₀ ≤ w ∧ 100 ≤ w ∧ 40/(w:ℝ) ≤ u/32 ∧ 4/(w:ℝ) ≤ q/16 := by
    obtain ⟨w', hw'⟩ := exists_nat_gt (max (1280/u) (64/q))
    refine ⟨max w' (max w₀ 100), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_, ?_⟩
    all_goals
      have h1 : (w':ℝ) ≤ ((max w' (max w₀ 100) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have h2 : (0:ℝ) < w' := lt_trans (by positivity) hw'
    · have h3 := (le_max_left _ _).trans hw'.le
      rw [div_le_iff₀ u0] at h3
      rw [div_le_iff₀ (h2.trans_le h1)]
      have := mul_le_mul_of_nonneg_right h1 u0.le
      linarith only [h3, this]
    · have h3 := (le_max_right _ _).trans hw'.le
      rw [div_le_iff₀ hq] at h3
      rw [div_le_iff₀ (h2.trans_le h1)]
      have := mul_le_mul_of_nonneg_right h1 hq.le
      linarith only [h3, this]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = min η (min (ρ'*ξ/1000) (min (u/1000) (min (d/1000) (ηs/1000)))) := ⟨_, rfl⟩
  have o0 : 0 < ω := by rw [hω]; positivity
  have o1 : ω ≤ η := by rw [hω]; exact min_le_left _ _
  have o2 : ω ≤ ρ'*ξ/1000 := by rw [hω]; exact (min_le_right _ _).trans (min_le_left _ _)
  have o3 : ω ≤ u/1000 := by rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have o4 : ω ≤ d/1000 := by
    rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have o5 : ω ≤ ηs/1000 := by
    rw [hω]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨N, hN⟩ := exists_nat_gt ((1000*w^2 + 1000 + B)/ω)
  refine ⟨B, θ, νs/(2+tx), B1, θ0, by rw [θH]; linarith only [f1, hq], by positivity, w, max m₀ N, w2,
    fun m hm E Cx Tx V ρ _ _ _ X Rz O rep A rm Rr nb e cr D₀ μ J₀ Jc C lam htx hEB hEq hEθ hEA h => ?_⟩
  -- large `m`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = m := ⟨_, rfl⟩
  have hW : 1000*(w:ℝ)^2 + 1000 + B ≤ ω*x := by
    have h1 : (N:ℝ) ≤ x := by rw [hx]; exact_mod_cast (le_max_right _ _).trans hm
    rw [div_lt_iff₀ o0] at hN
    have h2 := mul_le_mul_of_nonneg_left h1 o0.le
    linarith only [hN, h2]
  have w2' : (100:ℝ) ≤ w := by exact_mod_cast w2
  have ww : 100*(w:ℝ) ≤ (w:ℝ)^2 := by nlinarith only [w2']
  have B0' : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have x00 : 0 < x := by
    by_contra h1
    have := mul_nonpos_of_nonneg_of_nonpos o0.le (not_lt.1 h1)
    nlinarith only [hW, this, B0', w2']
  have hm0 : 0 < m := by rw [hx] at x00; exact_mod_cast x00
  have xx : ρ'*ξ ≤ ξ := mul_le_of_le_one_left x0.le p1
  have xx' : ρ'*ξ ≤ ρ' := mul_le_of_le_one_right p0.le (by linarith only [x1])
  -- multiples of `x`
  have y1 := mul_le_aux xx x00.le
  have y1' := mul_le_aux xx' x00.le
  have y2 := mul_le_aux e1 x00.le
  have y3 := mul_le_aux e2 x00.le
  have y4 := mul_le_aux e3 x00.le
  have y5 := mul_le_aux e4 x00.le
  have y6 := mul_le_aux o1 x00.le
  have y7 := mul_le_aux o2 x00.le
  have y8 := mul_le_aux o3 x00.le
  have y9 := mul_le_aux o4 x00.le
  have y10 := mul_le_aux o5 x00.le
  have y11 := mul_le_aux x1 x00.le
  have y12 := mul_le_aux (hβ.trans R1) x00.le
  have y13 := mul_le_aux (hβ.trans R2) x00.le
  have y14 := mul_le_aux (hβ.trans R4) x00.le
  have y15 := mul_le_aux hqd x00.le
  have y16 := mul_le_aux (show u ≤ 1 by linarith only [uτ, t5]) x00.le
  have y17 := mul_le_aux p1 x00.le
  have y18 : 0 ≤ q*x := by positivity
  have y19 : 8*(ξ*x) ≤ β*x := by
    have : 8*ξ ≤ β := by rw [xp]; nlinarith only [pp1, x0]
    have := mul_le_aux this x00.le
    linarith only [this]
  -- sizes of the site
  have ac := h.ac
  have jc := h.jc
  have j0 := h.j0
  have eC := h.eC
  have el := h.el
  rw [← hx] at ac jc j0 eC el
  obtain ⟨n, hn⟩ : ∃ n, m + 2 = n + w := by
    refine ⟨m + 2 - w, (Nat.sub_add_cancel ?_).symm⟩
    have : (w:ℝ) ≤ m + 2 := by rw [← hx]; nlinarith only [hW, ww, y6, y3, mul_le_aux hd1 x00.le, B0']
    exact_mod_cast this
  have hn' : (n:ℝ) = x + 2 - w := by
    have : (m:ℝ) + 2 = n + w := by exact_mod_cast hn
    rw [hx]; linarith only [this]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊β*x/p⌋₊ := ⟨_, rfl⟩
  have βp : β*x/p = 8*(ξ*x) := by rw [xp]; field_simp; ring
  have b1 : (b:ℝ) ≤ 8*(ξ*x) := by rw [hb, ← βp]; exact Nat.floor_le (by positivity)
  have b2 : 8*(ξ*x) < b + 1 := by rw [hb, ← βp]; exact Nat.lt_floor_add_one _
  have b3 : p*b ≤ β*x := by
    have h1 := mul_le_mul_of_nonneg_left b1 pp0.le
    have h2 : p*(8*(ξ*x)) = β*x := by rw [xp]; ring
    linarith only [h1, h2]
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌈ξ*x⌉₊ := ⟨_, rfl⟩
  have J1 : ξ*x ≤ J := by rw [hJ]; exact Nat.le_ceil _
  have J2 : (J:ℝ) < ξ*x + 1 := by rw [hJ]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂, J₂ = Jc + ⌈8*(η*x)⌉₊ := ⟨_, rfl⟩
  have J3 : Jc + 8*(η*x) ≤ J₂ := by rw [hJ₂]; push_cast; linarith only [Nat.le_ceil (8*(η*x))]
  have J4 : (J₂:ℝ) < Jc + 8*(η*x) + 1 := by
    rw [hJ₂]; push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 8*(η*x) by positivity)]
  have RJ : ρ'*ξ*x ≤ ρ₁*J := by
    have := mul_le_mul p2 J1 (by positivity) ρ0.le
    linarith only [this]
  have Rx := mul_le_aux p2 x00.le
  have ox : 1/x ≤ ω := by rw [div_le_iff₀ x00]; nlinarith only [hW, B0', w2']
  have ox0 : 0 ≤ 1/x := by positivity
  have hth : E.th = φ := by unfold Env.th; rw [hEθ, θH]
  have Hθ : H*θ ≤ φ := by rw [← θH]; linarith only [θ0]
  have c25 : ((25*(4*(A+w)+4) : ℕ) : ℝ) = 100*A + 100*w + 100 := by push_cast; ring
  obtain ⟨cl, D, T, ε₁, ε₂, R, r1', r2, r3, LL⟩ := h.layout (n:=n) (b:=b) (l:=l) (J:=J) (J₂:=J₂) (J₁:=J₀+A+A+w+3) (τ:=τ) (K:=K)
    (ρ₁:=ρ₁) (κ:=u/4) (b₂:=β/2) (ηs:=ηs) (ζ:=u/32) hm0 w2
    (by
      have : ((1000*w^2 : ℕ):ℝ) ≤ n := by
        push_cast; rw [hn']
        nlinarith only [hW, ww, y6, y3, y9, mul_le_aux hd1 x00.le, B0', w2', x00]
      exact_mod_cast this) hn l0 rfl
    (by
      have : ((J₀+A+A+w+3+2*A+4*w+20 : ℕ):ℝ) ≤ b := by
        push_cast; linarith only [b2, j0, ac, jc, hW, ww, y1, y4, y7, B0', w2']
      exact_mod_cast this)
    (by
      have : ((4*b : ℕ):ℝ) ≤ n := by
        push_cast; rw [hn']; linarith only [b1, y11, hW, ww, y7, y1, B0', w2']
      exact_mod_cast this)
    (by
      rw [hEB]
      have : (B:ℝ) ≤ b := by linarith only [b2, hW, ww, y7, y1, w2', B0', mul_pos x0 x00]
      exact_mod_cast this)
    (by
      have : ((J+5 : ℕ):ℝ) ≤ b := by push_cast; linarith only [b2, J2, hW, ww, y7, y1, w2', B0']
      exact_mod_cast this)
    (by
      have : ((J₀+A+A+w+3+A+2*w : ℕ):ℝ) ≤ J₂ := by push_cast; linarith only [J3, j0, ac, hW, ww, y6, w2', B0']
      exact_mod_cast this)
    (by
      have : (J₂:ℝ) ≤ J := by linarith only [J4, J1, jc, y4, y1, y7, hW, ww, w2', B0', mul_pos x0 x00]
      exact_mod_cast this)
    (by rw [hJ₂]; exact Nat.le_add_right _ _)
    (by
      have : (C:ℝ) ≤ J₂ := by linarith only [J3, eC, mul_pos e0 x00]
      exact_mod_cast this)
    (by
      have : ((2*(2^(l+2)*b) : ℕ):ℝ) ≤ m := by
        have h1 : ((2*(2^(l+2)*b) : ℕ):ℝ) = 8*(p*b) := by push_cast; rw [hp]; ring
        rw [h1, ← hx]; linarith only [b3, y14, x00]
      exact_mod_cast this)
    (by push_cast; rw [← hp, ← hx]; exact b3) (by rw [hEq]; exact hq1) t0.le K0.le (by linarith only [Kττ, t5]) hd
    (by rw [hEq, ← hsl]; linarith only [sl1, hq1]) (by rw [hEq]; linarith only [R3, e2, hqd, hd])
    (by rw [hEq, ← hx]; linarith only [y15, y9, hW, ww, w2', B0'])
    (by rw [← hx]; linarith only [y19, y7, y1, hW, ww, w2', B0', mul_pos x0 x00])
    (by
      have n0 : (0:ℝ) < n := by rw [hn']; linarith only [y11, hW, ww, y7, y1, B0', w2', mul_pos x0 x00]
      rw [div_le_iff₀ n0, hn']
      have h1 : u*w ≤ 1*w := mul_le_aux (by linarith only [uτ, t5]) (by linarith only [w2'])
      nlinarith only [ac, y2, y8, hW, ww, w2', B0', h1, u0, mul_pos u0 x00])
    (by linarith only [uτ, t5])
    (by
      rw [hEq, ← hsl, ← hx]
      have h1 : q*τ*(u/32) ≤ 1*(u/32) := mul_le_aux (by linarith only [qτ, mul_pos hq t0]) (by positivity)
      have h2 : 2/x = 2*(1/x) := by ring
      rw [h2]
      linarith only [h1, e1, R1, ox, o3, w3, sl2, u0])
    (by linarith only [uτ, t5]) (by rw [hEq, ← hu]; linarith only [u0]) e0.le R0.le
    (by rw [← hx]; linarith only [RJ, mul_pos (mul_pos p0 x0) x00]) (by linarith only [R2, e3, xx', p2, p0]) ρ0.le
    (by
      rw [hth, hEq]
      have h2 : 3/(l:ℝ) = 3*(1/l) := by ring
      rw [h2]
      exact ⟨by linarith only [l1, la2, f2, β0], by linarith only [l1, la1, f1, hq]⟩)
    (by
      rw [hEq, hEθ, ← hsl]
      have h2 : 14/(l:ℝ) = 14*(1/l) := by ring
      rw [h2]; linarith only [l1, la1, sl1, w4, Hθ, f1, hq])
    (by
      rw [hEq, ← hp, ← hx]
      have h1 : 2*q*τ*(p*b) ≤ 1*(p*b) := mul_le_aux qτ (by positivity)
      linarith only [h1, b3, y12, mul_pos u0 x00])
    (by
      rw [hEq, hth, ← hu]
      have h2 : 6/(l:ℝ) = 6*(1/l) := by ring
      rw [h2]; linarith only [l1, la3, f3, u0])
    (by
      rw [hEq, hth, ← hu, ← hx]
      have h2 : 6/(l:ℝ) = 6*(1/l) := by ring
      rw [h2]; linarith only [l1, la3, f3, u0, ox, o3])
    (by
      rw [hth, ← hx]
      push_cast
      linarith only [J4, jc, ac, el, RJ, y4, y7, hW, ww, w2', B0', f1, hq1, ox, o3, uτ, t5, mul_pos (mul_pos p0 x0) x00])
    (by rw [hth, ← hx]; linarith only [f4, p2, ox, o2, xx', p0])
    (by
      have h1 : ((2^(l+2)*b : ℕ):ℝ) = 4*(p*b) := by push_cast; rw [hp]; ring
      rw [h1, ← hx]; linarith only [b3, y13, Rx, mul_pos p0 x00])
    (by
      rw [hth, ← hx]
      have h1 : (φ + 1/x)*J ≤ ηs/8*x := by
        refine mul_le_mul (by linarith only [f5, ox, o5, s0]) ?_ (Nat.cast_nonneg _) (by positivity)
        linarith only [J2, y11, hW, ww, w2', B0', y7, y1, mul_pos x0 x00]
      linarith only [h1, J4, el, y5, y10, hW, ww, w2', B0', mul_pos s0 x00])
    (by
      rw [← hp, ← hx]
      push_cast
      linarith only [b3, ac, y13, y4, y7, y1', Rx, hW, ww, w2', B0', mul_pos p0 x00])
    (by
      push_cast
      linarith only [j0, jc, ac, RJ, y4, y7, hW, ww, w2', B0', mul_pos (mul_pos p0 x0) x00])
  have w0 : 0 < w := by omega
  have hν : νs/(2+tx) * (2+tx) = νs := div_mul_cancel₀ _ (by positivity)
  have ν1 : 0 ≤ νs/(2+tx) := by positivity
  have hJ4 : 4*J ≤ m := by
    have : ((4*J : ℕ):ℝ) ≤ m := by push_cast; rw [← hx]; linarith only [J2, y11, hW, ww, w2', B0', y7, y1, mul_pos x0 x00]
    exact_mod_cast this
  refine g5 w w1 w0 m ((le_max_left _ _).trans hm) hm0 J (by rw [← hx]; exact J1) hJ4 n _ _ (E.all _ R w) hEB hEq hEθ hEA LL.fit ?_
    Rr nb (h.hl.ready h.F r1') h.F.pen h.F.tree (LL.sums (fun d hd hdJ hdl => h.rep' d hd (by omega) hdl)
      (h.hl.rooms h.F r1' r2).ord (h.parity r1'))
  -- spread
  have near {y : Fin (m+1)} (hy : y ∈ E.Y₀) (hyX : y ∉ X) (Q : Finset (Fin (m+1))) (hQ : ∀ v ∈ Q, E.G.Adj v y ∧
      (v ∈ Blk E X Rz O rep ∨ ∃ c a, e c a = v)) : (Q.card : ℝ) ≤ νs/(2+tx)*m := by
    have h1 : Q = ∅ := eq_empty_of_forall_not_mem fun v hv => by
      obtain ⟨h2, h3 | ⟨c, a, rfl⟩⟩ := hQ v hv
      · exact hyX (h.F.nb h3 hy h2)
      · have h4 := (h.F.yz y hy hyX).1
        exact h.hl.yc y hy h4 c ((h.hl.cl _ (h.hl.cz c a).1 y h4 h2).trans (h.hl.cz c a).2.1)
    rw [h1, card_empty, Nat.cast_zero]; exact mul_nonneg ν1 (Nat.cast_nonneg _)
  have s1 := LL.hS.spread LL.kx (ν:=νs/(2+tx)) fun y hy => by
    have h1 : ∀ v ∈ univ.filter (fun v => E.G.Adj v y ∧ (∃ k, v ∈ (slab E X Rz O rep cl D μ T (A+w) b l (J₀+A+A+w+3)).Z k) ∧ ¬ E.cov v y),
        E.G.Adj v y ∧ (v ∈ Blk E X Rz O rep ∨ ∃ c a, e c a = v) ∧ ¬ E.cov v y := fun v hv => by
      obtain ⟨_, h2, ⟨k, h3⟩, h4⟩ := mem_filter.1 hv
      exact ⟨h2, .inl (Frame.mem_Z.1 h3).1, h4⟩
    by_cases hyX : y ∈ X
    · exact (Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, h1 v hv⟩)).trans (h.sp y hyX)
    · exact near hy hyX _ fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩
  have s2 := LL.hR.spread (n:=n) r3 LL.c0 LL.cm h.cx2 (ν:=νs/(2+tx)) fun y hy => by
    have h1 : ∀ v ∈ univ.filter (fun v => E.G.Adj v y ∧ (∃ c a, R.e c a = v) ∧ ¬ E.cov v y),
        E.G.Adj v y ∧ (v ∈ Blk E X Rz O rep ∨ ∃ c a, e c a = v) ∧ ¬ E.cov v y := fun v hv => by
      obtain ⟨_, h2, h3, h4⟩ := mem_filter.1 hv
      rw [r1'] at h3
      exact ⟨h2, .inr h3, h4⟩
    by_cases hyX : y ∈ X
    · exact (Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, h1 v hv⟩)).trans (h.sp y hyX)
    · exact near hy hyX _ fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩
  have htx' : (Fintype.card Tx : ℝ) = tx := by exact_mod_cast htx
  rw [htx'] at s2
  have s3 := join_spread (s1.up (K₀':=max 1 K₀) (K₂':=max 2 (tx:ℝ)) (le_max_left _ _) le_rfl (le_max_left _ _) le_rfl le_rfl)
    (s2.up (K₀':=max 1 K₀) (K₂':=max 2 (tx:ℝ)) (le_max_right _ _) le_rfl (le_max_right _ _) le_rfl le_rfl)
  exact s3.up le_rfl le_rfl le_rfl le_rfl (by linarith only [hν])

end LargeTrees.Place

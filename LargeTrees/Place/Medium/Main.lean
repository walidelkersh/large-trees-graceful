import LargeTrees.Place.Medium.Growth
import LargeTrees.Place.Medium.Numbers
import LargeTrees.Place.Medium.Parts
import LargeTrees.Rows.Medium.Main

/-!
# Medium piles

`medium_piles`: a large tree with few leaf parents, no large pile and linearly many leaves in piles of size at most `m^(1-κ)` is graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows LargeTrees.ManyLeaves LargeTrees.Place.Med
open scoped Classical

theorem small : ∀ l : List ℝ, l.Forall (fun x => 0 < x) → ∃ z : ℝ, 0 < z ∧ l.Forall fun x => z ≤ x
  | [], _ => ⟨1, one_pos, trivial⟩
  | x :: l, h => by
    rw [List.forall_cons] at h
    obtain ⟨z, h1, h2⟩ := small l h.2
    exact ⟨min x z, lt_min h.1 h1, (List.forall_cons _ _ _).2 ⟨min_le_left _ _, h2.imp fun _ hy => (min_le_right _ _).trans hy⟩⟩

theorem large : ∀ l : List ℝ, ∃ n : ℕ, l.Forall fun x => x ≤ (n:ℝ)
  | [] => ⟨0, trivial⟩
  | x :: l => by
    obtain ⟨n, h⟩ := large l
    obtain ⟨n', h'⟩ := exists_nat_ge x
    refine ⟨n + n', (List.forall_cons _ _ _).2 ⟨h'.trans (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]), h.imp fun _ hy => hy.trans (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n'])⟩⟩

/-- Density of the blocks. -/
theorem bulk_c {η q ε ξ D μ LN t : ℝ} (hη : 0 < η) (hq : q = η/8) (hη1 : η ≤ 1) (ε0 : 0 < ε) (hε : 100 * ε ≤ η) (hξ : 100 * ξ ≤ η) (ξ0 : 0 < ξ) (D0 : 0 < D) (hD : D ≤ ε) (hμ : 1 ≤ μ) (h0 : 0 ≤ LN)
    (h1 : LN ≤ μ + 1 - η * μ) (ht : μ + 1 - 7 * (ξ * μ) ≤ t) : ∃ c, 0 ≤ c ∧ c * (1 + D) ≤ 1 - 2*q ∧ (1-ε) * (c * t) = LN ∧ (LN = 0 → c = 0) := by
  have e1 : ξ * μ ≤ μ / 100 := by have := mul_le_mul_of_nonneg_right (by linarith only [hξ, hη1] : ξ ≤ 1/100) (by linarith only [hμ] : 0 ≤ μ); linarith only [this]
  have t0 : 0 < t := by linarith only [e1, ht, hμ]
  have ε1 : 0 < 1 - ε := by linarith only [hε, hη1]
  have w0 : 0 < (1-ε) * t := mul_pos ε1 t0
  refine ⟨LN / ((1-ε) * t), by positivity, ?_, ?_, fun h => by rw [h, zero_div]⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ w0]
    have a1 : LN * D ≤ 2 * (ε * μ) := by
      have := mul_le_mul (by linarith only [h1, mul_nonneg hη.le (by linarith only [hμ] : 0 ≤ μ), hμ] : LN ≤ 2*μ) hD D0.le (by linarith only [hμ]); linarith only [this]
    have a2 : 1 - 2*q - ε ≤ (1-2*q) * (1-ε) := by have := mul_nonneg (by linarith only [hq, hη] : 0 ≤ 2*q) ε0.le; linarith only [this]
    have a3 := mul_le_mul_of_nonneg_right a2 t0.le
    have a4 : (1 - 2*q - ε) * (μ + 1 - 7 * (ξ * μ)) ≤ (1 - 2*q - ε) * t := mul_le_mul_of_nonneg_left ht (by linarith only [hq, hη1, hε])
    have a5 : (2*q + ε) * (μ + 1 - 7 * (ξ * μ)) ≤ (2*q + ε) * (2 * μ) := mul_le_mul_of_nonneg_left (by linarith only [hμ, mul_nonneg ξ0.le (by linarith only [hμ] : 0 ≤ μ)]) (by linarith only [hq, hη, ε0])
    have a6 := mul_le_mul_of_nonneg_right hε (by linarith only [hμ] : 0 ≤ μ)
    have a7 := mul_le_mul_of_nonneg_right hξ (by linarith only [hμ] : 0 ≤ μ)
    have a8 : 0 < η * μ := by positivity
    rw [hq] at a3 a4 a5 ⊢
    linarith only [a1, a3, a4, a5, a6, a7, a8, h1]
  · field_simp; ring

/-- Enough bulk leaves. -/
theorem bulk_l {q ε μ LN t lk Λ Z : ℝ} (q1 : q ≤ 1/5) (ε0 : 0 < ε) (hμ : 1 ≤ μ) (ht : (1-ε) * t = LN) (h1 : μ ≤ Λ + LN + Z) (h2 : Λ ≤ 2 * lk + q * (μ+1) + ε * μ / 8 + Z) (hZ : 2 * Z + 1 ≤ ε * μ / 2) :
    (1-ε) * (((μ+1) * (1-q) - t) / 2) ≤ lk := by
  have e1 : (1-ε) * (((μ+1) * (1-q) - t) / 2) = ((1-ε) * ((μ+1) * (1-q)) - LN) / 2 := by rw [← ht]; ring
  have e2 := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [] : μ ≤ μ+1) (by linarith only [q1] : 4/5 ≤ 1-q) (by norm_num) (by linarith only [hμ])) ε0.le
  have e3 : 0 < ε * μ := by positivity
  rw [e1]
  linarith only [h1, h2, hZ, e2, e3]

local macro "posr" : tactic => `(tactic| (show (0:ℝ) < _; positivity))

set_option maxHeartbeats 4000000 in
theorem medium_core {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ s₀ m₀ : ℕ, ∀ m ≥ m₀, ∀ G : SimpleGraph (Fin (m+1)), G.IsTree →
    η * m ≤ leafCount G → ((leafParents G).card : ℝ) ≤ δ₀ * m → (∀ v, ((lat G v).card : ℝ) ≤ δ₀ * m) →
    ∀ (A : Finset (Fin (m+1))) (u w x v : Fin (m+1)), (∀ v ∈ A, s₀ ≤ (lat G v).card ∧ ((lat G v).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) → (∀ a ∈ A, ∀ b ∈ A, (Even (G.degree a) ↔ Even (G.degree b))) →
    3 * (η * m) / 16 ≤ ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ) → Pth G A u w x v → ∃ f, Valid G univ f ∧ (f u).val = 0 ∧ (f w).val = m := by
  -- constants
  obtain ⟨q, hq⟩ : ∃ q, q = η/8 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 1/5 := by linarith only [hq, hη1]
  obtain ⟨τ₀, τ₀0, Hτ⟩ := med_rows (K:=0) hκ hκ1 q0 (by linarith only [q1]) le_rfl
  obtain ⟨τ, τ0, τa, τb⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧ τ ≤ 1/4 := small [τ₀, 1/4] ⟨τ₀0, by norm_num⟩
  obtain ⟨ρ', ρ'0, Hρ⟩ := Hτ τ τ0 τa
  have cs0 : 0 < cs q := by unfold cs; positivity
  obtain ⟨ρ₁, ρ0, ρa, ρb⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ cs q/152 ∧ ρ₁ ≤ cs q * ρ'/256 := small [cs q/152, cs q * ρ'/256] ⟨by posr, by posr⟩
  obtain ⟨ε₃, ε₃0, ε₃a, ε₃b⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ ρ₁/32 ∧ ε₃ ≤ ρ'/80 := small [ρ₁/32, ρ'/80] ⟨by posr, by posr⟩
  obtain ⟨ξ, ξ0, ξa, ξb, ξc, ξd⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ε₃/20 ∧ ξ ≤ q/300 ∧ ξ ≤ τ^2/2 ∧ ξ ≤ 1/100 := small [ε₃/20, q/300, τ^2/2, 1/100] ⟨by posr, by posr, by posr, by norm_num⟩
  obtain ⟨ν, ν0, Hν⟩ := Hρ ξ ξ0 (by linarith only [ξd])
  obtain ⟨m₁, H₁⟩ := Hν (1/16) (by norm_num)
  obtain ⟨ε, ε0, εa, εb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₃ * ξ/200 ∧ ε ≤ q^2/1536 := small [ε₃ * ξ/200, q^2/1536] ⟨by posr, by posr⟩
  obtain ⟨n, na, nb, nc, nd, ne⟩ : ∃ n : ℕ, 16/ε ≤ n ∧ 10/ε₃ ≤ n ∧ 8/ν ≤ n ∧ 32/ρ₁ ≤ n ∧ 64/ε ≤ (n:ℝ) := large [16/ε, 10/ε₃, 8/ν, 32/ρ₁, 64/ε]
  have n2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  obtain ⟨l, hl⟩ : ∃ l : ℕ, 32/ε ≤ (l:ℝ) := exists_nat_ge _
  obtain ⟨L, hL⟩ : ∃ L, L = 2*l := ⟨_, rfl⟩
  have hεL : 64 ≤ ε * L := by rw [div_le_iff₀ ε0] at hl; rw [hL]; push_cast; linarith only [hl]
  obtain ⟨ε₂, ε₂0, ε₂a, ε₂b, ε₂c⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε₃ * ξ/20 ∧ ε₂ ≤ q * ε/512 ∧ ε₂ ≤ ε^2/20 := small [ε₃ * ξ/20, q * ε/512, ε^2/20] ⟨by posr, by posr, by posr⟩
  obtain ⟨q₀, γ, c₃, q₀0, γ0, c₃0, main⟩ := med_num L (by rw [hL]; omega) ε₂0
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = 512 * ε * 2^n / ξ := ⟨_, rfl⟩
  have Kb0 : 0 ≤ Kb := by rw [hKb]; positivity
  have Ks0 : 0 < Ks n L Kb := by unfold Ks; positivity
  obtain ⟨σ, σ0, σa, σb, σc, σd, σe, σf, σg, σh⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ ε₃ * ξ/20/Ks n L Kb ∧ σ ≤ q * ε/512/Ks n L Kb ∧ σ ≤ ε^2/20/Ks n L Kb ∧ σ ≤ ν/6 ∧ σ ≤ q^2 * ε/2048 ∧ σ ≤ γ ∧ σ ≤ c₃ ∧ σ ≤ τ^2 * q :=
    small [_, _, _, _, _, _, _, _] ⟨by posr, by posr, by posr, by posr, by posr, γ0, c₃0, by posr⟩
  rw [le_div_iff₀ Ks0] at σa σb σc
  have K : Cst q ε₃ ρ₁ ρ' ξ ν ε (ε/16) ε₂ σ Kb L n := {
    q0 := q0, q1 := q1, e0 := ε₃0, r0 := ρ0, x0 := ξ0, v0 := ν0, ep0 := ε0, D0 := by positivity, s0 := σ0, K0 := Kb0
    c1 := by linarith only [ρa]
    c2 := by rw [div_le_iff₀ cs0]; linarith only [ρb]
    e1 := by linarith only [ε₃a]
    e2 := by linarith only [ε₃b]
    x1 := by linarith only [ξa]
    x2 := by linarith only [ξb]
    p1 := by linarith only [εa]
    p2 := by linarith only [εb]
    D1 := by linarith only []
    L1 := hεL
    n1 := by rw [div_le_iff₀ ε0] at na; linarith only [na]
    n2 := by have h := nb.trans n2; rw [div_le_iff₀ ε₃0] at h; linarith only [h]
    n3 := by have h := nc.trans n2; rw [div_le_iff₀ ν0] at h; linarith only [h]
    n4 := by have h := nd.trans n2; rw [div_le_iff₀ ρ0] at h; linarith only [h]
    t1 := by linarith only [σa, ε₂a]
    t2 := by linarith only [σb, ε₂b]
    t3 := by linarith only [σc, ε₂c]
    s1 := by linarith only [σd]
    s2 := by linarith only [σe] }
  obtain ⟨δ, δ0, δa, δb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ σ ∧ δ ≤ q₀/4 := small [σ, q₀/4] ⟨σ0, by posr⟩
  obtain ⟨w, wa, wb, wc⟩ : ∃ w : ℕ, 16*L/q₀ ≤ w ∧ 1/σ ≤ w ∧ 1 ≤ (w:ℝ) := large [16*L/q₀, 1/σ, 1]
  have w0 : 0 < (w:ℝ) := by linarith only [wc]
  have w0' : 0 < w := Nat.cast_pos.1 w0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, 1/σ ≤ (i₀:ℝ) := exists_nat_ge _
  have i₀2 : 1 ≤ σ * 2^i₀ := by
    have h : 1/σ ≤ 2^i₀ := hi₀.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=i₀)).le)
    rw [div_le_iff₀ σ0] at h; linarith only [h]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = ξ / (1024 * 2^(n+i₀)) := ⟨_, rfl⟩
  have φ0 : 0 < φ := by rw [hφ]; positivity
  obtain ⟨σ', σ'0, σ'a, σ'b, σ'c, σ'd⟩ : ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧ σ' ≤ φ/5 ∧ σ' ≤ φ * σ/160 ∧ σ' ≤ ε/(100*(L+2)) := small [_, _, _, _] ⟨σ0, by posr, by posr, by posr⟩
  rw [le_div_iff₀ (by positivity)] at σ'd
  obtain ⟨s, sa, sb⟩ : ∃ s : ℕ, 32/σ' ≤ s ∧ 1 ≤ (s:ℝ) := large [32/σ', 1]
  have hs : 1 ≤ s := by exact_mod_cast sb
  have s0 : 0 < (s:ℝ) := by linarith only [sb]
  obtain ⟨δ₀, δ₀0, δ₀a, δ₀b⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ σ'/6 ∧ δ₀ ≤ δ * η/4 := small [_, _] ⟨by posr, by posr⟩
  obtain ⟨a, a0, aa, ab, ac⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ σ'/100 ∧ a ≤ σ/(6+2*Kb) ∧ a ≤ σ/2/(42+40/φ) := small [_, _, _] ⟨by posr, by posr, by posr⟩
  rw [le_div_iff₀ (by positivity)] at ab ac
  obtain ⟨m₂, H₂⟩ := med_grow hκ a0
  obtain ⟨m₃, m₃1, H₃⟩ := mcol_lists (ε:=1/8) q0 q1 τ0.le τb (by norm_num)
  obtain ⟨m₄, ma, mb, mc, md, me, mf, mg⟩ : ∃ m₄ : ℕ, (1/δ+1)/a ≤ m₄ ∧ (2*w+5)/a ≤ m₄ ∧ 3/a ≤ m₄ ∧ 768/ρ₁^2 ≤ m₄ ∧ 24/cs q ≤ m₄ ∧ 65536*2^(n+i₀)/(2*ξ) ≤ m₄ ∧ 8/(δ*η) ≤ (m₄:ℝ) := large [_, _, _, _, _, _, _]
  refine ⟨δ₀, δ₀0, 65536 * s, m₁ + m₂ + m₃ + m₄, fun m hm G ht hηΛ hlP hD A u w' x v hA hAp hAs hPt => ?_⟩
  -- facts at `m`
  have hm4 : (m₄:ℝ) ≤ m := by exact_mod_cast (show m₄ ≤ m by omega)
  replace ma := ma.trans hm4; replace mb := mb.trans hm4; replace mc := mc.trans hm4; replace md := md.trans hm4; replace me := me.trans hm4; replace mf := mf.trans hm4; replace mg := mg.trans hm4
  rw [div_le_iff₀ a0] at ma mb mc
  rw [div_le_iff₀ (by positivity)] at md me mf mg
  have hm1 : 1 ≤ m := by omega
  have μ1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have μ0 : (0:ℝ) < m := by linarith only [μ1]
  have mul {x y : ℝ} (h : x ≤ y) : x * m ≤ y * m := mul_le_mul_of_nonneg_right h μ0.le
  have hNm : ((m+1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; rfl
  obtain ⟨W, hW⟩ : ∃ W, W = ((m+1 : ℕ) : ℝ)^(1-κ) := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; exact one_le_rpow (by rw [hNm]; linarith only [μ1]) (by linarith only [hκ1])
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = log (1000 * ((m:ℝ)+1)) + 1 := ⟨_, rfl⟩
  have Lg1 : 1 ≤ Lg := by rw [hLg]; exact Lg_one m
  have g3 : W * Lg^3 ≤ a * m := by rw [hW, hLg]; exact H₂ m (by omega)
  have g2 : W * Lg^2 ≤ a * m := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Lg1 (by norm_num)) (by linarith only [W1])) g3
  have g1 : W * Lg ≤ a * m := le_trans (by have := mul_le_mul_of_nonneg_left Lg1 (by positivity : 0 ≤ W * Lg); linarith only [this]) g2
  have gL : Lg ≤ a * m := le_trans (le_mul_of_one_le_left (by linarith only [Lg1]) W1) g1
  have gW : W ≤ a * m := le_trans (le_mul_of_one_le_right (by linarith only [W1]) Lg1) g1
  obtain ⟨ℓ0, ℓ1⟩ := Lc_le m
  rw [← hLg] at ℓ1
  -- sizes of the constants
  have η8 : ε ≤ η/12288 := by
    have h1 : q^2 ≤ q := by have := mul_le_mul_of_nonneg_left q1 q0.le; rw [sq]; linarith only [this, q0]
    linarith only [εb, h1, hq]
  have σ'ε : 200 * σ' ≤ ε := by have := mul_nonneg σ'0.le (Nat.cast_nonneg (α:=ℝ) L); linarith only [σ'd, this]
  have aσ' := mul aa
  have hσ'σ := mul σ'a
  have hσ'ε := mul σ'ε
  have hδ₀σ' := mul δ₀a
  have hεη := mul η8
  have εμ0 : 0 < ε * m := by positivity
  have σ'μ0 : 0 < σ' * m := by positivity
  have ξμ := mul ξd
  -- scale
  have hx1 : (2:ℝ)^(n+i₀) ≤ 2 * ξ * m / 65536 := by rw [le_div_iff₀ (by norm_num)]; linarith only [mf]
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^(n+i₀)).trans hx1) (by norm_num : (1:ℝ) < 2)
  have hk : n + i₀ ≤ k := by
    refine Classical.byContradiction fun h => ?_
    have h1 : (2:ℝ)^(k+1) ≤ 2^(n+i₀) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h1, hk2, hx1]
  obtain ⟨i, rfl⟩ : ∃ i, k = n + i₀ + i := ⟨k - (n+i₀), by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E = i₀ + i := ⟨_, rfl⟩
  have eE : (2:ℝ)^E = 2^i₀ * 2^i := by rw [hE, pow_add]
  obtain ⟨J, hJ⟩ : ∃ J, J = 65536 * 2^E * 2^n := ⟨_, rfl⟩
  have eJ : (J:ℝ) = 65536 * (2^i₀ * 2^i) * 2^n := by rw [hJ]; push_cast; rw [eE]
  have ek : (2:ℝ)^(n+i₀+i) = 2^n * 2^i₀ * 2^i := by rw [pow_add, pow_add]
  have J2 : (J:ℝ) ≤ 2 * ξ * m := by rw [ek, le_div_iff₀ (by norm_num)] at hk1; rw [eJ]; linarith only [hk1]
  have J1 : ξ * m ≤ J := by rw [pow_succ, ek, div_lt_iff₀ (by norm_num)] at hk2; rw [eJ]; linarith only [hk2]
  have P0 : (0:ℝ) < 2^i := by positivity
  have Pi₀ : (1:ℝ) ≤ 2^i₀ := one_le_pow₀ (by norm_num)
  have Pn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have E0 : (0:ℝ) < 2^E := by positivity
  have EJ : 65536 * (2:ℝ)^E ≤ J := by rw [eJ, ← eE]; exact le_mul_of_one_le_right (by positivity) Pn
  have Eε : 64 * (65536 * (2:ℝ)^E) ≤ ε * J := by
    have h1 : 64 ≤ ε * 2^n := by have h := ne.trans n2; rw [div_le_iff₀ ε0] at h; linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 65536 * 2^E)
    rw [eJ, ← eE]; linarith only [h2]
  have Jε : ε * J ≤ ε * m / 50 := by
    have := mul_le_mul_of_nonneg_left (J2.trans (by linarith only [ξμ] : 2 * ξ * m ≤ m / 50)) ε0.le; linarith only [this]
  have iσ : 65536 * (2:ℝ)^i ≤ σ * m := by
    have h1 : 65536 * (2^i₀ * (2:ℝ)^i) ≤ m := by rw [← eE]; linarith only [EJ, J2, ξμ, μ0]
    have h2 := mul_le_mul_of_nonneg_right i₀2 P0.le
    have h3 := mul_le_mul_of_nonneg_left h1 σ0.le
    linarith only [h2, h3]
  have φi : φ * m ≤ 64 * 2^i := by
    have h1 : φ * m = ξ * m / (1024 * (2^n * 2^i₀)) := by rw [hφ, pow_add]; ring
    rw [h1, div_le_iff₀ (by positivity)]; linarith only [J1, eJ]
  have nat {x y : ℕ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have hEm : 4 * (65536 * 2^E) ≤ m := nat (by push_cast; linarith only [EJ, J2, ξμ, μ0])
  have hEL : (E:ℝ) ≤ 2 * Lg := by rw [hLg]; exact exp_bd (by omega)
  have hgm : (gmx s (2*E) : ℝ) ≤ σ' * m / 4 := by
    have h1 := gmx_bd hs E
    have h2 : 4 * (2:ℝ)^E / s ≤ σ' * m / 8 := by
      rw [div_le_iff₀ s0]
      rw [div_le_iff₀ σ'0] at sa
      have h3 : (2:ℝ)^E ≤ m := by linarith only [EJ, J2, ξμ, μ0, E0]
      have h4 := mul_le_mul_of_nonneg_right sa μ0.le
      linarith only [h3, h4]
    linarith only [h1, h2, hEL, gL, aσ', mc]
  -- piles
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = ⌊W⌋₊ := ⟨_, rfl⟩
  have PmW : (Pm:ℝ) ≤ W := by rw [hPm]; exact Nat.floor_le (by linarith only [W1])
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = ⌊δ₀ * m⌋₊ := ⟨_, rfl⟩
  have DmW : (Dm:ℝ) ≤ δ₀ * m := by rw [hDm]; exact Nat.floor_le (by positivity)
  have hD' : ∀ v, (lat G v).card ≤ Dm := fun v => by rw [hDm]; exact Nat.le_floor (hD v)
  have EPm : (E:ℝ) * Pm ≤ 2 * (a * m) := by
    have := mul_le_mul hEL PmW (Nat.cast_nonneg _) (by linarith only [Lg1]); linarith only [this, g1]
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * (3*Pm + (65536 * 2^E + 2*E * Pm)) := ⟨_, rfl⟩
  have Sle : (S:ℝ) ≤ 14 * (a * m) + ε * m / 1600 := by rw [hS]; push_cast; linarith only [PmW, gW, EPm, Eε, Jε]
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ⌊q * ((m:ℝ)+1)⌋₊ := ⟨_, rfl⟩
  have Q1 : (Q':ℝ) ≤ q * ((m:ℝ)+1) := by rw [hQ']; exact Nat.floor_le (by positivity)
  have Q2 : q * ((m:ℝ)+1) < Q' + 1 := by rw [hQ']; exact Nat.lt_floor_add_one _
  have qε : 1536 * (ε * m) ≤ q * m := by
    have h1 : q^2 ≤ q := by have := mul_le_mul_of_nonneg_left q1 q0.le; rw [sq]; linarith only [this, q0]
    have := mul (by linarith only [εb, h1] : 1536 * ε ≤ q); linarith only [this]
  have PQ : Pm ≤ Q' := nat (by linarith only [PmW, gW, Q2, qε, aσ', hσ'ε, εμ0, q0, mc])
  obtain ⟨Q, rfl⟩ : ∃ Q, Q' = Q + Pm := ⟨Q' - Pm, by omega⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr, Rr = ⌈ε * m / 8⌉₊ := ⟨_, rfl⟩
  have R1 : ε * m / 8 ≤ Rr := by rw [hRr]; exact Nat.le_ceil _
  have R2 : (Rr:ℝ) < ε * m / 8 + 1 := by rw [hRr]; exact Nat.ceil_lt_add_one (by positivity)
  -- the class
  have hπ : ∀ v ∈ A, 65536 * s ≤ (lat G v).card ∧ (lat G v).card ≤ Pm := fun v hv => ⟨(hA v hv).1, by rw [hPm, hW]; exact Nat.le_floor (hA v hv).2⟩
  have hAS : S + Dm + Q + Pm + Rr < ∑ v ∈ A, (lat G v).card := by
    have h1 : ((S + Dm + (Q + Pm) + Rr : ℕ) : ℝ) < ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
      rw [hq] at Q1
      linarith only [Sle, DmW, Q1, R2, hAs, aσ', hσ'ε, hδ₀σ', hεη, εμ0, mc, σ'μ0, hη1]
    have h2 : S + Dm + (Q + Pm) + Rr < ∑ v ∈ A, (lat G v).card := by exact_mod_cast h1
    omega
  -- the parts
  have hφσ := mul σ'b
  have hg : 10 * (gmx s (2*E) + 1) + 1 ≤ 64 * 2^i := nat (by push_cast; linarith only [hgm, φi, hφσ, mc, aσ', σ'μ0])
  obtain ⟨N₀, N₀1, N₀2⟩ : ∃ N₀ : ℕ, 1/δ ≤ N₀ ∧ (N₀:ℝ) ≤ 1/δ + 1 := ⟨⌈1/δ⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have h2m : 2 ≤ m := by
    have : (1:ℝ) < m := by
      have h1 : 200 * (ε * m) ≤ m := by have := mul (by linarith only [η8, hη1] : 200 * ε ≤ 1); linarith only [this]
      linarith only [h1, mc, aσ', hσ'ε, εμ0]
    exact_mod_cast this
  obtain ⟨X₀, C, kd, f₀, T, vt, Bs, e₀, B₀, N, bv, θ, pk, pO, pf, pst, pb, pθ, pθl, ppar, pX, pu, pv, pB, p34, pP, pC, M1l, M1u, M2l, M2u, pN, pLN, pm, pk34⟩ :=
    med_parts ht h2m hPt hAp hs hπ hD' (i:=i) (E:=E) (by omega) hEm hg hS hAS L N₀
  have hCσ : (C.card : ℝ) ≤ σ' * m := by
    have h1 : (C.card : ℝ) ≤ 2 * gmx s (2*E) + 3 * (leafParents G).card := by exact_mod_cast pC
    linarith only [h1, hgm, hlP, hδ₀σ']
  obtain ⟨LN, hLN⟩ : ∃ LN : ℝ, LN = L * N := ⟨_, rfl⟩
  have LN0 : 0 ≤ LN := by rw [hLN]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = leafCount G := ⟨_, rfl⟩
  have pLN' : LN + Λ ≤ m + 1 := by rw [hLN, hΛ]; exact_mod_cast pLN
  have ηΛ : η * m ≤ Λ := by rw [hΛ]; exact hηΛ
  have ημ0 : 0 < η * m := by positivity
  have hN2 : 64 * (N:ℝ) ≤ 2 * (ε * m) := by
    have h1 := mul_le_mul_of_nonneg_right hεL (Nat.cast_nonneg (α:=ℝ) N)
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [pLN', ηΛ, ημ0, μ1] : LN ≤ 2 * m) ε0.le
    rw [hLN] at h2; linarith only [h1, h2]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (L+2) * (N₀ + 2 * gmx s (2*E) + 3 * (leafParents G).card) := ⟨_, rfl⟩
  have hXε : X ≤ ε * m / 50 := by
    have h1 : (N₀:ℝ) + 2 * gmx s (2*E) + 3 * (leafParents G).card ≤ 2 * (σ' * m) := by linarith only [N₀2, ma, aσ', hgm, hlP, hδ₀σ', σ'μ0]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L:ℝ) + 2)
    have h3 := mul σ'd
    rw [hX]; linarith only [h2, h3]
  have pm' : (m:ℝ) ≤ Λ + LN + (2 * N + X) := by
    have h1 : (m:ℝ) ≤ leafCount G + (L+2) * (N + N₀ + 2 * gmx s (2*E) + 3 * (leafParents G).card) := by exact_mod_cast pm
    rw [hΛ, hLN, hX]; linarith only [h1]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2 * N + X + (S + 11 * Dm + Pm + 3) := ⟨_, rfl⟩
  have hZε : 2 * Z + 1 ≤ ε * m / 2 := by rw [hZ]; linarith only [hN2, hXε, Sle, DmW, hδ₀σ', hσ'ε, PmW, gW, aσ', mc, εμ0]
  have pk' (k) (hk : k = 3 ∨ k = 4) : Λ ≤ 2 * (lvs G kd k).card + q * ((m:ℝ)+1) + ε * m / 8 + Z := by
    have h1 : (leafCount G : ℝ) ≤ 2 * (lvs G kd k).card + ((Q + Pm : ℕ) : ℝ) + (Rr + Pm) + S + 11 * Dm + 2 := by exact_mod_cast pk34 k hk
    have h2 : 0 ≤ X := by rw [hX]; positivity
    rw [hΛ, hZ]; linarith only [h1, Q1, R2, h2, Nat.cast_nonneg (α:=ℝ) N]
  have qη : q * ((m:ℝ)+1) ≤ η * m / 4 := by
    have := mul_le_mul_of_nonneg_left μ1 hη.le
    rw [hq]; linarith only [this]
  have lkη (k) (hk : k = 3 ∨ k = 4) : η * m / 4 ≤ (lvs G kd k).card := by linarith only [pk' k hk, qη, ηΛ, hZε, hεη, εμ0, ημ0]
  have φξ : φ ≤ ξ := by rw [hφ]; exact div_le_self ξ0.le (by have : (1:ℝ) ≤ 2^(n+i₀) := one_le_pow₀ (by norm_num); linarith only [this])
  have ht : (m:ℝ) + 1 - 7 * (ξ * m) ≤ ct m J (65536 * 2^E) w 1 (ε/16) := by
    refine le_trans ?_ (ct_ge (n:=n) (by positivity) (by positivity) (by rw [hJ]) K.n1 w)
    push_cast
    linarith only [J2, mb, aσ', hφσ, mul φξ, σ'μ0, (by positivity : 0 < ξ * m)]
  obtain ⟨c, c0, cD, cE, cz⟩ := bulk_c (D:=ε/16) hη hq hη1 ε0 (by linarith only [η8, hη]) (by linarith only [ξb, hq, hη]) ξ0 (by positivity) (by linarith only [ε0]) μ1 LN0 (by linarith only [pLN', ηΛ]) ht
  rw [← ct_mul] at cE
  have M1 : ((lvs G kd 1).card : ℝ) ≤ q * ((m:ℝ)+1) := le_trans (by exact_mod_cast M1u) Q1
  have M1' : q * ((m:ℝ)+1) - (a * m + 1) ≤ (lvs G kd 1).card := by
    have h1 : (Q:ℝ) ≤ (lvs G kd 1).card := by exact_mod_cast M1l
    push_cast at Q2; linarith only [h1, Q2, PmW, gW]
  have M2 : ((lvs G kd 2).card : ℝ) ≤ ε * m / 4 := by
    have h1 : ((lvs G kd 2).card : ℝ) ≤ Rr + Pm := by exact_mod_cast M2u
    linarith only [h1, R2, PmW, gW, aσ', hσ'ε, mc, εμ0]
  have σμ0 : 0 < σ * m := by positivity
  have rel {M : ℝ} (M0 : 0 ≤ M) (hM : M ≤ m) : Rel W M (64*2^i) C.card (Lc m Bool) ≤ σ * m := by
    have h1 := Rel_le W1 Lg1 ℓ0 ℓ1 g3 φ0 μ0 φi hM (Nat.cast_nonneg C.card)
    have h2 : 80 * (C.card : ℝ) / φ ≤ σ * m / 2 := by
      rw [div_le_iff₀ φ0]
      have := mul σ'c
      linarith only [hCσ, this]
    have h3 := mul ac
    linarith only [h1, h2, h3]
  have hWℓ : W * Lc m Bool ≤ 2 * (W * Lg) := by have := mul_le_mul_of_nonneg_left ℓ1 (by linarith only [W1] : 0 ≤ W); linarith only [this]
  have hPW (j) (h : kd (vt j) = 1 ∨ kd (vt j) = 2) : ((lat G (vt j)).card : ℝ) ≤ W := le_trans (by exact_mod_cast pP j h) PmW
  refine Exists.imp (fun f h => ⟨h.1, by rw [h.2 (mem_coe.2 pst.mu)]; exact pst.fu, by rw [h.2 (mem_coe.2 pst.mw)]; exact pst.fw⟩) <| main pk pO pf pst pb pθ pθl ppar pX pu pv pB K (i:=i) (J:=J) (w:=w) (Y:=1664*2^i+2*w+5) (τ:=τ) (c:=c) (δ:=δ) q0 q1 τ0.le τb hm1 (by omega) hJ J1 J2 (nat (by push_cast; linarith only [hCσ, hφσ, φi]))
    (by linarith only [hCσ, hσ'σ]) c0 cD w0' ?_ δ0.le δa (by omega) (by omega) ?_ p34 (Pb:=δ₀*m) (fun k hk => bulk_l (Λ:=Λ) (Z:=Z) q1 ε0 μ1 cE ?_ (pk' k hk) hZε) ?_ ?_ ?_ (fun k hk => ?_) (fun y _ => hD y)
    (W:=W) (by linarith only [W1]) hPW ℓ0 ?_ (rel (Nat.cast_nonneg _) ?_) (rel (Nat.cast_nonneg _) ?_) ?_ ?_ ?_ M1 ?_ M2 ?_ σf σg ?_ ?_ (H₃ m (by omega) hm1 J (nat ?_)) fun σ₀ hσ₀ => ?_
  · rw [div_le_iff₀ σ0] at wb; linarith only [wb]
  · push_cast; linarith only [iσ, mb, aσ', hσ'σ, σμ0, P0]
  · rw [hZ]; linarith only [pm', Nat.cast_nonneg (α:=ℝ) S, Nat.cast_nonneg (α:=ℝ) Dm, Nat.cast_nonneg (α:=ℝ) Pm]
  · rw [cE, hLN, Fintype.card_fin]
  · rw [Fintype.card_fin]
    rcases Nat.eq_zero_or_pos N with h | h
    · exact .inr (cz (by rw [hLN, h, Nat.cast_zero, mul_zero]))
    · exact .inl h
  · rintro ⟨β⟩
    rw [Fintype.card_fin]
    rcases pN with h | h
    · exact absurd β.2 (by omega)
    · have h1 : (N₀:ℝ) ≤ N := by exact_mod_cast h
      have h2 := N₀1.trans h1
      rw [div_le_iff₀ δ0] at h2; linarith only [h2]
  · have h1 := mul_le_mul_of_nonneg_left (lkη k hk) δ0.le
    have h2 := mul δ₀b
    exact ⟨by linarith only [h1, mg], by linarith only [h1, h2]⟩
  · linarith only [hWℓ, g1, aσ', hσ'σ, σμ0]
  · linarith only [M1, qη, mul hη1, μ0]
  · linarith only [M2, hεη, mul hη1, μ0]
  · have h1 : Kb * (64 * 2^E) = ε * J / (2 * ξ) := by rw [hKb, eJ, ← eE]; field_simp; ring
    rw [div_le_iff₀ (by positivity), h1, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left J1 ε0.le
    have h3 := mul_le_mul_of_nonneg_right M2 ξ0.le
    linarith only [h2, h3]
  · rw [← hLg]
    have h1 := mul_le_mul_of_nonneg_right hWℓ (by linarith only [Lg1] : 0 ≤ Lg)
    have h2 := mul_le_mul_of_nonneg_left gL (by positivity : 0 ≤ 2*Kb + 2)
    have h3 := mul ab
    linarith only [h1, h2, h3, g2]
  · linarith only [M1', aσ', hσ'σ, mc, σμ0]
  · exact R1.trans (by exact_mod_cast M2l)
  · have h1 : 8*(L:ℝ)/w ≤ q₀/2 := by
      rw [div_le_iff₀ w0]
      rw [div_le_iff₀ q₀0] at wa; linarith only [wa]
    linarith only [h1, δb]
  · linarith only [md]
  · linarith only [me]
  · push_cast; linarith only [J2, ξμ, μ0]
  · refine H₁ m (by omega) J J1 ?_ (mpd m J q τ) (Col 0) (mcol m J q τ q0 q1 τ0.le τb hm1).P (Colours.sel 0) (mcol_marks q0 q1 τ0.le τb hm1 (nat ?_)) (Fin T) {l // l ∈ lvs G kd 1} σ₀ (fun j => ?_) ?_ ?_
    · have := mul ξc; linarith only [J2, this]
    · push_cast; linarith only [J2, ξμ, μ0]
    · rw [← hW]
      rcases (univ.filter fun c => σ₀ c = j).eq_empty_or_nonempty with h | ⟨c, h⟩
      · rw [h, card_empty, Nat.cast_zero]; linarith only [W1]
      · have h1 := (mem_filter.1 h).2
        have h2 : kd (vt j) = 1 := by rw [← h1, hσ₀]; exact (mem_lvs.1 c.2).2
        refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (t:=lat G (vt j)) (fun c => c.1) (fun c hc => ?_) fun _ _ _ _ h => Subtype.ext h)) (hPW j (.inl h2))
        exact mem_lat.2 ⟨(mem_lvs.1 c.2).1, by rw [← hσ₀, (mem_filter.1 hc).2]⟩
    · rw [Fintype.card_coe, hNm]; exact M1
    · rw [Fintype.card_coe, hNm]
      have h1 := mul σh
      have h2 : 0 ≤ τ^2 * q := by positivity
      linarith only [M1', h1, h2, aσ', hσ'σ, mc, σμ0]

/-- One class of leaf parents, on one side of the tree and with one parity of the degree, holds a fixed share of the leaves in medium piles. -/
theorem exists_class {m s₀ : ℕ} {G : SimpleGraph (Fin (m+1))} {η W : ℝ} (col : Fin (m+1) → Bool)
    (hmed : η * m ≤ ((∑ v ∈ univ.filter (fun v => ((lat G v).card : ℝ) ≤ W), (lat G v).card : ℕ) : ℝ)) (hl : ((leafParents G).card : ℝ) * s₀ ≤ η * m / 4) :
    ∃ A : Finset (Fin (m+1)), (∀ v ∈ A, s₀ ≤ (lat G v).card ∧ ((lat G v).card : ℝ) ≤ W) ∧ (∀ a ∈ A, ∀ b ∈ A, col a = col b) ∧ (∀ a ∈ A, ∀ b ∈ A, (Even (G.degree a) ↔ Even (G.degree b))) ∧
      3 * (η * m) / 16 ≤ ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ) := by
  obtain ⟨A, hA, hAc, hAp, hA4⟩ := pick (univ.filter fun v => s₀ ≤ (lat G v).card ∧ ((lat G v).card : ℝ) ≤ W) (fun v => (lat G v).card) (fun v => col v = true) (fun v => Even (G.degree v))
  refine ⟨A, fun v hv => (mem_filter.1 (hA hv)).2, fun a ha b hb => Bool.eq_iff_iff.2 (hAc a ha b hb), hAp, ?_⟩
  have h0 {v} (hv : v ∉ leafParents G) : (lat G v).card = 0 :=
    card_eq_zero.2 (eq_empty_of_forall_not_mem fun l hl => hv (mem_filter.2 ⟨mem_univ _, l, (lat_adj hl).1, (lat_adj hl).2⟩))
  have h1 : ∑ v ∈ univ.filter (fun v => ((lat G v).card : ℝ) ≤ W), (lat G v).card ≤
      ∑ v ∈ univ.filter (fun v => s₀ ≤ (lat G v).card ∧ ((lat G v).card : ℝ) ≤ W), (lat G v).card + (leafParents G).card * s₀ := by
    have h2 : ∑ v, (if v ∈ leafParents G then s₀ else 0) = (leafParents G).card * s₀ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    rw [← h2, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases h3 : ((lat G v).card : ℝ) ≤ W
    · by_cases h4 : s₀ ≤ (lat G v).card
      · rw [if_pos h3, if_pos ⟨h4, h3⟩]; exact Nat.le_add_right _ _
      · rw [if_pos h3, if_neg fun h => h4 h.1]
        by_cases h5 : v ∈ leafParents G
        · rw [if_pos h5]; omega
        · rw [h0 h5]; exact Nat.zero_le _
    · rw [if_neg h3]; exact Nat.zero_le _
  have h2 : ((∑ v ∈ univ.filter (fun v => ((lat G v).card : ℝ) ≤ W), (lat G v).card : ℕ) : ℝ) ≤ 4 * ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ) + (leafParents G).card * s₀ := by
    exact_mod_cast h1.trans (Nat.add_le_add_right hA4 _)
  linarith only [hmed, h2, hl]

/-- A class with a fixed share of the leaves has many members. -/
theorem class_card {m : ℕ} {G : SimpleGraph (Fin (m+1))} {η W : ℝ} {A : Finset (Fin (m+1))} (k : ℕ) (hA : ∀ v ∈ A, ((lat G v).card : ℝ) ≤ W) (hs : 3 * (η * m) / 16 ≤ ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ))
    (hW : k * W < 3 * (η * m) / 16) (hW0 : 0 ≤ W) : k < A.card := by
  refine Classical.byContradiction fun h => ?_
  have h1 : ((∑ v ∈ A, (lat G v).card : ℕ) : ℝ) ≤ A.card * W := by
    push_cast; exact (sum_le_card_nsmul _ _ _ hA).trans_eq (nsmul_eq_mul _ _)
  have h2 : (A.card : ℝ) * W ≤ k * W := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 h) hW0
  linarith only [h1, h2, hs, hW]

/-- `m^(1-κ)` is a small part of `m`. -/
theorem pow_small {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ((m+1 : ℕ) : ℝ)^(1-κ) ≤ a * m := by
  obtain ⟨m₀, h⟩ := med_grow hκ ha
  exact ⟨m₀, fun m hm => (le_mul_of_one_le_right (rpow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ (Lg_one m))).trans (h m hm)⟩

theorem medium_piles {κ η : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ G : SimpleGraph (Fin (m+1)), G.IsTree →
    η * m ≤ ((∑ v ∈ univ.filter (fun v => ((lat G v).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)), (lat G v).card : ℕ) : ℝ) → ((leafParents G).card : ℝ) ≤ δ₀ * m → (∀ v, ((lat G v).card : ℝ) ≤ δ₀ * m) → Graceful G := by
  obtain ⟨δ₀, δ₀0, s₀, m₀, core⟩ := medium_core hκ hκ1 hη hη1
  obtain ⟨m₁, hW⟩ := pow_small hκ (by positivity : 0 < η/16)
  refine ⟨min δ₀ (η/4/(s₀+1)), lt_min δ₀0 (by positivity), m₀ + m₁ + 1, fun m hm G ht hmed hlP hD => ?_⟩
  have μ0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have mul {x y : ℝ} (h : x ≤ y) : x * m ≤ y * m := mul_le_mul_of_nonneg_right h μ0.le
  have hl : ((leafParents G).card : ℝ) * s₀ ≤ η * m / 4 := by
    have h1 := hlP.trans (mul (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) s₀)
    have h3 : η/4/(s₀+1) * m * s₀ ≤ η/4/(s₀+1) * m * (s₀+1) := mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
    have h4 : η/4/((s₀:ℝ)+1) * m * (s₀+1) = η * m / 4 := by field_simp; ring
    linarith only [h2, h3, h4]
  obtain ⟨col, hcol⟩ := tree_col ht
  obtain ⟨A, hA, hAc, hAp, hAs⟩ := exists_class col hmed hl
  have hA3 := class_card 2 (fun v hv => (hA v hv).2) hAs (by have := hW m (by omega); push_cast at this ⊢; linarith only [this, mul_pos hη μ0]) (by positivity)
  obtain ⟨u, w, x, v, hP⟩ := first_path ht hcol hAc hA3
  obtain ⟨f, hf, -⟩ := core m (by omega) G ht (hmed.trans (by
    rw [← lat_sum]
    exact_mod_cast sum_le_sum_of_subset (f:=fun v => (lat G v).card) (filter_subset (fun v => ((lat G v).card : ℝ) ≤ ((m+1 : ℕ) : ℝ)^(1-κ)) univ)))
    (hlP.trans (mul (min_le_left _ _))) (fun v => (hD v).trans (mul (min_le_left _ _))) A u w x v hA hAp hAs hP
  exact graceful_of_valid ht hf

end LargeTrees.Place

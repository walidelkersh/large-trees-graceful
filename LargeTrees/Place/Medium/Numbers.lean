import LargeTrees.Place.Medium.Tree

/-!
# Numbers for medium piles

`med_num`: the numerical hypotheses of `med_tree` follow from a short list: relations between constants (`Cst`), one small number `σ` that bounds every lower-order term, and the counts of the parts.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune RandomTree.Colour LargeTrees.Rows LargeTrees.Place.Med
open scoped Classical

def Ks (n L : ℕ) (Kb : ℝ) : ℝ := (4*n + 26 + 8*L) * (6 + 6*Kb) + 1936 + 3840*L + 112*(L:ℝ)^2

theorem bnd_le {m H L n w : ℕ} {ε D δ σ Kb M R B : ℝ} (hm : 0 < (m:ℝ)) (σ0 : 0 ≤ σ) (hH : (H:ℝ) ≤ σ * m) (hw0 : 0 < w) (hw : 1 ≤ σ * w) (hδ : δ ≤ σ) (M0 : 0 ≤ M) (hM : M ≤ 6 * m)
    (hR : R ≤ (6 + 6*Kb) * (σ * m)) (hB : B ≤ σ * m) : bnd m H L n w ε D δ M R B ≤ (ε + D + 1/L) * M + Ks n L Kb * (σ * m) := by
  have hw0' : (0:ℝ) < w := Nat.cast_pos.2 hw0
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : 2*H/m*M ≤ 12 * (σ * m) := by
    have e1 : 2*(H:ℝ)/m ≤ 2*σ := by rw [div_le_iff₀ hm]; linarith only [hH]
    have e2 := mul_le_mul e1 hM M0 (by positivity)
    linarith only [e2]
  have h2 : M/w ≤ 6 * (σ * m) := by
    rw [div_le_iff₀ hw0']
    have e1 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6*(m:ℝ))
    linarith only [e1, hM]
  have h3 : 80*M/w ≤ 480 * (σ * m) := by rw [mul_div_assoc]; linarith only [h2]
  have h4 : δ * M ≤ 6 * (σ * m) := by
    have e1 := mul_le_mul_of_nonneg_right hδ M0
    have e2 := mul_le_mul_of_nonneg_left hM σ0
    linarith only [e1, e2]
  have e1 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 4*(n:ℝ) + 26 + 8*L)
  have e2 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8*(L:ℝ))
  have e3 := mul_le_mul_of_nonneg_left (add_le_add h2 hB) (by positivity : 0 ≤ 16*(L:ℝ)^2)
  unfold bnd Ks
  linarith only [h1, h4, hB, e1, e2, e3]

/-- Relations between the constants. -/
structure Cst (q ε₃ ρ₁ ρ' ξ ν ε D ε₂ σ Kb : ℝ) (L n : ℕ) : Prop where
  q0 : 0 < q
  q1 : q ≤ 1/5
  e0 : 0 < ε₃
  r0 : 0 < ρ₁
  x0 : 0 < ξ
  v0 : 0 < ν
  ep0 : 0 < ε
  D0 : 0 < D
  s0 : 0 < σ
  K0 : 0 ≤ Kb
  c1 : 152 * ρ₁ ≤ cs q
  c2 : 256 * ρ₁ / cs q ≤ ρ'
  e1 : 32 * ε₃ ≤ ρ₁
  e2 : 80 * ε₃ ≤ ρ'
  x1 : 20 * ξ ≤ ε₃
  x2 : 300 * ξ ≤ q
  p1 : 200 * ε ≤ ε₃ * ξ
  p2 : 1536 * ε ≤ q^2
  D1 : 16 * D ≤ ε
  L1 : 64 ≤ ε * L
  n1 : 1 ≤ D * n
  n2 : 10 ≤ ε₃ * 2^n
  n3 : 8 ≤ ν * 2^n
  n4 : 32 ≤ ρ₁ * 2^n
  t1 : 10 * (Ks n L Kb * σ + ε₂) ≤ ε₃ * ξ
  t2 : 256 * (Ks n L Kb * σ + ε₂) ≤ q * ε
  t3 : 10 * (Ks n L Kb * σ + ε₂) ≤ ε^2
  s1 : 6 * σ ≤ ν
  s2 : 2048 * σ ≤ q^2 * ε

theorem log_small {N x Lg : ℝ} (hN : 1 ≤ N) (hLg : Lg = log (1000 * N) + 1) (hx : Lg ≤ x) : exp (-x) ≤ 1 / (1000 * N) := by
  have h1 : exp (-x) ≤ exp (-(log (1000 * N))) := exp_le_exp.2 (by linarith only [hx, hLg])
  have h2 : exp (-(log (1000 * N))) = 1 / (1000 * N) := by rw [exp_neg, exp_log (by linarith only [hN]), one_div]
  rwa [h2] at h1

theorem exp3 : exp (-3) ≤ 1/16 := by
  have h1 : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h2 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  rw [h2]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)

set_option maxHeartbeats 1600000 in
theorem med_num (L : ℕ) (L2 : L % 2 = 0) {ε₂ : ℝ} (hε₂ : 0 < ε₂) : ∃ q₀ γ c₃ : ℝ, 0 < q₀ ∧ 0 < γ ∧ 0 < c₃ ∧
    ∀ {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ} {f₀ : Fin (m+1) → Fin (m+1)} {vt : Fin T → Fin (m+1)} {Bs : ℕ → Finset (Fin (m+1))}
      {E e₀ : ℕ} {u w' x v : Fin (m+1)} {B₀ : ℕ → Finset (Fin (m+1))} {Bk : Type} [Fintype Bk] {bv : Bk → ℕ → Fin (m+1)} {θ : Fin T → (Fin T → Fin (m+1)) → ℕ}
      (_ : Skel G X₀ C) (_ : COrd G X₀ C vt Bs) (_ : Valid G X₀ f₀) (_ : Strt₀ G X₀ f₀ E e₀ u w' x v B₀) (_ : Blks G C L bv) (_ : ∀ j g, θ j g < 2)
      (_ : ∀ j g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → θ j g = θ j g')
      (_ : ∀ g : Fin T → Fin (m+1), (∀ j, kd (vt j) = 0 → (g j).val % 2 = θ j g) → (∃ y, y ∉ C ∧ Even (G.degree y) ∧ ∀ β i, i < L → y ≠ bv β i) ∨
        ((∀ y, Even (G.degree y) → y ∈ C) ∧ (∑ y ∈ univ.filter (fun y => Even (G.degree y)), (clab vt f₀ g y).val) % 2 = 0))
      (_ : ∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2) (_ : kd u = 5) (_ : kd v = 5) (_ : ∀ i < 2*E, ∀ s ∈ B₀ i, kd s = 5)
      {q ε₃ ρ₁ ρ' ξ ν ε D σ Kb : ℝ} {n : ℕ} (_ : Cst q ε₃ ρ₁ ρ' ξ ν ε D ε₂ σ Kb L n)
      {i J w Y : ℕ} {τ c δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/5) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (hm : 1 ≤ m) (_ : i ≤ E) (_ : J = 65536 * 2^E * 2^n) (_ : ξ * m ≤ J) (_ : (J:ℝ) ≤ 2 * ξ * m)
      (_ : 5 * C.card ≤ 64 * 2^i) (_ : (C.card : ℝ) ≤ σ * m) (_ : 0 ≤ c) (_ : c * (1 + D) ≤ 1 - 2*q) (_ : 0 < w) (_ : 1 ≤ σ * w) (_ : 0 ≤ δ) (_ : δ ≤ σ) (_ : 2*w + 4 ≤ Y) (_ : 1664 * 2^i < Y) (_ : (Y:ℝ) ≤ σ * m)
      (_ : ∀ y ∈ X₀, kd y = 3 ∨ kd y = 4 → f₀ y ∈ Wk m i E (kd y) 0)
      {Pb : ℝ} (_ : ∀ k, k = 3 ∨ k = 4 → (1-ε) * (((m+1) * (1-q) - ct m J (65536 * 2^E) w c D) / 2) ≤ ((lvs G kd k).card : ℝ)) (_ : (1-ε) * ct m J (65536 * 2^E) w c D ≤ L * Fintype.card Bk)
      (_ : 0 < Fintype.card Bk ∨ c = 0) (_ : Nonempty Bk → 1 ≤ δ * Fintype.card Bk) (_ : ∀ k, k = 3 ∨ k = 4 → 1 ≤ δ * ((lvs G kd k).card : ℝ) ∧ Pb ≤ δ * ((lvs G kd k).card : ℝ))
      (_ : ∀ y ∈ C, ((lat G y).card : ℝ) ≤ Pb)
      {W : ℝ} (_ : 0 < W) (_ : ∀ j, kd (vt j) = 1 ∨ kd (vt j) = 2 → ((lat G (vt j)).card : ℝ) ≤ W) (_ : 0 ≤ Lc m Bool) (_ : W * Lc m Bool ≤ σ * m)
      (_ : Rel W (lvs G kd 1).card (64*2^i) C.card (Lc m Bool) ≤ σ * m) (_ : Rel W (lvs G kd 2).card (64*2^i) C.card (Lc m Bool) ≤ σ * m)
      (_ : 2 * ((lvs G kd 2).card : ℝ) / (64*2^E) ≤ Kb) (_ : (2 * (W * Lc m Bool) + 2*Kb + 2) * (log (1000 * ((m:ℝ)+1)) + 1) ≤ σ * m)
      (_ : q * ((m:ℝ)+1) - σ * m ≤ (lvs G kd 1).card) (_ : ((lvs G kd 1).card : ℝ) ≤ q * ((m:ℝ)+1)) (_ : ε * m / 8 ≤ (lvs G kd 2).card) (_ : ((lvs G kd 2).card : ℝ) ≤ ε * m / 4)
      (_ : 2*δ + 8*L/w ≤ q₀) (_ : σ ≤ γ) (_ : σ ≤ c₃) (_ : 768 ≤ ρ₁^2 * m) (_ : 24 ≤ cs q * m)
      (_ : prob (product (mcol m J q τ hq hq1 hτ hτ1 hm).P) (fun y => ¬ Lsts m (cs q) (drawn (Colours.sel 0) y)) ≤ 1/8)
      (_ : ∀ σ : {l // l ∈ lvs G kd 1} → Fin T, (∀ c, vt (σ c) = lp G c.1) → prob (both (product fun _ : Fin T => LargeTrees.Rows.unif m) (product (mcol m J q τ hq hq1 hτ hτ1 hm).P))
        (fun z => ¬ ∀ (C' : Type) [Fintype C'] (ι : C' → {l // l ∈ lvs G kd 1}) (Uc : {l // l ∈ lvs G kd 1} → Prop) (X : Finset (Nm m)),
          MEd (fun c => z.1 (σ c)) ι J ρ' ν (drawn (Colours.sel 0) z.2) X Uc → (ME X : Finset (LargeTrees.Rows.Md C' m)).val ∈ (med fun c' => z.1 (σ (ι c'))).T) ≤ 1/16), ∃ f', Valid G univ f' ∧ Set.EqOn f' f₀ ↑X₀ := by
  obtain ⟨q₀, γ, c₃, hq₀, hγ, hc₃, main⟩ := med_tree L hε₂
  refine ⟨q₀, γ, c₃, hq₀, hγ, hc₃, ?_⟩
  intro m T G X₀ C kd f₀ vt Bs E e₀ u w' x v B₀ Bk _ bv θ hk hO hf hst hb hθ hθl hpar hkX ku kv kB q ε₃ ρ₁ ρ' ξ ν ε D σ Kb n K i J w Y τ c δ hq hq1 hτ hτ1 hm hi eJ xJ Jx hC5 hCσ c0 cD hw hwσ δ0 δσ hYw hYH hYσ hX34
    Pb bW bB bB0 bB1 bW1 bP W hW0 hW ℓ0 aσ Rσ Rσ' hKb hBσ M1l M1u M2l M2u dq σγ σc hρm hcm hLs hR
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = m := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (lvs G kd 1).card := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = (lvs G kd 2).card := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = C.card := ⟨_, rfl⟩
  have L0 : 0 < L := Nat.pos_of_ne_zero fun h => by have := K.L1; rw [h, Nat.cast_zero, mul_zero] at this; linarith only [this]
  have hL0 : (0:ℝ) < L := Nat.cast_pos.2 L0
  have q0 := K.q0; have ep0 := K.ep0; have s0 := K.s0; have x0 := K.x0; have e0 := K.e0; have r0 := K.r0; have K0 := K.K0; have v0 := K.v0; have D0 := K.D0
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have Ks1 : 1936 ≤ Ks n L Kb := by
    have h1 := mul_nonneg (by positivity : 0 ≤ 4*(n:ℝ) + 26 + 8*L) (by positivity : 0 ≤ 6 + 6*Kb)
    have h2 := sq_nonneg (L:ℝ)
    unfold Ks; linarith only [h1, h2, hL0]
  have Kσ : 1936 * σ ≤ Ks n L Kb * σ := mul_le_mul_of_nonneg_right Ks1 s0.le
  have q2 : q^2 ≤ 1/25 := by
    have h1 := mul_le_mul_of_nonneg_left hq1 q0.le
    rw [sq]; linarith only [h1, hq1]
  have cs0 : 0 < cs q := by unfold cs; positivity
  have cs1 : cs q ≤ 1 := by
    have h1 : q^2/2 ≤ 1 := by linarith only [q2]
    have h2 : (q^2/2)^4 ≤ 1 := pow_le_one₀ (by positivity) h1
    unfold cs; linarith only [h2]
  have r1 : ρ₁ ≤ 1/152 := by linarith only [K.c1, cs1]
  have e1 : ε₃ ≤ 1/4864 := by linarith only [K.e1, r1]
  have x1 : ξ ≤ 1/97280 := by linarith only [K.x1, e1]
  have p1 : ε ≤ 1/38400 := by linarith only [K.p2, q2]
  have eξ : ε₃ * ξ ≤ ξ / 4864 := by have := mul_le_mul_of_nonneg_right e1 x0.le; linarith only [this]
  have eξ' : ε₃ * ξ ≤ ε₃ / 97280 := by have := mul_le_mul_of_nonneg_left x1 e0.le; linarith only [this]
  have σξ : 19360 * σ ≤ ε₃ * ξ := by linarith only [K.t1, Kσ, hε₂]
  have σq : 495616 * σ ≤ q * ε := by linarith only [K.t2, Kσ, hε₂]
  have hE1 : (1:ℝ) ≤ 2^E := one_le_pow₀ (by norm_num)
  have hn2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, J₀ = 65536 * 2^E := ⟨_, rfl⟩
  have hJJ : (J:ℝ) = J₀ * 2^n := by rw [eJ, hJ₀]; push_cast; ring
  have hJ0' : (J₀:ℝ) = 65536 * 2^E := by rw [hJ₀]; push_cast; ring
  have J₀0 : (0:ℝ) < J₀ := by rw [hJ0']; positivity
  rw [← hμ] at hm0 xJ Jx hCσ hYσ aσ Rσ Rσ' hBσ M1l M1u M2l M2u hρm hcm
  rw [← hM] at Rσ M1l M1u
  rw [← hM'] at Rσ' M2l M2u hKb
  rw [← hCc] at Rσ Rσ' hCσ
  have μ0 : 0 < μ := by linarith only [hm0]
  have hJJ₀ : (J₀:ℝ) ≤ J := by rw [hJJ]; exact le_mul_of_one_le_right J₀0.le hn2
  have ξμ : ξ * μ ≤ μ / 97280 := by have := mul_le_mul_of_nonneg_right x1 μ0.le; linarith only [this]
  have σμξ : 19360 * (σ * μ) ≤ ε₃ * (ξ * μ) := by have := mul_le_mul_of_nonneg_right σξ μ0.le; linarith only [this]
  have ε₃J : ε₃ * (ξ * μ) ≤ ε₃ * J := mul_le_mul_of_nonneg_left xJ e0.le
  have εξμ : ε₃ * (ξ * μ) ≤ ξ * μ / 4864 := by have := mul_le_mul_of_nonneg_right eξ μ0.le; linarith only [this]
  have σμ0 : 0 < σ * μ := by positivity
  have Y4 : (4:ℝ) ≤ Y := by exact_mod_cast (show 4 ≤ Y by omega)
  have M0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  have M'0 : 0 < M' := lt_of_lt_of_le (by positivity) M2l
  have C0 : 0 ≤ Cc := by rw [hCc]; exact Nat.cast_nonneg _
  -- `a`, `b`, `B`
  obtain ⟨a, ha⟩ : ∃ a, a = W * Lc m Bool := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hW0.le ℓ0
  rw [← ha] at aσ hBσ
  obtain ⟨b, hb'⟩ : ∃ b, b = 2 * M / (μ+1) := ⟨_, rfl⟩
  have b1 : b ≤ 2/5 := by rw [hb', div_le_iff₀ (by linarith only [μ0])]; have h1 := mul_le_mul_of_nonneg_right hq1 (by linarith only [μ0] : 0 ≤ μ+1); linarith only [M1u, h1]
  have b0 : 0 ≤ b := by rw [hb']; positivity
  obtain ⟨b', hb''⟩ : ∃ b', b' = 2 * M' / (64*2^E) := ⟨_, rfl⟩
  have b'0 : 0 ≤ b' := by rw [hb'']; positivity
  rw [← hb''] at hKb
  obtain ⟨Rl, hRl⟩ : ∃ Rl, Rl = Rel W M (64*2^i) Cc (Lc m Bool) := ⟨_, rfl⟩
  obtain ⟨Rl', hRl'⟩ : ∃ Rl', Rl' = Rel W M' (64*2^i) Cc (Lc m Bool) := ⟨_, rfl⟩
  rw [← hRl] at Rσ
  rw [← hRl'] at Rσ'
  obtain ⟨B, hB⟩ : ∃ B, B = 2*a + 2*Kb + 2 := ⟨_, rfl⟩
  rw [← hB] at hBσ
  have B2 : 2 ≤ B := by rw [hB]; linarith only [a0, K0]
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = log (1000 * (μ+1)) + 1 := ⟨_, rfl⟩
  rw [← hLg] at hBσ
  have lgn (z : ℝ) (h1 : 0 < z) (h2 : z ≤ 1000 * (μ+1)) : log z ≤ Lg - 1 := by rw [hLg, add_sub_cancel_right]; exact log_le_log h1 h2
  have Lg1 : 1 ≤ Lg := by have := lgn 1 one_pos (by linarith only [μ0]); rw [log_one] at this; linarith only [this]
  have Bσ : B ≤ σ * μ := (le_mul_of_one_le_right (by linarith only [B2]) Lg1).trans hBσ
  have hbY : b * Y ≤ 2/5 * (σ * μ) := mul_le_mul b1 hYσ (Nat.cast_nonneg _) (by norm_num)
  have hbY' : b' * Y ≤ Kb * (σ * μ) := mul_le_mul hKb hYσ (Nat.cast_nonneg _) K0
  -- `cr`, `Θ`
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = q * ε * μ / 64 := ⟨_, rfl⟩
  have cr0 : 0 < cr := by rw [hcr]; positivity
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = 3 * ε^2 * μ / 8 := ⟨_, rfl⟩
  have Θ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have Θcr : Θ / cr = 24 * ε / q := by rw [hΘ, hcr]; field_simp; ring
  have small (ε' : ℝ) (h : ε' ≤ ε₃ * ξ) : ε' * μ ≤ ε₃ * (ξ * μ) := by have := mul_le_mul_of_nonneg_right h μ0.le; linarith only [this]
  have T1 := mul_le_mul_of_nonneg_right K.t1 μ0.le
  have T2 := mul_le_mul_of_nonneg_right K.t2 μ0.le
  have T3 := mul_le_mul_of_nonneg_right K.t3 μ0.le
  have P1 := mul_le_mul_of_nonneg_right K.p1 μ0.le
  have P2 := mul_le_mul_of_nonneg_right K.p2 μ0.le
  have σqμ := mul_le_mul_of_nonneg_right σq μ0.le
  have fac : ε + D + 1/L ≤ 69/64 * ε := by
    have h1 : 1/(L:ℝ) ≤ ε/64 := by rw [div_le_iff₀ hL0]; linarith only [K.L1]
    linarith only [K.D1, h1]
  have hHσ : ((1664*2^i : ℕ) : ℝ) ≤ σ * m := by rw [← hμ]; exact (by exact_mod_cast hYH.le : ((1664*2^i : ℕ) : ℝ) ≤ Y).trans hYσ
  have tst {M R B : ℝ} (M0 : 0 ≤ M) (hM : M ≤ 6 * μ) (hR : R ≤ (6 + 6*Kb) * (σ * μ)) (hB : B ≤ σ * μ) : bnd m (1664*2^i) L n w ε D δ M R B + ε₂ * μ ≤ 69/64 * ε * M + (Ks n L Kb * σ + ε₂) * μ := by
    have h1 := bnd_le (ε:=ε) (D:=D) (L:=L) (n:=n) (M:=M) (R:=R) (B:=B) (by rw [← hμ]; exact μ0) s0.le hHσ hw hwσ δσ M0 (by rw [← hμ]; exact hM) (by rw [← hμ]; exact hR) (by rw [← hμ]; exact hB)
    have h2 := mul_le_mul_of_nonneg_right fac M0
    rw [← hμ] at h1
    linarith only [h1, h2]
  have R6 : 6 * (σ * μ) ≤ (6 + 6*Kb) * (σ * μ) := by have := mul_nonneg K0 σμ0.le; linarith only [this]
  have hNr : ((m+1 : ℕ) : ℝ) = μ + 1 := by rw [hμ]; push_cast; ring
  have Bexp : Lg ≤ c₃ * μ / B := by rw [le_div_iff₀ (by linarith only [B2])]; have := mul_le_mul_of_nonneg_right σc μ0.le; linarith only [this, hBσ]
  have Bexp' : Lg ≤ (q*ε*μ/64)^2 / (2*(B*M')) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : B * Lg * M' ≤ (σ * μ) * (ε * μ / 4) := mul_le_mul hBσ M2u M'0.le σμ0.le
    have h2 := mul_le_mul_of_nonneg_right K.s2 (by positivity : 0 ≤ ε * μ^2)
    linarith only [h1, h2]
  -- further products
  have J10 : 10 * (J₀:ℝ) ≤ ε₃ * J := by have := mul_le_mul_of_nonneg_right K.n2 J₀0.le; rw [hJJ]; linarith only [this]
  have J8 : 8 * (J₀:ℝ) ≤ ν * J := by have := mul_le_mul_of_nonneg_right K.n3 J₀0.le; rw [hJJ]; linarith only [this]
  have J32 : 32 * (J₀:ℝ) ≤ ρ₁ * J := by have := mul_le_mul_of_nonneg_right K.n4 J₀0.le; rw [hJJ]; linarith only [this]
  have hJμ : (J:ℝ) ≤ μ / 48640 := by linarith only [Jx, ξμ]
  have νJ : ν * J ≤ ν * μ / 48640 := by have := mul_le_mul_of_nonneg_left hJμ v0.le; linarith only [this]
  have ρJ : ρ₁ * J ≤ ρ₁ * μ / 48640 := by have := mul_le_mul_of_nonneg_left hJμ r0.le; linarith only [this]
  have ε₃μ : ε₃ * (ξ * μ) ≤ ε₃ * μ / 97280 := by have := mul_le_mul_of_nonneg_left ξμ e0.le; linarith only [this]
  have ε₃ρ : 32 * (ε₃ * μ) ≤ ρ₁ * μ := by have := mul_le_mul_of_nonneg_right K.e1 μ0.le; linarith only [this]
  have ξε₃ : 20 * (ξ * μ) ≤ ε₃ * μ := by have := mul_le_mul_of_nonneg_right K.x1 μ0.le; linarith only [this]
  have ε₃μ0 : 0 < ε₃ * μ := by positivity
  have σν : 6 * (σ * μ) ≤ ν * μ := by have := mul_le_mul_of_nonneg_right K.s1 μ0.le; linarith only [this]
  have bJ₀ : b * J₀ ≤ 2/5 * J₀ := mul_le_mul_of_nonneg_right b1 J₀0.le
  have bJ : b * J ≤ 2/5 * J := mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg _)
  have Bl (z : ℝ) (h1 : 0 < z) (h2 : z ≤ 1000 * (μ+1)) : B * log z ≤ σ * μ := (mul_le_mul_of_nonneg_left ((lgn z h1 h2).trans (by linarith only [])) (by linarith only [B2])).trans hBσ
  have MΘ : M * Θ / cr ≤ 48 * (ε * μ) := by
    rw [mul_div_assoc, Θcr]
    have h1 := mul_le_mul_of_nonneg_right M1u (by positivity : 0 ≤ 24 * ε / q)
    have h2 : q * (μ+1) * (24 * ε / q) = 24 * (ε * μ) + 24 * ε := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left hm0 ep0.le
    linarith only [h1, h2, h3]
  have MΘ' : M' * Θ / cr ≤ q * ε * μ / 256 := by
    rw [mul_div_assoc, Θcr]
    have h1 : 24 * ε / q ≤ q / 64 := by rw [div_le_iff₀ q0]; linarith only [K.p2]
    have h2 := mul_le_mul M2u h1 (by positivity) (by positivity)
    linarith only [h2]
  have νb : a + 2 * (M * ((2*(65536*2^E) + 5*Cc) / (μ+1))) ≤ 3 * (σ * μ) + 4/5 * J₀ := by
    have h1 : 2 * (M * ((2*(65536*2^E) + 5*Cc) / (μ+1))) = b * (2 * J₀ + 5 * Cc) := by rw [hb', hJ0']; ring
    have h2 := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ 2 * (J₀:ℝ) + 5 * Cc)
    rw [h1]; linarith only [h2, aσ, hCσ]
  have nat {x y : ℕ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have σμ1 : 1 ≤ σ * μ := by linarith only [Bσ, B2]
  have εμJ : ε * J ≤ 2 * (ε * (ξ * μ)) := by have := mul_le_mul_of_nonneg_left Jx ep0.le; linarith only [this]
  have ξq : 300 * (ε * (ξ * μ)) ≤ q * ε * μ := by have := mul_le_mul_of_nonneg_right K.x2 (by positivity : 0 ≤ ε * μ); linarith only [this]
  have qM : q * (ε * μ / 8) ≤ q * M' := mul_le_mul_of_nonneg_left M2l q0.le
  have εμm : ε ≤ ε * μ := le_mul_of_one_le_right ep0.le hm0
  have Mμ : M ≤ 2/5 * μ := by have := mul_le_mul_of_nonneg_right hq1 (by linarith only [μ0] : 0 ≤ μ+1); linarith only [M1u, this, hm0]
  have M'μ : M' ≤ μ := by have := mul_le_mul_of_nonneg_right p1 μ0.le; linarith only [M2u, this, μ0]
  have εM : ε * M ≤ 2/5 * (ε * μ) := by have := mul_le_mul_of_nonneg_left Mμ ep0.le; linarith only [this]
  have εM' : ε * M' ≤ ε^2 * μ / 4 := by have := mul_le_mul_of_nonneg_left M2u ep0.le; linarith only [this]
  rw [← hJ₀] at bW bB
  refine main hk hO hf hst hb hθ hθl hpar hkX ku kv kB (J₀:=J₀) (J:=J) (n:=n) (w:=w) (Y:=Y) hq hq1 hτ hτ1 hm hi hJ₀ ?_ hC5
    { q0 := hq, q4 := by linarith only [hq1], t0 := hτ, t1 := by linarith only [hτ1], c0 := c0, D0 := D0, cD := cD, J0 := by rw [hJ₀]; positivity, top := by rw [eJ, hJ₀], n1 := K.n1, Jm := ?_ }
    hw L2 L0 ep0.le (by linarith only [p1]) δ0 hYw hYH ?_ ?_ (nat hJJ₀) hX34 bW bB bB0 bB1 bW1 bP hW0 hW ha (b:=b) (by rw [hb', hM, hNr]) (Rl:=Rl) (by rw [hRl, hM, hCc]) (b':=b') (by rw [hb'', hM']) (Rl':=Rl') (by rw [hRl', hM', hCc]) rfl
    dq (R:=6*(σ*μ)) ?_ ?_ (R':=(6 + 6*Kb) * (σ*μ)) ?_ ?_ (Rf:=3*(σ*μ)) ?_ ?_ (B:=B) ?_ ?_ (by linarith only [B2]) ?_ ?_ hLs (b₁:=q*ε*μ/64) (by positivity) (b₂:=ρ₁*μ/8) (by positivity) ?_ ?_ hR
    (ε₃:=ε₃) (Θ:=Θ) (cr:=cr) (ρ₁:=ρ₁) ?_ ?_ ?_ ?_ e0.le cr0 Θ0 r0.le cs1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine nat ?_; push_cast; rw [← hμ]; linarith only [hJJ₀, hJμ, μ0]
  · refine nat ?_; push_cast; rw [← hμ]; linarith only [hJμ, μ0]
  · refine nat ?_; push_cast; linarith only [Y4, hYσ, σμξ, εξμ, xJ, σμ0]
  · refine nat ?_; push_cast; rw [← hμ]; linarith only [hYσ, σμξ, εξμ, ξμ, hJμ, μ0]
  · push_cast; linarith only [aσ, hbY, σμ0]
  · linarith only [Rσ, aσ]
  · push_cast; linarith only [aσ, hbY', σμ0]
  · linarith only [Rσ', aσ, R6]
  · push_cast; linarith only [hYσ]
  · rw [← hCc]; linarith only [hCσ, σμ0]
  · rw [hB]; linarith only [b1, K0]
  · rw [hB]; linarith only [hKb]
  · push_cast; rw [← hμ]
    have h1 := lgn (2*(8*(μ+1)+2)+1) (by positivity) (by linarith only [μ0])
    have h2 := mul_le_mul_of_nonneg_left (show log (2*(8*(μ+1)+2)+1) + 1 ≤ Lg by linarith only [h1]) (by linarith only [B2] : 0 ≤ B)
    have h3 := mul_le_mul_of_nonneg_right σγ μ0.le
    linarith only [h2, h3, hBσ]
  · push_cast; rw [← hμ]
    have h1 := mul_le_mul_of_nonneg_left (log_small (by linarith only [μ0]) hLg Bexp) (by positivity : 0 ≤ 6*(8*(μ+1)+2))
    refine h1.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only [μ0]
  · rw [hNr, ← hM']
    have h1 := mul_le_mul_of_nonneg_left (log_small (by linarith only [μ0]) hLg Bexp') (by positivity : 0 ≤ (μ+1)*2)
    have h2 : (μ+1)*2*(1/(1000*(μ+1))) = 1/500 := by field_simp; ring
    linarith only [h1, h2]
  · rw [hNr]
    have h1 : 3 ≤ (ρ₁*μ/8)^2 / (2*(1*(μ+1))) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hρm μ0.le
      linarith only [this, hm0]
    have h2 : exp (-((ρ₁*μ/8)^2 / (2*(1*(μ+1))))) ≤ exp (-3) := exp_le_exp.2 (by linarith only [h1])
    linarith only [h2, exp3]
  · rw [hNr, ← hμ]
    have h1 := tst (M:=3*(μ+1)) (R:=3*(σ*μ)) (B:=1) (by positivity) (by linarith only [hm0]) (by linarith only [R6, σμ0]) σμ1
    linarith only [h1, T1, P1, ε₃J, εμm, (by positivity : 0 ≤ ε * μ)]
  · rw [← hμ]
    have h1 := tst (M:=J) (R:=3*(σ*μ)) (B:=1) (Nat.cast_nonneg _) (by linarith only [hJμ, μ0]) (by linarith only [R6, σμ0]) σμ1
    rw [hcr]; linarith only [h1, T2, εμJ, ξq, (by positivity : 0 ≤ q * ε * μ)]
  · rw [← hμ, ← hM]
    have h1 := tst (M:=M) (R:=6*(σ*μ)) (B:=B) M0 (by linarith only [Mμ, μ0]) R6 Bσ
    linarith only [h1, T1, P1, ε₃J, εM, (by positivity : 0 ≤ ε * μ)]
  · rw [← hμ, ← hM']
    have h1 := tst (M:=M') (R:=(6 + 6*Kb)*(σ*μ)) (B:=B) M'0.le (by linarith only [M'μ, μ0]) le_rfl Bσ
    rw [hΘ]; linarith only [h1, T3, εM', (by positivity : 0 ≤ ε^2 * μ)]
  · rw [← hCc]; linarith only [hCσ, σμξ, ε₃J, σμ0]
  · linarith only [J10, J₀0]
  · linarith only [Rσ, aσ, σμξ, ε₃J, σμ0]
  · push_cast; linarith only [aσ, bJ₀, J10, σμξ, ε₃J, σμ0]
  · push_cast; rw [← hμ, ← hM]
    have h1 := Bl (2*(5*(μ+1))) (by positivity) (by linarith only [μ0])
    linarith only [h1, MΘ, P1, σμξ, ε₃J, σμ0]
  · rw [← hμ]; linarith only [Jx, ξε₃, ε₃μ0]
  · push_cast; rw [← hμ]; linarith only [aσ, bJ, Jx, ξε₃, σμξ, εξμ, σμ0]
  · rw [← hM', hcr]; linarith only [qM, Rσ', σqμ, σμ0]
  · push_cast; rw [← hμ, ← hM']
    have h1 := Bl (2*(5*(μ+1))) (by positivity) (by linarith only [μ0])
    rw [hcr] at MΘ' ⊢; linarith only [h1, MΘ', σqμ, σμ0]
  · rw [hM'] at M'0; exact_mod_cast M'0
  · rw [← hμ]
    have h1 : 3/μ ≤ cs q/8 := by rw [div_le_iff₀ μ0]; linarith only [hcm]
    linarith only [h1, K.c1, K.e1, r0]
  · have h1 : 128*ρ₁/cs q = 256*ρ₁/cs q/2 := by ring
    rw [h1]; linarith only [K.c2, K.e2]
  · push_cast; rw [← hμ]
    have h1 := Bl (4*(μ+1)) (by positivity) (by linarith only [μ0])
    linarith only [h1, σμξ, ε₃μ, ε₃μ0]
  · rw [← hμ, ← hM]; linarith only [Mμ, μ0]
  · rw [hNr, ← hμ, ← hM, ← hCc, ← ha]; linarith only [νb, J8, νJ, σν, (by positivity : 0 < ν * μ)]
  · rw [hNr, ← hμ, ← hM, ← hCc, ← ha]; linarith only [νb, J32, ρJ, M1l, σμξ, ε₃μ, ε₃ρ, ε₃μ0]

end LargeTrees.Place

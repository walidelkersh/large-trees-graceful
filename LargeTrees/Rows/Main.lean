import LargeTrees.Rows.Edit
import LargeTrees.Rows.Mean
import LargeTrees.Rows.Tests

/-!
# Lemma `rows`

`likely`: a random colouring is `Good` with probability tending to one, uniformly in the laws.
`rows`: hence with probability tending to one, all edited sets of equal size and even combined sum
split into rows `(a, y, |a - y|)`. The laws of the marks may depend on the label colour of the same
integer; only the marginals `q`, `q`, `pd` matter.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Colour RandomTree.Rounding
open scoped Classical

theorem len_ratio {K τ N l : ℝ} (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1)
    (hN : 9/10 ≤ N) (hN' : N ≤ 11/10) (h : |l - N| ≤ K*τ^2) :
    0 < l ∧ N/(l*(1 + (2*K+5)*τ^2)) ≤ 1 - 3*τ^2 ∧
      1 - (10*K+22)*τ^2 ≤ N/(l*(1 + (2*K+5)*τ^2)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨x, hx⟩ : ∃ x, x = τ^2 := ⟨_, rfl⟩
  rw [← hx] at hs h1 h2 ⊢
  have hx0 : 0 < x := by rw [hx]; positivity
  have a1 : 100*x*(K+1) ≤ 1 := by
    nlinarith only [hs, mul_nonneg (mul_nonneg hK hx0.le) hK, mul_nonneg hK hx0.le]
  have a2 : 100*x*(K+1)*K ≤ 1 := by nlinarith only [hs, mul_nonneg hK hx0.le, hx0]
  have a3 : 0 ≤ K*x := by positivity
  have a4 : 0 ≤ K*(K*x) := by positivity
  have hl : 4/5 ≤ l := by nlinarith only [h1, hN, a1, hx0]
  have hl0 : 0 < l := by linarith only [hl]
  have hZ : 0 < 1 + (2*K+5)*x := by positivity
  refine ⟨hl0, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have b1 : 1 + (2*K+1)*x ≤ (1 - 3*x)*(1 + (2*K+5)*x) := by
      nlinarith only [mul_le_mul_of_nonneg_left a1 hx0.le, hx0, a3]
    have b2 : N ≤ (1 + (2*K+1)*x)*(N - K*x) := by
      nlinarith only [mul_le_mul_of_nonneg_left hN (mul_nonneg (by positivity : 0 ≤ 2*K+1) hx0.le),
        mul_le_mul_of_nonneg_left a2 hx0.le, a3, hx0, mul_nonneg a3 hx0.le]
    have b3 : (1 + (2*K+1)*x)*(N - K*x) ≤ (1 + (2*K+1)*x)*l :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
    have b4 := mul_le_mul_of_nonneg_right b1 hl0.le
    linarith only [b2, b3, b4]
  · rw [le_div_iff₀ (by positivity)]
    have b0 : 0 ≤ 1 - (10*K+22)*x := by nlinarith only [a1, a3]
    have b1 : l*(1 + (2*K+5)*x) ≤ N + (5*K+11)*x := by
      have c1 : l*(1 + (2*K+5)*x) ≤ (N + K*x)*(1 + (2*K+5)*x) :=
        mul_le_mul_of_nonneg_right (by linarith only [h2]) hZ.le
      have c2 : N*((2*K+5)*x) ≤ 11/10*((2*K+5)*x) :=
        mul_le_mul_of_nonneg_right hN' (by positivity)
      have c3 : K*x*((2*K+5)*x) ≤ x := by
        nlinarith only [mul_le_mul_of_nonneg_left a2 hx0.le, mul_nonneg a3 hx0.le, hx0,
          mul_nonneg a3 a3]
      nlinarith only [c1, c2, c3, a3, hx0]
    refine (mul_le_mul_of_nonneg_left b1 b0).trans ?_
    have c1 : 0 ≤ (10*K+22)*x*(5*K+11)*x := by positivity
    have c2 : (10*K+22)*x*(9/10) ≤ (10*K+22)*x*N := mul_le_mul_of_nonneg_left hN (by positivity)
    nlinarith only [c1, c2, a3, hx0]

theorem half_small {B m t : ℝ} (hm : 0 < m) (h : 4*B ≤ m*t) : 2*(B/m) ≤ t/2 := by
  rw [mul_div_assoc', div_le_iff₀ hm]; linarith only [h]

theorem quarter_small {B m t : ℝ} (hm : 0 < m) (h : 8*B ≤ m*t) : 2*B/m ≤ t/4 := by
  rw [div_le_iff₀ hm]; linarith only [h]

theorem bad_sum {a b x y u v t n : ℝ} (h1 : a ≤ b) (h2 : b = x + 2*y) (h3 : x ≤ t/4)
    (h4 : u + v = n) (h5 : 8*y ≤ t) (h6 : 2*n ≤ t) : a + u + v ≤ t := by
  linarith only [h1, h2, h3, h4, h5, h6]

theorem prob_sub {B : Type} [Fintype B] (p : Law B) {U V : B → Prop} (h : ∀ x, U x → V x) :
    prob p (fun x => ¬ V x) ≤ prob p (fun x => ¬ U x) := by
  unfold prob
  refine RandomTree.Colour.mono _ fun x => ?_
  by_cases hU : U x
  · simp [hU, h x hU]
  · rw [if_pos hU]; split <;> norm_num

/-- Hypotheses on the colouring. -/
structure Marks (m J : ℕ) (q τ K : ℝ) (pd : ℕ → ℝ) {𝒜 : Type} [Fintype 𝒜]
    (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) : Prop where
  half : 2*J ≤ m
  near : ∀ d : ℕ, 1 ≤ d → d + J ≤ m → |pd d - q*(1 + τ*(1 - 2*d/m))| ≤ q*(K*τ^2)
  lab : ∀ i, i ≠ 2 → ∀ x, 1 ≤ x → x ≤ m → pr P sel (ob i x) = q
  len : ∀ d, 1 ≤ d → d + J ≤ m → pr P sel (ob 2 d) = pd d

variable {q K τ ξ ε₀ : ℝ}

theorem slope {m d : ℕ} (ht : 0 < τ) (hm : 1 ≤ m) (hd : d ≤ m) :
    -τ ≤ τ*(1 - 2*d/m) ∧ τ*(1 - 2*d/m) ≤ τ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (d:ℝ)/m ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast hd)
  have h2 : 0 ≤ (d:ℝ)/m := by positivity
  have h3 : 1 - 2*(d:ℝ)/m = 1 - 2*(d/m) := by ring
  rw [h3]
  constructor <;> nlinarith only [h1, h2, ht]

theorem small_tau (hK : 0 ≤ K) (hs : 100*(K+1)^2*τ^2 ≤ 1) : τ ≤ 1/10 ∧
    K*τ^2 ≤ 1/100 ∧ (2*K+5)*τ^2 ≤ 1 := by
  have h1 : 100*τ^2 ≤ 1 := by
    nlinarith only [hs, mul_nonneg hK (sq_nonneg τ), mul_nonneg (mul_nonneg hK hK) (sq_nonneg τ)]
  refine ⟨by nlinarith only [h1], ?_, ?_⟩ <;>
  nlinarith only [hs, mul_nonneg hK (sq_nonneg τ), mul_nonneg (mul_nonneg hK hK) (sq_nonneg τ),
    sq_nonneg τ]

/-- The weights are defined. -/
theorem Marks.cfg {m J : ℕ} {pd : ℕ → ℝ} {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜}
    {sel : 𝒜 → Fin 3 → Prop} (h : Marks m J q τ K pd P sel) (hq : 0 < q) (hq1 : q ≤ 1)
    (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1) (hm : 1 ≤ m) (hJ : 2/(τ^3)^2 ≤ J) :
    Cfg m J q τ (1 + (2*K+5)*τ^2) pd := by
  obtain ⟨t1, t2, t3⟩ := small_tau hK hs
  have hd (d : ℕ) (h1 : 1 ≤ d) (h2 : d + J ≤ m) : q/2 ≤ pd d ∧ pd d ≤ 2*q := by
    obtain ⟨a1, a2⟩ := abs_le.1 (h.near d h1 h2)
    obtain ⟨b1, b2⟩ := slope (d:=d) ht hm (by omega)
    have c1 := mul_le_mul_of_nonneg_left (b1.trans' (neg_le_neg t1)) hq.le
    have c2 := mul_le_mul_of_nonneg_left (b2.trans t1) hq.le
    have c3 := mul_le_mul_of_nonneg_left t2 hq.le
    constructor <;> linarith only [a1, a2, c1, c2, c3, hq]
  have t4 : τ^3 ≤ 1/10 := by
    have : τ^3 ≤ (1/10)^3 := pow_le_pow_left₀ ht.le t1 3
    linarith only [this]
  exact ⟨hq, hq1, ht, t1, le_add_of_nonneg_right (by positivity), by linarith only [t3], hm,
    by have := h.half; omega, ⟨by positivity, t4, hJ⟩, fun d h1 h2 => (hd d h1 h2).1,
    fun d h1 h2 => (hd d h1 h2).2⟩

/-- Expected loads under the marks. -/
theorem Marks.loads {m J : ℕ} {pd : ℕ → ℝ} {𝒜 : Type} [Fintype 𝒜] {P : Fin (m+1) → Law 𝒜} {sel : 𝒜 → Fin 3 → Prop}
    (hM : Marks m J q τ K pd P sel) (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1) (hm1 : 1 ≤ m)
    (hJ' : 2/(τ^3)^2 ≤ (J:ℝ)) (hξ : 0 < ξ) (hJ : ξ*m ≤ J) :
    (∀ s, EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) s ≤ 1 - 3*τ^2) ∧ ∀ d, 1 ≤ d → d + J ≤ m →
      1 - (10*K+22)*τ^2 - 2*((2/q^2 + 2/(q^2*τ^3*ξ))/m) ≤ EL (wt m J q τ (1 + (2*K+5)*τ^2) pd) (pr P sel) (ob 2 d) := by
  obtain ⟨t1, t2, t3⟩ := small_tau hK hs
  have hC := hM.cfg hq hq1 hK ht hs hm1 hJ'
  set Z := 1 + (2*K+5)*τ^2 with hZ
  have hlen {d : ℕ} (d1 : 1 ≤ d) (d2 : d + J ≤ m) :
      (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) ≤ 1 - 3*τ^2 ∧
      1 - (10*K+22)*τ^2 ≤ (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) := by
    obtain ⟨b1, b2⟩ := slope (d:=d) ht hm1 (by omega)
    have h4 : |pd d/q - (1 + τ*(1 - 2*d/m))| ≤ K*τ^2 := by
      have h5 := hM.near d d1 d2
      have h6 : pd d/q - (1 + τ*(1 - 2*d/m)) = (pd d - q*(1 + τ*(1 - 2*d/m)))/q := by
        rw [sub_div, mul_div_cancel_left₀ _ hq.ne']
      rw [h6, abs_div, abs_of_pos hq, div_le_iff₀ hq]
      linarith only [h5]
    obtain ⟨c1, c2, c3⟩ := len_ratio hK ht hs (by linarith only [b1, t1])
      (by linarith only [b2, t1]) h4
    have h7 : (1 + τ*(1 - 2*d/m))*(q/(pd d*Z)) = (1 + τ*(1 - 2*d/m))/(pd d/q*Z) := by
      have := hC.pd_pos d1 d2
      have hZ0 : 0 < Z := one_pos.trans_le hC.z1
      rw [mul_div_assoc', div_mul_eq_mul_div, div_div_eq_mul_div]
    rw [h7]
    exact ⟨c2, c3⟩
  refine ⟨fun s => ?_, fun d d1 d2 => ?_⟩
  · by_cases hs2 : s.1 = 2
    · by_cases ho : 1 ≤ s.2.val ∧ s.2.val + J ≤ m
      · have h6 := (hC.avg_len hM.lab hM.len hξ hJ ho.1 ho.2).1
        have h7 : (ob 2 s.2.val : Nm m) = s := by rw [← hs2]; exact ob_eta s
        rw [h7] at h6
        exact h6.trans (hlen ho.1 ho.2).1
      · rw [Cfg.avg_out hs2 ho]
        nlinarith only [t1, ht]
    · refine (hC.avg_label hM.lab hM.len hs2).trans ?_
      rw [div_le_iff₀ (one_pos.trans_le hC.z1), hZ]
      have h6 : τ^3 ≤ τ^2/10 := by nlinarith only [mul_le_mul_of_nonneg_left t1 (sq_nonneg τ)]
      have h7 : τ^2*((2*K+5)*τ^2) ≤ τ^2*(1/10) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
        nlinarith only [hs, mul_nonneg hK (sq_nonneg τ),
          mul_nonneg (mul_nonneg hK hK) (sq_nonneg τ), sq_nonneg τ]
      nlinarith only [h6, h7, mul_nonneg hK (sq_nonneg τ), sq_nonneg τ]
  · have h5 := (hC.avg_len hM.lab hM.len hξ hJ d1 d2).2
    have h6 := (hlen d1 d2).2
    linarith only [h5, h6]

/-- **Typical colourings.** -/
theorem likely (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (ht : 0 < τ) (hs : 100*(K+1)^2*τ^2 ≤ 1)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hε : 0 < ε₀) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J → 2/(τ^3)^2 ≤ (J:ℝ) → ∀ (pd : ℕ → ℝ) (𝒜 : Type)
      [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop), Marks m J q τ K pd P sel →
      prob (product P) (fun y => ¬ Good m J q τ (1 + (2*K+5)*τ^2) pd ((q/2)^5/40)
        ((10*K+23)*τ^2) (drawn sel y)) ≤ ε₀ := by
  obtain ⟨t1, t2, t3⟩ := small_tau hK hs
  set Z := 1 + (2*K+5)*τ^2 with hZ
  obtain ⟨c, hc⟩ : ∃ c, c = (q/2)^5/40 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hpc : (q/2)^5 = 40*c := by rw [hc]; ring
  rw [← hc]
  set B := 2/q^2 + 2/(q^2*τ^3*ξ) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨m₁, h1, hcount⟩ := counts (p₀:=q/2) (η:=c*ξ) (ε:=ε₀/2) 4 (by positivity)
    (by linarith only [hq1]) (by positivity) (by positivity)
  obtain ⟨m₂, h2, hload⟩ := typical (D:=2*B) (η:=τ^2/2) (ε:=ε₀/2) (by positivity) (by positivity)
    (by positivity)
  obtain ⟨m₃, h3⟩ := exists_nat_ge (4/ξ + 4*B/τ^2 + 100)
  refine ⟨max m₁ (max m₂ m₃), h1.trans (le_max_left _ _), fun m hm J hJ hJ' pd 𝒜 _ P sel hM => ?_⟩
  have hm1 : 1 ≤ m := h1.trans ((le_max_left _ _).trans hm)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hm3 : 4/ξ + 4*B/τ^2 + 100 ≤ m := h3.trans (by
    exact_mod_cast (le_max_right m₂ m₃).trans ((le_max_right _ _).trans hm))
  have e1 : 0 ≤ 4/ξ := by positivity
  have e2 : 0 ≤ 4*B/τ^2 := by positivity
  have hm100 : (100:ℝ) ≤ m := by linarith only [hm3, e1, e2]
  have hm100' : 100 ≤ m := by exact_mod_cast hm100
  have h24 : 100*(m:ℝ)^2 ≤ 100*(m:ℝ)^4 := by
    linarith only [pow_le_pow_right₀ (by linarith only [hm100] : (1:ℝ) ≤ m) (by norm_num : 2 ≤ 4)]
  have hξm : 4 ≤ ξ*m := by rw [mul_comm]; exact (div_le_iff₀ hξ).1 (by linarith only [hm3, e2])
  have hBm : 2*(B/m) ≤ τ^2/2 := half_small hm0
    ((div_le_iff₀ (by positivity)).1 (show 4*B/τ^2 ≤ m by linarith only [hm3, e1]))
  have hC : Cfg m J q τ Z pd := hM.cfg hq hq1 hK ht hs hm1 hJ'
  have hJ2 := hM.half
  have hl (i : Fin 3) (hi : i ≠ 2) (x : ℕ) (hx : 1 ≤ x) (hxm : x ≤ m) :
      q/2 ≤ pr P sel (ob i x) := by rw [hM.lab i hi x hx hxm]; linarith only [hq]
  have hd (d : ℕ) (h1 : 1 ≤ d) (h2 : d + J ≤ m) : q/2 ≤ pr P sel (ob 2 d) := by
    rw [hM.len d h1 h2]; exact hC.lo d h1 h2
  -- the counts
  let ι := (Fin 3 × Fin (m+1) × Bool) ⊕ (Fin 3 × Fin (m+1) × Fin (m+1)) ⊕
    (Fin (m+1) × Fin (m+1)) ⊕ Fin (m+1)
  let A : ι → Finset ℕ := Sum.elim
    (fun k => if k.1 ≠ 2 ∧ 1 ≤ k.2.1.val then A₁ m J k.2.1.val k.2.2 else ∅) (Sum.elim
    (fun k => if k.1 ≠ 2 ∧ 1 ≤ k.2.1.val ∧ 1 ≤ k.2.2.val ∧ k.2.1.val % 2 = k.2.2.val % 2 then
      A₂ m k.2.1.val k.2.2.val else ∅) (Sum.elim
    (fun k => if 1 ≤ k.1.val ∧ 1 ≤ k.2.val then A₃ m k.1.val k.2.val else ∅)
    (fun d => if 1 ≤ d.val ∧ d.val < m then A₄ m d.val else ∅)))
  let S : ι → ℕ → Finset (Nm m) := Sum.elim (fun k => S₁ m k.1 k.2.1.val) (Sum.elim
    (fun k u => (swL m k.1 k.2.1.val k.2.2.val u).toFinset) (Sum.elim
    (fun k => S₃ m k.1.val k.2.val) (fun d => S₄ m d.val)))
  have hPat (k : ι) : Pat m (q/2) (pr P sel) (A k) (S k) := by
    rcases k with ⟨i, x, b⟩ | ⟨i, s, t⟩ | ⟨s, t⟩ | d
    · simp only [A, S, Sum.elim_inl]
      split
      · exact pat₁ hl hd i x b
      · exact Pat.none _
    · simp only [A, S, Sum.elim_inl, Sum.elim_inr]
      split
      · next h4 =>
          exact pat₂ hl hd hJ2 h4.1 h4.2.1 (Nat.lt_succ_iff.1 s.2) h4.2.2.1
            (Nat.lt_succ_iff.1 t.2) h4.2.2.2
      · exact Pat.none _
    · simp only [A, S, Sum.elim_inl, Sum.elim_inr]
      split
      · next h4 => exact pat₃ hl h4.1 h4.2
      · exact Pat.none _
    · simp only [A, S, Sum.elim_inr]
      split
      · next h4 => exact pat₄ hl h4.1 h4.2
      · exact Pat.none _
  have ev1 := hcount m ((le_max_left _ _).trans hm) 𝒜 P sel ι (by
      refine le_trans ?_ h24
      simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      nlinarith only [hm100]) A S (fun k => (hPat k).le) (fun k => (hPat k).ok)
    (fun k => (hPat k).deg)
  -- the loads
  have hwt (e) := hC.wt_bd hξ hJ e
  have ev2 := hload m ((le_max_left m₂ m₃).trans ((le_max_right _ _).trans hm)) 𝒜 P sel (Nm m)
    (Nm m × Nm m × Nm m) (by
      refine le_trans ?_ h24
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith only [hm100]) (fun s e => (tri e).erase s)
    (fun s e => if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0)
    (fun s e => by dsimp only; split; exacts [(hwt e).1, le_rfl])
    (fun s e he => by
      dsimp only at he ⊢
      by_cases h4 : s ∈ tri e ∧ nc e
      · rw [if_pos h4] at he
        obtain ⟨r, a⟩ := lift_row he
        have g := gap_row r
        obtain ⟨n1, n2⟩ := h4.2
        have a3 := a.2.2.1
        have n3 : e.1.2.val ≠ e.2.1.2.val := by unfold gap at a3; omega
        refine apart_of fun u hu v hv hne => ?_
        rcases tri_part r (mem_of_mem_erase hu) with ⟨-, u1⟩ | ⟨-, u1⟩ | ⟨-, u1⟩ <;>
        rcases tri_part r (mem_of_mem_erase hv) with ⟨-, u2⟩ | ⟨-, u2⟩ | ⟨-, u2⟩ <;>
        rw [u1, u2] at hne ⊢ <;>
        first
        | exact absurd rfl hne
        | exact n1
        | exact n1.symm
        | exact n2
        | exact n2.symm
        | exact n3
        | exact n3.symm
      · exact absurd (if_neg h4) he)
    (fun s v => by
      obtain ⟨R, hR⟩ : ∃ R : Finset (Nm m × Nm m × Nm m), ∀ e, e ∈ R ↔
          ((num m).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e ∧ v ≠ s) :=
        ⟨univ.filter _, fun e => mem_filter.trans (and_iff_right (mem_univ _))⟩
      have h4 (e : Nm m × Nm m × Nm m) : (if v ∈ (tri e).erase s then
          (if s ∈ tri e ∧ nc e then wt m J q τ Z pd e else 0) else 0) ≤
          if e ∈ R then B/m else 0 := by
        have h0 : 0 ≤ if e ∈ R then B/m else 0 := by split <;> positivity
        by_cases h5 : v ∈ (tri e).erase s
        · rw [if_pos h5]
          by_cases h6 : s ∈ tri e ∧ nc e
          · rw [if_pos h6]
            by_cases h7 : wt m J q τ Z pd e = 0
            · rw [h7]; exact h0
            · obtain ⟨h8, h9⟩ := mem_erase.1 h5
              rw [if_pos ((hR e).2 ⟨(lift_row h7).1, h6.1, h9, h8⟩)]
              exact (hwt e).2
          · rw [if_neg h6]; exact h0
        · rw [if_neg h5]; exact h0
      refine (sum_le_sum fun e _ => h4 e).trans ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hvs : v = s
      · have : R = ∅ := eq_empty_of_forall_not_mem fun e he => ((hR e).1 he).2.2.2 hvs
        rw [this]; norm_num
      · exact_mod_cast two_rows (Ne.symm hvs) fun e he =>
          ⟨((hR e).1 he).1, ((hR e).1 he).2.1, ((hR e).1 he).2.2.1⟩)
  refine (prob_sub (product P) fun y hy => ?_).trans
    ((prob_and _ ev1 ev2).trans (le_of_eq (add_halves ε₀)))
  obtain ⟨y1, y2⟩ := hy
  rw [hpc] at y1
  have hcξ : c*ξ*m ≤ c*m := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0.le hξ1) hm0.le
  have hcm := mul_pos hc0 hm0
  have hcm' := mul_le_mul_of_nonneg_left hm100 hc0.le
  have hm10 : (m:ℝ)/10 - 1 ≤ (m/10 : ℕ) := by
    have : (m:ℝ) ≤ 10*(m/10 : ℕ) + 10 := by exact_mod_cast (by omega : m ≤ 10*(m/10) + 10)
    linarith only [this]
  have hT (s : Nm m) : |T (wt m J q τ Z pd) s (drawn sel y) - EL (wt m J q τ Z pd) (pr P sel) s| ≤
    τ^2/2 := y2 s
  have hL := hM.loads hq hq1 hK ht hs hm1 hJ' hξ hJ
  refine ⟨fun s => ?_, fun d d1 d2 => ?_, fun i hi x hx hxm b => ?_,
    fun i hi s t s1 s2 t1 t2 hne hp => ?_, fun s t s1 t1 s2 t2 hne => ?_, fun d d1 d2 => ?_⟩
  · have h4 := (abs_le.1 (hT s)).2
    have h5 := hL.1 s
    linarith only [h4, h5, sq_nonneg τ]
  · have h4 := (abs_le.1 (hT (ob 2 d))).1
    have h5 := hL.2 d d1 d2
    linarith only [h4, h5, hBm]
  · have h4 := y1 (.inl (i, ⟨x, Nat.lt_succ_of_le hxm⟩, b))
    simp only [A, S, Sum.elim_inl] at h4
    rw [if_pos ⟨hi, hx⟩] at h4
    have h5 : ((m/10 : ℕ) : ℝ) ≤ (A₁ m J x b).card := by
      exact_mod_cast card₁ hm100' hJ2 hx hxm b
    have h6 := mul_le_mul_of_nonneg_left (hm10.trans h5) (show 0 ≤ 40*c by positivity)
    refine le_trans (by linarith only [h6, hcξ, hcm', hcm]) (h4.trans (Nat.cast_le.2 (card_le_card
      fun z hz => ?_)))
    obtain ⟨h7, h8⟩ := mem_filter.1 hz
    obtain ⟨h9, h10, -, h11, h12, -⟩ := mem_filter.1 h7
    exact mem_filter.2 ⟨mem_filter.2 ⟨h9, h10, h11, h12⟩, h8⟩
  · have h4 := y1 (.inr (.inl (i, ⟨s, Nat.lt_succ_of_le s2⟩, ⟨t, Nat.lt_succ_of_le t2⟩)))
    simp only [A, S, Sum.elim_inl, Sum.elim_inr] at h4
    rw [if_pos ⟨hi, s1, t1, hp⟩] at h4
    have h5 : (m:ℝ)/2 - 8 ≤ (A₂ m s t).card := by
      have : (m:ℝ) ≤ 2*(A₂ m s t).card + 16 := by
        exact_mod_cast (by have := card₂ (m:=m) s t; omega : m ≤ 2*(A₂ m s t).card + 16)
      linarith only [this]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 40*c by positivity)
    refine le_trans (by linarith only [h6, hcξ, hcm', hcm]) (h4.trans (Nat.cast_le.2 (card_le_card
      fun z hz => ?_)))
    obtain ⟨h7, h8⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨(mem_sdiff.1 h7).1, h8⟩
  · have h4 := y1 (.inr (.inr (.inl (⟨s, by omega⟩, ⟨t, by omega⟩))))
    simp only [A, S, Sum.elim_inl, Sum.elim_inr] at h4
    rw [if_pos ⟨s1, t1⟩] at h4
    have h5 : ((m/10 : ℕ) : ℝ) ≤ (A₃ m s t).card := by exact_mod_cast card₃ s2 t2
    have h6 := mul_le_mul_of_nonneg_left (hm10.trans h5) (show 0 ≤ 40*c by positivity)
    refine le_trans (by linarith only [h6, hcξ, hcm', hcm]) (h4.trans (Nat.cast_le.2 (card_le_card
      fun z hz => ?_)))
    obtain ⟨h7, h8⟩ := mem_filter.1 hz
    obtain ⟨h9, -, h10⟩ := mem_filter.1 h7
    exact mem_filter.2 ⟨mem_filter.2 ⟨h9, h10⟩, h8⟩
  · have hJpos := hC.Jpos
    have h4 := y1 (.inr (.inr (.inr ⟨d, by omega⟩)))
    simp only [A, S, Sum.elim_inr] at h4
    rw [if_pos ⟨d1, by omega⟩] at h4
    have h5 : ((m-d : ℕ) : ℝ) ≤ 3*(A₄ m d).card + 3 := by exact_mod_cast card₄ d1
    have h7 : (J:ℝ) ≤ (m-d : ℕ) := by exact_mod_cast (by omega : J ≤ m - d)
    have h8 := mul_le_mul_of_nonneg_left (hJ.trans h7) hc0.le
    have h9 := mul_le_mul_of_nonneg_left (hξm.trans (hJ.trans h7)) hc0.le
    have h10 := mul_le_mul_of_nonneg_left h5 hc0.le
    refine le_trans (by linarith only [h8, h9, h10, hc0]) h4

/-- **Typical colourings and all their edits give exact partitions.** -/
theorem exact_of_good (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) : ∃ τ₀ : ℝ, 0 < τ₀ ∧
    ∀ τ, 0 < τ → τ ≤ τ₀ → 100*(K+1)^2*τ^2 ≤ 1 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J → ∀ pd, Cfg m J q τ (1 + (2*K+5)*τ^2) pd →
        ∀ G, Good m J q τ (1 + (2*K+5)*τ^2) pd ((q/2)^5/40) ((10*K+23)*τ^2) G →
        ∀ X, Edits m J ρ X G → (objs m X).val ∈ (num m).T := by
  obtain ⟨c, hc⟩ : ∃ c, c = (q/2)^5/40 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    have : (q/2)^5 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hq1])
    rw [hc]; linarith only [this]
  rw [← hc]
  have hL0 : 0 < stabL (c^2/4) := by unfold stabL stab; positivity
  set L := stabL (c^2/4) with hL
  refine ⟨min (1/(10*(K+1))) (c/(1440*q^2*(10*K+25)*L)), lt_min (by positivity) (by positivity),
    fun τ ht hτ => ?_⟩
  have hτ1 := hτ.trans (min_le_left _ _)
  have hτ2 := hτ.trans (min_le_right _ _)
  have hs : 100*(K+1)^2*τ^2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hτ1
    have h1 : (τ*(10*(K+1)))^2 ≤ 1 := pow_le_one₀ (by positivity) hτ1
    linarith only [h1]
  refine ⟨hs, ?_⟩
  rw [le_div_iff₀ (by positivity)] at hτ2
  set N := 4/q^2 + 8*(2/(q^2*τ^3)) with hN
  have hN0 : 0 < N := by positivity
  refine ⟨min (c/8) (τ^2/(2*N)), lt_min (by positivity) (by positivity), fun ξ hξ hξ1 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (c/8) (τ^2/(2*N)) := ⟨_, rfl⟩
  rw [← hρ]
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by positivity) (by positivity)
  have hρ1 : 8*ρ ≤ c := by have := min_le_left (c/8) (τ^2/(2*N)); rw [← hρ] at this; linarith only [this]
  have hρ2 : 2*(ρ*N) ≤ τ^2 := by
    have := min_le_right (c/8) (τ^2/(2*N))
    rw [← hρ, le_div_iff₀ (by positivity)] at this
    linarith only [this]
  set B := 2/q^2 + 2/(q^2*τ^3*ξ) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨g, hg0, hg1, hg2, hg3, hg4⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ c^2/4/8 ∧ 16*g ≤ c*ξ ∧
      8*(g*B) ≤ τ^2 ∧ g ≤ τ^2 := by
    refine ⟨min (min (c^2/4/8) (c*ξ/16)) (min (τ^2/(8*B)) (τ^2)), lt_min (lt_min (by positivity)
      (by positivity)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    · have := (min_le_left (min (c^2/4/8) (c*ξ/16)) (min (τ^2/(8*B)) (τ^2))).trans (min_le_right _ _)
      linarith only [this]
    · have := (min_le_right (min (c^2/4/8) (c*ξ/16)) (min (τ^2/(8*B)) (τ^2))).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith only [this]
  obtain ⟨m₀, hm₀⟩ := tile (c:=c^2/4) (c':=c/20*ξ) (r:=τ/(4*q^2)) (B:=B + 3/(c/20*ξ)) (g:=g)
    (by positivity) (by nlinarith only [hc0, hc1]) (by positivity) (by positivity) (by positivity)
    hg0 hg1
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (8*B/τ^2)
  refine ⟨max m₀ m₁, fun m hm J hJ pd hC G hG X hE => ?_⟩
  have hm0 := hC.mp
  have hmB : 8*B ≤ m*τ^2 := (div_le_iff₀ (by positivity)).1
    (hm₁.trans (by exact_mod_cast (le_max_right m₀ m₁).trans hm))
  have hCo := hG.compl hE (W:=∅) hc0 hC.Jm hC.m1 hρ1 hξ1 hJ (by
    rw [card_empty, Nat.cast_zero, mul_zero]; positivity)
  rw [del_empty, del_empty] at hCo
  have hle : c/20*ξ*m ≤ c/20*m :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hξ1) hm0.le
  refine hm₀ m ((le_max_left _ _).trans hm) X (ord m X) (hG.lists hE hc0 hc1 hC.Jm hC.m1 hρ1) ord_sub
    (fun i hi => ord_ne hi) (fun x hx => (hE.le 2 x hx).2) hE.size hE.even
    (fun i hi x hx => hle.trans (hCo.lab i hi x hx)) (fun d hd => ?_) fun W _ hWg => ?_
  · by_cases h1 : d ∈ ord m X 2
    · exact hle.trans (hCo.ord d h1)
    · obtain ⟨-, h2, h3⟩ := hCo.far d hd h1
      refine h2.trans (h3.trans (Nat.cast_le.2 (card_le_card fun a ha => ?_)))
      obtain ⟨h4, h5, -⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨h4, h5⟩
  · obtain ⟨w, hw⟩ := hG.near hE (W:=W) (g:=g) hC hc0 hρ0.le hρ1 hξ hξ1 hJ (by positivity) hg0.le
      hg2 hWg (by
        have h1 : (2 + 2*(W.card:ℝ))*(B/m) ≤ (2 + 2*(g*m))*(B/m) :=
          mul_le_mul_of_nonneg_right (by linarith only [hWg]) (by positivity)
        have h2 : (2 + 2*(g*m))*(B/m) = 2*B/m + 2*(g*B) := by field_simp; ring
        have h3 : 2*B/m ≤ τ^2/4 := quarter_small hm0 hmB
        have h4 : 4*ρ/q^2 + 8*ρ*(2/(q^2*τ^3)) = ρ*N := by rw [hN]; ring
        exact bad_sum h1 h2 h3 h4 hg3 hρ2)
    refine ⟨w, _, by positivity, ?_, hw⟩
    rw [← hL]
    have h1 : 6*(3*(g + (10*K+23)*τ^2 + τ^2))/(c/20) ≤ 360*(10*K+25)*τ^2/c := by
      rw [div_le_div_iff₀ (by positivity) hc0]
      nlinarith only [mul_le_mul_of_nonneg_right hg4 hc0.le]
    refine (mul_le_mul_of_nonneg_right h1 hL0.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hc0 (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hτ2 ht.le
    linarith only [h2]

/-- **Lemma `rows`** (`completion.tex`). -/
theorem rows (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J →
      ∀ (pd : ℕ → ℝ) (𝒜 : Type) [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop),
      Marks m J q τ K pd P sel →
      prob (product P) (fun y => ¬ ∀ X, Edits m J ρ X (drawn sel y) →
        (objs m X).val ∈ (num m).T) ≤ ε₀ := by
  obtain ⟨τ₀, h0, h⟩ := exact_of_good hq hq1 hK
  refine ⟨τ₀, h0, fun τ ht hτ => ?_⟩
  obtain ⟨hs, ρ, hρ, h1⟩ := h τ ht hτ
  refine ⟨ρ, hρ, fun ξ hξ hξ1 ε₀ hε => ?_⟩
  obtain ⟨m₁, h2⟩ := h1 ξ hξ hξ1
  obtain ⟨m₂, h3, h4⟩ := likely hq hq1 hK ht hs hξ hξ1 hε
  obtain ⟨m₃, h5⟩ := exists_nat_ge (2/(τ^3)^2/ξ)
  refine ⟨max m₁ (max m₂ m₃), fun m hm J hJ pd 𝒜 _ P sel hM => ?_⟩
  have hm2 : m₂ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hJ' : 2/(τ^3)^2 ≤ (J:ℝ) := by
    refine le_trans ?_ hJ
    rw [mul_comm]
    exact (div_le_iff₀ hξ).1 (h5.trans (by
      exact_mod_cast (le_max_right m₂ m₃).trans ((le_max_right _ _).trans hm)))
  have hC := hM.cfg hq hq1 hK ht hs (h3.trans hm2) hJ'
  exact (prob_sub (product P) fun y hy X hX =>
    h2 m ((le_max_left _ _).trans hm) J hJ pd hC _ hy X hX).trans
    (h4 m hm2 J hJ hJ' pd 𝒜 P sel hM)

end LargeTrees.Rows

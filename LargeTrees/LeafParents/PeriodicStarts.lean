import LargeTrees.LeafParents.PeriodicStart

/-!
# Periodic starts for all large trees

`provider_two`: when the small set `HD` has few contacts and there are linearly many leaf parents, copies of one unbalanced
tree and a bounded path with leaves give a `Provider`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct LargeTrees.Start Filter
open scoped Classical

theorem valid_shift {m : ℕ} {G : SimpleGraph (Fin (m+1))} {X : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} (h : Valid G X f) {s : ℕ}
    (hs : ∀ y ∈ X, (f y).val + s ≤ m) : ∃ f', Valid G X f' ∧ ∀ y ∈ X, (f' y).val = (f y).val + s := by
  let f' : Fin (m+1) → Fin (m+1) := fun y => if h : (f y).val + s < m+1 then ⟨_, h⟩ else f y
  have e {y} (hy : y ∈ X) : (f' y).val = (f y).val + s := by
    simp only [f']; rw [dif_pos (Nat.lt_succ_of_le (hs y hy))]
  have k {z} (hz : z ∈ internal G X) : partialLength f' z = partialLength f z := by
    induction z using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := Fam.mem_internal.1 hz
      show (((f' a).val : ℤ) - (f' b).val).natAbs = (((f a).val : ℤ) - (f b).val).natAbs
      rw [e ha, e hb]; push_cast; congr 1; ring
  refine ⟨f', ⟨fun y hy y' hy' h1 => h.inj hy hy' (Fin.ext ?_), fun z hz z' hz' h1 => h.diff hz hz' ?_⟩, fun y hy => e hy⟩
  · have := congrArg Fin.val h1
    rw [e (mem_coe.1 hy), e (mem_coe.1 hy')] at this; omega
  · rw [← k (mem_coe.1 hz), ← k (mem_coe.1 hz')]; exact h1

theorem exists_bound {V : Type} [Fintype V] (T : Finset (Shape.Tile V)) (W : ℕ) :
    ∃ Mb, (∀ τ ∈ T, ∀ v ∈ τ.2.1, τ.2.2 v ≤ Mb) ∧ 2*W ≤ Mb := by
  refine ⟨∑ τ ∈ T, ∑ v, τ.2.2 v + 2*W, fun τ hτ v _ => ?_, Nat.le_add_left _ _⟩
  exact (single_le_sum (f:=fun v => τ.2.2 v) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
    ((single_le_sum (f:=fun τ : Shape.Tile V => ∑ v, τ.2.2 v) (fun _ _ => Nat.zero_le _) hτ).trans (Nat.le_add_right _ _))

variable {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {HD : ∀ j, Finset (Fin (M j+1))}

set_option maxHeartbeats 3200000 in
theorem provider_two (h : Tame 𝒰 M G HD) (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((Kon (G j) (HD j)).card : ℝ) ≤ ε*M j)
    {ε₀ : ℝ} (h0 : 0 < ε₀) (hLP : ∀ᶠ j in 𝒰, ε₀*M j ≤ (LP (G j)).card) (zz : ∀ j, Fin (M j+1)) : Provider 𝒰 M G HD false zz := by
  obtain ⟨L₁, c, hOk, c₁, c0, hcop⟩ := h.copies hK h0 hLP
  obtain ⟨P, hP⟩ : ∃ P, P = shapeOf c hOk := ⟨_, rfl⟩
  have hPE : P.Ed = c.2.2 := by rw [hP]; rfl
  have htr : P.Ed.card + 1 = Fintype.card (Fin c.1) := by rw [hPE, Fintype.card_fin]; exact hOk.tree
  obtain ⟨tq, tq0, T, hT⟩ := P.exists_tiling
  obtain ⟨e₀, he₀⟩ := P.ne
  obtain ⟨Mb, hM, hMW⟩ := exists_bound T (P.W tq)
  have W0 := P.W0 tq0
  have K8 := K_ge P
  obtain ⟨R, hR⟩ : ∃ R, R = 2*(P.K*(P.K*(2*((2*Mb+1)*P.Ed.card) + 2*Mb + 4))) + 2*Mb + 2 := ⟨_, rfl⟩
  have Kp : 0 < P.K*P.K*(P.c true*P.c false*tq) := by have := P.cpos true; have := P.cpos false; have := P.K0; positivity
  obtain ⟨L₂, c₂, c20, hrail⟩ := h.rails hK h0 hLP (2*Mb+1) (N₀:=P.K*P.K*(P.c true*P.c false*tq)*R) (Nat.mul_pos Kp (by omega))
  -- abbreviations for constants
  obtain ⟨W, hW⟩ : ∃ W, W = P.W tq := ⟨_, rfl⟩
  obtain ⟨K, hKe⟩ : ∃ K, K = P.K := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = stZ P tq := ⟨_, rfl⟩
  have Ke : Even K := by rw [hKe]; exact ⟨4*P.Ed.card*(P.c true*P.c false), by unfold Shape.K; ring⟩
  rw [← hW] at W0 hMW
  rw [← hKe] at K8
  have W1 : (1:ℝ) ≤ W := by exact_mod_cast W0
  have K1 : (8:ℝ) ≤ K := by exact_mod_cast K8
  have L0 : (0:ℝ) ≤ L₁ := Nat.cast_nonneg _
  have T0 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ → ℕ, k₁ = fun I => L₂ + K*(K*(L₂ + 2*Mb + 2 + I)) := ⟨_, rfl⟩
  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ → ℕ, nb = fun I => T.card*k₁ I + (2*Mb+1)*P.Ed.card + I*K := ⟨_, rfl⟩
  obtain ⟨Λ, Λ0, hΛ⟩ : ∃ Λ : ℕ, 0 < Λ ∧ ∀ I, L₂ + 2*Mb + 2 + nb I*(c.1 + L₁ + 1) + k₁ I*W ≤ Λ*(1+I) := by
    obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = L₂ + K*(K*(L₂ + 2*Mb + 2)) := ⟨_, rfl⟩
    refine ⟨L₂ + 2*Mb + 2 + (T.card*(c₃+K*K) + (2*Mb+1)*P.Ed.card + K)*(c.1 + L₁ + 1) + (c₃ + K*K)*W, by omega, fun I => ?_⟩
    have h1 : k₁ I = c₃ + K*K*I := by rw [hk₁, hc₃]; ring
    have h2 : nb I = T.card*(c₃ + K*K*I) + (2*Mb+1)*P.Ed.card + I*K := by rw [hnb, ← h1]
    rw [h1, h2]
    refine le_of_le_of_eq (Nat.le_add_right _ ((L₂ + 2*Mb + 2)*I + (T.card*c₃*I + T.card*(K*K) + (2*Mb+1)*P.Ed.card*I + K)*(c.1 + L₁ + 1) +
      (c₃*I + K*K)*W)) ?_
    ring
  have Λ1 : (0:ℝ) < Λ := by exact_mod_cast Λ0
  refine ⟨min (1/10) (1/(12*P.W tq)), by rw [← hW]; positivity, {τ // τ ∈ T} ⊕ Fin (P.W tq), Fin c.1, inferInstance, Fintype.card (Fin c.1), stZ P tq,
    fun ρ ρ0 => ?_⟩
  obtain ⟨ρ', r0, r1, r2, r3⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ 1/8 ∧ ρ' ≤ c₁/4 ∧ ρ'*(4*(L₁+1)) ≤ ρ := by
    refine ⟨min (1/8) (min (c₁/4) (ρ/(4*(L₁+1)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨β, β0, β1, β2⟩ : ∃ β : ℝ, 0 < β ∧ (T.card + W)*β = ρ'/2 ∧ β ≤ ρ'/2 := by
    refine ⟨ρ'/2/(T.card + W), by positivity, mul_div_cancel₀ _ (by positivity), div_le_self (by positivity) (by linarith only [W1, T0])⟩
  refine ⟨β, 2/ρ', β0, by nlinarith only [r3, r0, β2, mul_nonneg r0.le L0], by positivity, fun ρS s0 => ?_⟩
  obtain ⟨σ, t0, t1, t2, t3, t4⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ ρ/8 ∧ σ ≤ ρS/8 ∧ σ ≤ c₁/16 ∧ σ ≤ 1/32 :=
    ⟨min (ρ/8) (min (ρS/8) (min (c₁/16) (1/32))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨γ, γ0, γ1, γ2⟩ : ∃ γ : ℝ, 0 < γ ∧ Λ*(3*γ) = σ ∧ γ ≤ σ := by
    refine ⟨σ/(3*Λ), by positivity, by field_simp; ring, div_le_self t0.le ?_⟩
    have : (1:ℝ) ≤ Λ := by exact_mod_cast Λ0
    linarith only [this]
  refine ⟨γ, γ0, fun η η0 => ?_⟩
  obtain ⟨η', y0, y1, y2, y3⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ γ ∧ η' ≤ c₂ :=
    ⟨min η (min γ c₂), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ζ, z0, z1⟩ : ∃ ζ : ℝ, 0 < ζ ∧ 1000*(K*W)*ζ = η' := ⟨η'/(1000*(K*W)), by positivity, by field_simp⟩
  refine ⟨ζ, z0, fun H₀ hH₀ => ⟨L₂ + K + 18*K*(H₀+1), fun L hL r hr hLr w hw => ?_⟩⟩
  obtain ⟨Bg, hBg⟩ : ∃ Bg : ℕ, Bg = 1000 + 3*(H₀+1) + 3*L₂ + K + (3*L₂ + 2*Mb + Z + 2)*W + (2*Mb + 2*(w*Z)) + 2*Mb + w := ⟨_, rfl⟩
  obtain ⟨δs, δs0, hsm⟩ := h.small (show 0 < c₁/16 by positivity)
  filter_upwards [hcop, hrail, hsm, h.big (Bg/ζ), h.big (L₂/δs), h.big (4/ρ')] with j ⟨X₁, rep₁, Ks, e, p1, p2, p3, p4, p5⟩ ⟨X₂, rep₂, Ks₂, u1, u2, u3, u4, u5⟩ p6 p7 p8 p9
    hub TT hTT hTc
  have ht := h.tree j
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = M j := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact h.mpos j
  rw [← hx] at p4 u4 p6 p7 p8 p9 hTc
  obtain ⟨t, htx⟩ : ∃ t, t = ζ*x := ⟨_, rfl⟩
  rw [div_le_iff₀ z0, mul_comm x, ← htx] at p7
  rw [div_le_iff₀ δs0, mul_comm x] at p8
  rw [← htx] at hTc
  have hBr : (Bg : ℝ) = 1000 + 3*(H₀+1) + 3*L₂ + K + (3*L₂ + 2*Mb + Z + 2)*W + (2*Mb + 2*(w*Z)) + 2*Mb + w := by rw [hBg]; push_cast; ring
  have H0' : (0:ℝ) ≤ H₀ := Nat.cast_nonneg _
  have L20 : (0:ℝ) ≤ L₂ := Nat.cast_nonneg _
  have b1 : (0:ℝ) ≤ (3*L₂ + 2*Mb + Z + 2)*W := by positivity
  have b2 : (0:ℝ) ≤ 2*Mb + 2*(w*Z) := by positivity
  have b3 : (0:ℝ) ≤ Mb := Nat.cast_nonneg _
  have b4 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  rw [hBr] at p7
  have t1000 : 1000 ≤ t := by linarith only [p7, H0', L20, K1, b1, b2, b3, b4]
  have tη : 1000*(K*W*t) = η'*x := by rw [htx, ← z1]; ring
  have KW : (8:ℝ) ≤ K*W := by nlinarith only [K1, W1]
  have tKW : 8*t ≤ K*W*t := mul_le_mul_of_nonneg_right KW (by linarith only [t1000])
  have q1 := mul_le_mul_of_nonneg_right y1 x0.le
  have q2 := mul_le_mul_of_nonneg_right y2 x0.le
  have q3 := mul_le_mul_of_nonneg_right y3 x0.le
  have q4 := mul_le_mul_of_nonneg_right γ2 x0.le
  have q5 := mul_le_mul_of_nonneg_right t1 x0.le
  have q6 := mul_le_mul_of_nonneg_right t2 x0.le
  have q7 := mul_le_mul_of_nonneg_right t3 x0.le
  have q8 := mul_le_mul_of_nonneg_right t4 x0.le
  have q9 := mul_le_mul_of_nonneg_right r1 x0.le
  have q10 := mul_le_mul_of_nonneg_right r2 x0.le
  have q11 := mul_le_mul_of_nonneg_right r3 x0.le
  -- the separator
  obtain ⟨X, x1, xs, x2⟩ := exists_closed ht (TT ∪ univ.image hub) (k:=TT.card + H₀ + 1) (by omega)
    ((card_union_le _ _).trans (by have := (card_image_le (s:=univ) (f:=hub)).trans (card_fin H₀).le; omega)) (by
      have : ((9*(2*(TT.card + H₀ + 1)+1) : ℕ) : ℝ) ≤ M j := by
        push_cast; rw [← hx]; linarith only [hTc, p7, H0', L20, K1, b1, b2, b3, b4, tη, tKW, q2, q4, q8, x0]
      exact_mod_cast this)
  have hTX := subset_union_left.trans x1
  have hhX (i) : hub i ∈ X := x1 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have Xc : (X.card : ℝ) ≤ 3*t := by
    have : (X.card : ℝ) ≤ 2*(TT.card + H₀ + 1) := by exact_mod_cast x2
    linarith only [this, hTc, p7, H0', L20, K1, b1, b2, b3, b4]
  -- two path rooms with the same `N`
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = Ks₂ \ X.image rep₂ := ⟨_, rfl⟩
  have S₂c : L₂ + 1 < S₂.card := by
    have h1 : Ks₂.card ≤ S₂.card + X.card := by
      have h1 := card_le_card_sdiff_add_card (s:=Ks₂) (t:=X.image rep₂)
      have h2 := card_image_le (s:=X) (f:=rep₂)
      rw [hS₂]; omega
    have h2 : (Ks₂.card : ℝ) ≤ S₂.card + X.card := by exact_mod_cast h1
    have : ((L₂ + 1 : ℕ) : ℝ) < S₂.card := by
      push_cast; linarith only [h2, Xc, u4, q3, tη, tKW, t1000, p7, H0', L20, K1, b1, b2, b3, b4]
    exact_mod_cast this
  have S₂s {k} (hk : k ∈ S₂) : k ∈ Ks₂ ∧ k ∉ X.image rep₂ := by rw [hS₂] at hk; exact mem_sdiff.1 hk
  have u6 (k) : ∃ (N : ℕ) (B : Finset ℕ) (y l : ℕ → Fin (M j+1)), k ∈ Ks₂ → P.K*P.K*(P.c true*P.c false*tq)*R ∣ N ∧ 0 < N ∧ 2*N ≤ L₂ ∧ 2*Mb+1 ≤ B.card ∧
      Rail (G j) ((Far (G j) X₂).filter fun v => rep₂ v = k) N B y l := by
    by_cases hk : k ∈ Ks₂
    · obtain ⟨N, B, y, l, h1⟩ := u5 k hk; exact ⟨N, B, y, l, fun _ => h1⟩
    · exact ⟨0, ∅, fun _ => k, fun _ => k, fun h => (hk h).elim⟩
  choose N' B y l u7 using u6
  obtain ⟨κ₁, v1, κ₂, v2, v3, v4⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s:=S₂) (t:=range (L₂+1)) (f:=N') (by rw [card_range]; exact S₂c)
    fun k hk => mem_coe.2 (mem_range.2 (by have := (u7 k (S₂s (mem_coe.1 hk)).1).2.2.1; omega))
  obtain ⟨N, hNe⟩ : ∃ N, N = N' κ₁ := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, _, _⟩ := u7 κ₁ (S₂s v1).1
  rw [← hNe] at w1 w2 w3 v4
  have NKK : P.K*P.K*(P.c true*P.c false*tq) ∣ N := (Dvd.intro _ rfl).trans w1
  have NR : R ≤ N := (Nat.le_mul_of_pos_left _ Kp).trans (Nat.le_of_dvd w2 w1)
  have NK : K ∣ N := by rw [hKe]; exact (Dvd.intro _ (by ring : P.K*(P.K*(P.c true*P.c false*tq)) = _)).trans NKK
  have N2 : 2*(N:ℝ) ≤ L₂ := by exact_mod_cast w3
  -- labels
  obtain ⟨k, hk⟩ : ∃ k, k = H₀ + 1 + X.card := ⟨_, rfl⟩
  have kc : (k : ℝ) ≤ 4*t := by rw [hk]; push_cast; linarith only [Xc, p7, H0', L20, K1, b1, b2, b3, b4]
  have Kk := mul_le_mul_of_nonneg_left kc (show (0:ℝ) ≤ K by linarith only [K1])
  have KWt : (K:ℝ)*t ≤ K*W*t := by
    have := mul_le_mul_of_nonneg_left W1 (show (0:ℝ) ≤ K*t by have := mul_nonneg (show (0:ℝ) ≤ K by linarith only [K1]) (show 0 ≤ t by linarith only [t1000]); exact this)
    linarith only [this]
  have K1t : 8*t ≤ K*t := mul_le_mul_of_nonneg_right K1 (by linarith only [t1000])
  obtain ⟨g, _, g1, _, g3, g4, _⟩ := exists_lab ht (a:=K) (by omega) (X:=X) (Sp:=∅) (s₀:=hub ⟨0, hH₀⟩) (hub:=hub) (k:=k) (by rw [card_empty]; omega) (by
    have : ((9*K*(2*k+1) : ℕ) : ℝ) ≤ M j := by
      push_cast; rw [← hx]; linarith only [Kk, KWt, K1t, t1000, tη, q2, q4, q8, x0, p7, H0', L20, b1, b2, b3, b4]
    exact_mod_cast this)
  obtain ⟨A, hA⟩ : ∃ A, A = N + K + 18*K*k := ⟨_, rfl⟩
  have Ac : (A : ℝ) ≤ 73*(K*t) := by
    rw [hA]; push_cast; linarith only [Kk, N2, L20, K1t, p7, H0', K1, b1, b2, b3, b4]
  have AM : A ≤ M j := by
    have : (A : ℝ) ≤ M j := by rw [← hx]; linarith only [Ac, KWt, tη, q2, q4, q8, x0]
    exact_mod_cast this
  obtain ⟨f, f1, f2⟩ := valid_shift g1 (s:=N + K - 4) fun y hy => by have := (g3 y hy).2; omega
  have fA {y} (hy : y ∈ X) : N ≤ (f y).val ∧ (f y).val ≤ A ∧ (f y).val % P.K = P.K - 4 := by
    obtain ⟨⟨a, ha⟩, h2⟩ := g3 y hy
    refine ⟨by rw [f2 y hy]; omega, by rw [f2 y hy]; omega, ?_⟩
    obtain ⟨b, hb⟩ := NK
    rw [f2 y hy, ha, hb, ← hKe, show K*a + (K*b + K - 4) = (K-4) + K*(a+b) by rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨X, f, A, Fin.cons (hub ⟨0, hH₀⟩) hub, hTX, xs, f1, ?_, fun y hy => ⟨(fA hy).2.1, ?_⟩, ?_, fun i => ⟨i.succ, by simp⟩, ?_, fun h => absurd h (by simp), ?_⟩
  · rw [← hx]; linarith only [Xc, tη, tKW, q1, t1000]
  · obtain ⟨⟨a, ha⟩, _⟩ := g3 y hy
    obtain ⟨b, hb⟩ := NK
    obtain ⟨d, hd⟩ := Ke
    rw [f2 y hy, ha, hb]
    refine ⟨d*a + d*b + d - 2, ?_⟩
    have e1 : K*a = d*a + d*a := by rw [hd]; ring
    have e2 : K*b = d*b + d*b := by rw [hd]; ring
    omega
  · rw [← hx]; linarith only [Ac, KWt, tη, q1, t1000, K1t]
  · have hl (i) : hub i ∈ X ∧ (f (hub i)).val ≤ L₂ + K + 18*K*(H₀+1) :=
      ⟨hhX i, by rw [f2 _ (hhX i)]; have := g4 i; omega⟩
    refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero]; exact hl _
    · rw [Fin.cons_succ]; exact hl i
  intro V₀ good c1 c2 _ _
  -- the path room off `V₀`
  obtain ⟨κ, d1, d2, d3⟩ : ∃ κ ∈ S₂, N' κ = N ∧ κ ∉ V₀.image rep₂ := by
    by_cases h1 : κ₁ ∈ V₀.image rep₂
    · refine ⟨κ₂, v2, v4.symm, fun h2 => v3 ?_⟩
      exact card_le_one.1 (card_image_le.trans c1) _ h1 _ h2
    · exact ⟨κ₁, v1, hNe.symm, h1⟩
  obtain ⟨_, _, _, w4, w5⟩ := u7 κ (S₂s d1).1
  rw [d2] at w5
  obtain ⟨Pz, hPz⟩ : ∃ Pz, Pz = univ.filter fun v => v ∉ X₂ ∧ rep₂ v = κ := ⟨_, rfl⟩
  have mP {v} : v ∈ Pz ↔ v ∉ X₂ ∧ rep₂ v = κ := by rw [hPz, mem_filter]; simp only [mem_univ, true_and]
  have Pc : Pz.card ≤ L₂ := by rw [hPz]; exact u3.size κ
  have Pc' : (Pz.card : ℝ) ≤ L₂ := by exact_mod_cast Pc
  have Pd := p6 Pz (disjoint_left.2 fun v hv hv' => (mP.1 hv).1 (u1 hv')) (Pc'.trans p8)
  -- cell rooms
  obtain ⟨Kr, hKr⟩ : ∃ Kr, Kr = Ks \ (X ∪ Pz ∪ (Pz.biUnion fun z => (G j).neighborFinset z) ∪ V₀).image rep₁ := ⟨_, rfl⟩
  have Krs {k} (hk : k ∈ Kr) : k ∈ Ks ∧ ∀ v ∈ X ∪ Pz ∪ (Pz.biUnion fun z => (G j).neighborFinset z) ∪ V₀, rep₁ v ≠ k := by
    rw [hKr] at hk
    exact ⟨(mem_sdiff.1 hk).1, fun v hv h1 => (mem_sdiff.1 hk).2 (h1 ▸ mem_image_of_mem _ hv)⟩
  have Krc : c₁*x - 3*t - L₂ - c₁/16*x - 1 ≤ Kr.card := by
    have h1 := card_le_card_sdiff_add_card (s:=Ks) (t:=(X ∪ Pz ∪ (Pz.biUnion fun z => (G j).neighborFinset z) ∪ V₀).image rep₁)
    rw [← hKr] at h1
    have h2 := card_image_le (s:=X ∪ Pz ∪ (Pz.biUnion fun z => (G j).neighborFinset z) ∪ V₀) (f:=rep₁)
    have h3 := card_union_le (X ∪ Pz ∪ (Pz.biUnion fun z => (G j).neighborFinset z)) V₀
    have h4 := card_union_le (X ∪ Pz) (Pz.biUnion fun z => (G j).neighborFinset z)
    have h5 := card_union_le X Pz
    have h6 : (Pz.biUnion fun z => (G j).neighborFinset z).card ≤ ∑ v ∈ Pz, (G j).degree v :=
      card_biUnion_le.trans (le_of_eq (sum_congr rfl fun y _ => card_neighborFinset_eq_degree _ _))
    have h7 : (Ks.card : ℝ) ≤ Kr.card + (X.card + Pz.card + (∑ v ∈ Pz, (G j).degree v : ℕ) + 1) := by
      have : Ks.card ≤ Kr.card + (X.card + Pz.card + (∑ v ∈ Pz, (G j).degree v) + 1) := by omega
      exact_mod_cast this
    linarith only [h7, p4, Xc, Pc', Pd]
  have rooms : TileRooms (G j) X X₁ X₂ rep₁ rep₂ L₁ L₂ κ Kr P e N (B κ) (y κ) (l κ) :=
  { x1 := p2
    cut1 := p3
    x2 := u2
    cut2 := u3
    inj := fun k hk => (p5 k (Krs hk).1).1
    eF := fun k hk => (p5 k (Krs hk).1).2.1
    adj := fun k hk => by rw [hPE]; exact (p5 k (Krs hk).1).2.2
    rail := w5
    off := fun k hk v _ h1 => by
      have h2 := (Krs hk).2 v
      refine ⟨fun h3 => h2 (mem_union_left _ (mem_union_left _ (mem_union_left _ h3))) h1,
        fun h3 h4 => h2 (mem_union_left _ (mem_union_left _ (mem_union_right _ (mP.2 ⟨h3, h4⟩)))) h1, fun z hz h3 h4 => ?_⟩
      exact h2 (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨z, mP.2 ⟨h3, h4⟩, (mem_neighborFinset _ _ _).2 hz.symm⟩))) h1
    offP := fun v _ h1 h2 => (S₂s d1).2 (h1 ▸ mem_image_of_mem _ h2) }
  -- numbers
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, I₀ = ⌈γ*x⌉₊ := ⟨_, rfl⟩
  have I1 : γ*x ≤ I₀ := by rw [hI₀]; exact Nat.le_ceil _
  have I2 : (I₀ : ℝ) < γ*x + 1 := by rw [hI₀]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨S, hS⟩ : ∃ S, S = L₂ + 2*Mb + 2 + nb I₀*(c.1 + L₁ + 1) + k₁ I₀*W := ⟨_, rfl⟩
  have Sc : (S : ℝ) ≤ σ*x := by
    have h1 : (S : ℝ) ≤ Λ*(1+I₀) := by rw [hS]; exact_mod_cast hΛ I₀
    have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ) + I₀ ≤ 3*(γ*x) by linarith only [I2, q2, tη, tKW, t1000]) Λ1.le
    have h3 : Λ*(3*(γ*x)) = σ*x := by rw [← γ1]; ring
    linarith only [h1, h2, h3]
  have S1 : nb I₀*(c.1 + L₁ + 1) = nb I₀*c.1 + nb I₀*L₁ + nb I₀ := by ring
  have S2 : ((L₂ + nb I₀*L₁ : ℕ) : ℝ) ≤ S := Nat.cast_le.2 (by omega)
  have S3 : ((2*N + (2*Mb+1) + nb I₀*c.1 : ℕ) : ℝ) ≤ S := Nat.cast_le.2 (by omega)
  have S4 : ((2*N + k₁ I₀*W : ℕ) : ℝ) ≤ S := Nat.cast_le.2 (by omega)
  have S5 : ((2*(3*N + 2*Mb + k₁ I₀*W + 1) : ℕ) : ℝ) ≤ (3*S : ℕ) := Nat.cast_le.2 (by omega)
  have S6 : ((nb I₀ : ℕ) : ℝ) ≤ S := Nat.cast_le.2 (by omega)
  rw [Nat.cast_mul 3 S, Nat.cast_ofNat] at S5
  obtain ⟨nc, hnc⟩ : ∃ nc, nc = ⌊ρ'*x⌋₊ := ⟨_, rfl⟩
  have N1 : (nc : ℝ) ≤ ρ'*x := by rw [hnc]; exact Nat.floor_le (by positivity)
  have N3 : ρ'*x < nc + 1 := by rw [hnc]; exact Nat.lt_floor_add_one _
  have ncL : (nc:ℝ)*L₁ ≤ ρ/4*x := by
    have h1 := mul_le_mul_of_nonneg_right N1 L0
    linarith only [h1, q11, mul_pos r0 x0]
  have big1 : 1000*(8*t) ≤ σ*x := by linarith only [tη, tKW, q2, q4]
  have ρb : 4 ≤ ρ'*x := by rwa [div_le_iff₀ r0, mul_comm] at p9
  obtain ⟨Kb, e1, e2⟩ := exists_subset_card_eq (s:=Kr) (n:=nb I₀) (by
    have : ((nb I₀ : ℕ) : ℝ) ≤ Kr.card := by
      linarith only [S6, Sc, Krc, q7, big1, t1000, p7, H0', L20, K1, b1, b2, b3, b4, mul_pos c0 x0]
    exact_mod_cast this)
  obtain ⟨Kc, e3, e4⟩ := exists_subset_card_eq (s:=Kr \ Kb) (n:=nc) (by
    have h1 := card_sdiff_add_card_eq_card e1
    have h2 : ((Kr \ Kb).card : ℝ) + nb I₀ = Kr.card := by rw [← e2]; exact_mod_cast h1
    have : (nc : ℝ) ≤ (Kr \ Kb).card := by
      linarith only [h2, N1, S6, Sc, Krc, q7, q10, big1, t1000, p7, H0', L20, K1, b1, b2, b3, b4, mul_pos c0 x0]
    exact_mod_cast this)
  have k1I : I₀ ≤ k₁ I₀ := by
    rw [hk₁]
    show I₀ ≤ L₂ + K*(K*(L₂ + 2*Mb + 2 + I₀))
    have h1 := Nat.le_mul_of_pos_left (L₂ + 2*Mb + 2 + I₀) (show 0 < K by omega)
    have h2 := Nat.le_mul_of_pos_left (K*(L₂ + 2*Mb + 2 + I₀)) (show 0 < K by omega)
    omega
  have k1W : k₁ I₀ ≤ k₁ I₀*W := Nat.le_mul_of_pos_right _ W0
  have βx : (T.card + W)*(β*x) = ρ'/2*x := by rw [← β1]; ring
  have βx2 := mul_le_mul_of_nonneg_right β2 x0.le
  refine start_two (N:=N) (M:=Mb) (k₁:=k₁ I₀) (I₀:=I₀) ht htr tq0 hT he₀ hM (by rw [← hW]; exact hMW) rooms f1 (fun y hy => fA hy) (Kb:=Kb) (Kc:=Kc) e1
    (e3.trans sdiff_subset) (disjoint_left.2 fun v hv hv' => (mem_sdiff.1 (e3 hv')).2 hv)
    (fun v hv => ⟨fun _ h1 => d3 (h1 ▸ mem_image_of_mem _ hv), fun h1 => (Krs (mem_rms.1 h1).2).2 v (mem_union_right _ hv) rfl⟩)
    w2 NKK (hR ▸ NR) w4 hL hLr hr (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- n1
    rw [← hKe, ← hW]
    refine le_trans ?_ k1W
    rw [hk₁]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  · rw [e2, hnb, ← hKe]
  · -- n2'
    rw [e2, hnb]
    have : 0 < I₀*K := Nat.mul_pos (by
      have : (0:ℝ) < I₀ := lt_of_lt_of_le (by positivity) I1
      exact_mod_cast this) (by omega)
    show 0 < _ + _ + I₀*K
    omega
  · -- n3
    have : ((A + 2*(3*N + 2*Mb + k₁ I₀*W + 1) : ℕ) : ℝ) ≤ M j := by
      rw [Nat.cast_add, ← hx]; linarith only [S5, Ac, KWt, tη, q2, q4, Sc, q8, x0]
    rw [← hW]; exact_mod_cast this
  · -- n3'
    have : (A : ℝ) ≤ I₀ := by linarith only [Ac, KWt, tη, q2, I1, tKW, t1000]
    have : A ≤ I₀ := by exact_mod_cast this
    rw [← hW]; omega
  · rw [e4, ← hx]; linarith only [βx2, N3, ρb]
  · rw [e4, ← hx, ← hW]; push_cast; rw [βx]; linarith only [N3, ρb]
  · rw [e4]
    have : (0:ℝ) < nc := by linarith only [N3, ρb]
    exact_mod_cast this
  · -- n5
    rw [e2, e4, ← hx, show L₂ + (nb I₀ + nc)*L₁ = L₂ + nb I₀*L₁ + nc*L₁ by ring, Nat.cast_add, Nat.cast_mul nc]
    linarith only [S2, Sc, q5, ncL, mul_pos ρ0 x0]
  · -- n6
    rw [e2, ← hx, Fintype.card_fin, show X.card + 2*N + (2*Mb+1) + nb I₀*c.1 = X.card + (2*N + (2*Mb+1) + nb I₀*c.1) by ring, Nat.cast_add]
    linarith only [S3, Sc, q6, Xc, big1, t1000, mul_pos s0 x0]
  · rw [← hx, ← hW]; linarith only [S4, Sc, q6, mul_pos s0 x0]
  · -- n8
    rw [← hx, ← hW, ← hZ]
    have h1 := mul_le_mul_of_nonneg_right Ac (show (0:ℝ) ≤ W by linarith only [W1])
    have h2 := mul_le_mul_of_nonneg_right N2 (show (0:ℝ) ≤ W by linarith only [W1])
    have h3 : (0:ℝ) ≤ L₂*W := by positivity
    push_cast
    linarith only [h1, h2, h3, p7, H0', L20, K1, N2, b3, b4, tη, tKW, q1, t1000]
  · rw [← hx]; exact I1
  · rw [e4, ← hx, div_mul_eq_mul_div, le_div_iff₀ r0]; linarith only [N3, ρb]
  · have : (nc : ℝ) ≤ M j := by rw [← hx]; linarith only [N1, q9, x0]
    rw [e4]; exact_mod_cast this
  · rw [← hx, Nat.cast_mul, Nat.cast_ofNat]; linarith only [βx2, q9, Ac, KWt, tη, q2, q4, q8, x0]
  · rw [← hx]; linarith only [βx2, q9, p7, H0', L20, K1, b1, b2, b3, b4, tη, tKW, q2, q4, q8, x0]

end LargeTrees.Place

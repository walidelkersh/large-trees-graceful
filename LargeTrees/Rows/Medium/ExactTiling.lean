import LargeTrees.Rows.Medium.Constants
import LargeTrees.Rows.Medium.RemoveSmallSet
import LargeTrees.Rows.Medium.Reserve

/-!
# A tiling of a medium pile

`med_exact`: a balanced set `E` with all copies, spread paths, long lists and loads close to one splits into rows.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

section
variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {l r : ℕ} {c' g₀ g₁ g₂ : ℝ} {lo hi Δ : ℤ}
  {E Z : Finset (Md C m)} {T : Fin 3 → Finset (Md C m)} {β : Fin 3 → ℝ}

omit [Fintype C] in
theorem sum_three (T : Fin 3 → Finset (Md C m)) (K : Finset C) {F : Md C m → ℝ} (hF : ∀ w, 0 ≤ F w) (hZ : Z ⊆ (T 0 ∪ (T 1 ∪ T 2)) ∪ K.image pc) :
    ∑ w ∈ Z, F w ≤ ∑ w ∈ T 0, F w + (∑ w ∈ T 1, F w + ∑ w ∈ T 2, F w) + ∑ c ∈ K, F (pc c) := by
  have hu (X Y : Finset (Md C m)) : ∑ w ∈ X ∪ Y, F w ≤ ∑ w ∈ X, F w + ∑ w ∈ Y, F w := by
    rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun w _ => hF w)
  have h1 := hu (T 0 ∪ (T 1 ∪ T 2)) (K.image pc)
  have h2 := hu (T 0) (T 1 ∪ T 2)
  have h3 := hu (T 1) (T 2)
  have h4 : ∑ w ∈ K.image pc, F w = ∑ c ∈ K, F (pc c) := sum_image fun c _ c' _ h => pc_inj h
  have h5 := sum_le_sum_of_subset_of_nonneg hZ fun w _ _ => hF w
  linarith only [h1, h2, h3, h4, h5]

/-- The removed set is small. -/
theorem Trio.small (hT : Trio u θ G l r lo hi Δ E T β c' g₀ g₁ g₂) (hθ0 : ∀ c, 0 ≤ θ c) {K : Finset C} {κ' t₀ σ : ℝ}
    (hZ : Z ⊆ (T 0 ∪ (T 1 ∪ T 2)) ∪ K.image pc) (hK : 2 * (K.card : ℝ) ≤ κ' * m) (hKt : K.card * t₀ ≤ κ') (hθ : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀)
    (hσ : β 0 + (β 1 + β 2) + κ' ≤ σ) : Small u θ G l Z σ := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hσm := mul_le_mul_of_nonneg_right hσ hm
  refine ⟨fun s => ?_, ?_, fun x j hj => ?_⟩
  · have h1 := cg_mono (u:=u) hZ s
    have h2 := cg_union (u:=u) (T 0 ∪ (T 1 ∪ T 2)) (K.image pc) s
    have h3 := cg_union (u:=u) (T 0) (T 1 ∪ T 2) s
    have h4 := cg_union (u:=u) (T 1) (T 2) s
    have h5 := cg_copies (u:=u) (K:=K) s
    linarith only [h1, h2, h3, h4, h5, hT.row s 0, hT.row s 1, hT.row s 2, hK, hσm]
  · have h1 : (Z.card : ℝ) ≤ (T 0).card + ((T 1).card + (T 2).card) + K.card := by
      have h2 := card_le_card hZ
      have h3 := card_union_le (T 0 ∪ (T 1 ∪ T 2)) (K.image pc)
      have h4 := card_union_le (T 0) (T 1 ∪ T 2)
      have h5 := card_union_le (T 1) (T 2)
      have h6 : (K.image pc : Finset (Md C m)).card ≤ K.card := card_image_le
      exact_mod_cast (show Z.card ≤ (T 0).card + ((T 1).card + (T 2).card) + K.card by omega)
    have h7 : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
    linarith only [h1, hT.cnt 0, hT.cnt 1, hT.cnt 2, hK, hσm, h7]
  · have h0 (c) : 0 ≤ ωs u θ G x j c := by unfold ωs; split; exact hθ0 c; exact le_rfl
    have h1 : ∑ c, (if c ∈ G j ∧ ok x (u c) ∧ Stop u (fun y => ((1 : Fin 3), y) ∉ nv Z) (fun d => ((2 : Fin 3), d) ∉ nv Z) (fun c => pc c ∈ Z) x c
        then θ c else 0) ≤ ∑ c, (if ∃ w ∈ Fst u x c, w ∈ Z then ωs u θ G x j c else 0) := sum_le_sum fun c _ => by
      split
      · next h =>
          obtain ⟨a1, a2, a3⟩ := h
          have h4 : ∃ w ∈ Fst u x c, w ∈ Z := by
            rcases a3 with h3 | h3 | h3
            · exact ⟨lb (nxt x (u c)), by simp [Fst], mem_nv1.1 (not_not.1 h3)⟩
            · exact ⟨ln (dst x (u c)), by simp [Fst], mem_nv2.1 (not_not.1 h3)⟩
            · exact ⟨pc c, by simp [Fst], h3⟩
          rw [if_pos h4, ωs, if_pos ⟨a1, a2⟩]
      · split; exact h0 c; exact le_rfl
    have h2 := (wc_hit (F:=Fst u x) h0 Z).trans (sum_three T K (fun w => wc_nonneg h0 w) hZ)
    have h3 : ∑ c ∈ K, wc (ωs u θ G x j) (Fst u x) (pc c) ≤ K.card * t₀ := by
      refine (sum_le_card_nsmul _ _ t₀ fun c _ => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
      unfold wc
      rw [sum_eq_single c (fun c' _ hc' => if_neg fun h => ?_) (fun h => absurd (mem_univ _) h)]
      · split
        · unfold ωs; split; exact hθ c; exact ht0
        · exact ht0
      · simp only [Fst, mem_insert, mem_singleton] at h
        rcases h with h | h | h
        · exact pc_ne_lb h
        · exact pc_ne_ln h
        · exact hc' (pc_inj h).symm
    linarith only [h1, h2, h3, hT.stp x j hj 0, hT.stp x j hj 1, hT.stp x j hj 2, hKt, hσ]

omit [Fintype C] in
/-- The reserve is balanced. -/
theorem bal_reserve {H R Q X : Finset (Md C m)} {h' : ℕ} (hRQ : Disjoint R Q) (hH : Disjoint H (R ∪ Q)) (hX : X ⊆ Q)
    (hT : H.val + (R.val + (Q \ X).val) ∈ (med u).T) (hc : ∀ j, (med u).cnt X.val j = 2*h') : Balanced ((med u).cnt (H ∪ (R ∪ Q)).val) := by
  have h1 : (H ∪ (R ∪ Q)).val = (H.val + (R.val + (Q \ X).val)) + X.val := by
    rw [val_union hH, val_union hRQ, ← union_sdiff_of_subset hX, val_union disjoint_sdiff, union_sdiff_of_subset hX]
    abel
  rw [h1]
  have h2 := T_balanced hT
  have h3 : Balanced ((med u).cnt X.val) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hc]
    omega
  simpa only [Balanced, cnt_add] using h2.add h3

end

set_option maxHeartbeats 2000000 in
/-- **A medium pile splits into rows.** -/
theorem med_exact {B γ B₁ Bw r₀ ξ ε₁ e₃ c₁ g κ D T₀ : ℝ} {l : ℕ} (hB : 1 ≤ B) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB₁ : 0 ≤ B₁) (hBw : 0 ≤ Bw) (hr : 0 ≤ r₀)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hε₁ : 0 < ε₁) (he₃ : 0 < e₃) (hc₁ : 0 < c₁) (hg : 0 < g) (hg1 : g ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hD : 0 < D)
    (hT₀ : 0 ≤ T₀) (hl : 3 ≤ l) (hW : 8 * l * T₀ / c₁ ≤ B) (hK : ((10 + B + B₁) * (2*ε₁) + 2*e₃) / γ * stab (γ^2) (solC γ B) ≤ r₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (C : Type) [Fintype C] (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (p r J : ℕ) (ε c₀ O : ℝ) (lo hi Δ : ℤ)
      (E : Finset (Md C m)) (w₀ : Nm m × Nm m × Nm m → ℝ), (Fintype.card C : ℝ) ≤ B * m → 1 ≤ O → O ≤ D * ((m+1 : ℕ) : ℝ) * ((m+1 : ℕ) : ℝ)^(-κ) →
      (∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) → Centres u θ G (2*l+1) p l r ε c₀ → Size m l r lo hi Δ → 2*p ≤ l →
      0 ≤ ε → ε ≤ D * ((m+1 : ℕ) : ℝ)^(-κ) → (∀ c, θ c ≤ T₀ / m) → (∀ c, pc c ∈ E) → ξ * m ≤ J →
      Keeps u θ (fun j => G (0+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E)) → Keeps u θ (fun j => G (l+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E)) → LongLists u θ G l E g →
      Fit u w₀ E J γ B₁ Bw r₀ ε₁ e₃ → E.val ∈ (med u).T := by
  have hB0 : 0 < B := by linarith only [hB]
  obtain ⟨σ, ca, c₂, ω, z, η, ν, ⟨hσ0, hca0, hc20, hω0, hz0, hη0, hν0, hν1⟩, ⟨s1, s2, s3, s4, s5⟩, ⟨n1, n2, n3, n4, n5, n6, n7⟩, k1, k2⟩ :=
    consts (B:=B) (g:=g) (c₁:=c₁) (γ:=γ) (ξ:=ξ) (ε₁:=ε₁) (e₃:=e₃) (Bw:=Bw) (T₀:=T₀) (l:=l) hB hg hg1 hc₁ hγ hξ hε₁ he₃ hBw hT₀ hl
  obtain ⟨m₁, h₁⟩ := trio (B:=B) (κ:=κ) (D:=D) (g:=g) (c₁:=c₁) (η:=η) (l:=l) (ν:=ν) hB hl hκ hκ1 hD hν0 hν1 hη0
  obtain ⟨q₀, γ₀, hq₀, hγ₀, fin⟩ := med_finish (z:=z) (B:=B) (c':=z/(240*B)) hz0 hB (by positivity)
  obtain ⟨m₂, h₂⟩ := small_pow (κ:=κ) (a:=ca/(4*D)) hκ (by positivity)
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℝ, Lk = 2 * Bw + 2 * r₀ + 6 / (γ * ξ) := ⟨_, rfl⟩
  have hLk0 : 0 < Lk := by rw [hLk]; positivity
  obtain ⟨m₃, h₃⟩ := small_pow (κ:=κ) (a:=q₀/(2*D*Lk)) hκ (by positivity)
  obtain ⟨m₄, h₄⟩ := small_log (κ:=κ) (a:=γ₀/(2*D)) (x:=2*B+7) hκ (by positivity) (by linarith only [hB])
  obtain ⟨m₅, h₅⟩ := exists_nat_ge (1/η + 240*B/z + 1)
  refine ⟨max m₁ (max m₂ (max m₃ (max m₄ m₅))), fun m hm C _ u θ G p r J ε c₀ O lo hi Δ E w₀ hC hO hOD hocc hc hS hp hε hεD hθ hEc hJ hk₀ hk₁ hL hF => ?_⟩
  have hm1' := (le_max_left _ _).trans hm
  have hm2' := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm3' := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm4' := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hm5' := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hmr : 1/η + 240*B/z + 1 ≤ (m:ℝ) := h₅.trans (Nat.cast_le.2 hm5')
  have e1 : 0 < 1/η := by positivity
  have e2 : 0 < 240*B/z := by positivity
  have hm1 : (1:ℝ) ≤ m := by linarith only [hmr, e1, e2]
  have hm0 : (0:ℝ) < m := by linarith only [hm1]
  have hmn : 1 ≤ m := by exact_mod_cast hm1
  have hηm : 1 ≤ η * m := by
    have : 1/η ≤ (m:ℝ) := by linarith only [hmr, e2]
    rwa [div_le_iff₀ hη0, mul_comm] at this
  have hzm : 240*B ≤ z * m := by
    have : 240*B/z ≤ (m:ℝ) := by linarith only [hmr, e1]
    rwa [div_le_iff₀ hz0, mul_comm (m:ℝ)] at this
  obtain ⟨T, hT⟩ := h₁ m hm1' C u θ G p r ε c₀ O lo hi Δ E hmn hC hO hOD hocc hc hp hε hεD hk₀ hk₁ hL
  obtain ⟨β, hβ⟩ : ∃ β : Fin 3 → ℝ, β = fun p => ν p * (6*B+4) + η := ⟨_, rfl⟩
  rw [← hβ] at hT
  have hβp (p) : β p = ν p * (6*B+4) + η := by rw [hβ]
  rw [← hβp 0] at k2
  rw [← hβp 1] at n1 n2 n7
  rw [← hβp 2] at n1
  have hβ0 (p) : 0 ≤ β p := by rw [hβp]; have := hν0 p; positivity
  have hβ1 : 1 ≤ β 1 * m := by
    have h1 : η ≤ β 1 := by rw [hβp]; exact le_add_of_nonneg_left (mul_nonneg (hν0 1) (by positivity))
    exact hηm.trans (mul_le_mul_of_nonneg_right h1 hm0.le)
  clear hβ hβp
  -- sizes of the reserve
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌈β 1 * m⌉₊ := ⟨_, rfl⟩
  have hb1 : β 1 * m ≤ b := by rw [hb]; exact Nat.le_ceil _
  have hb2 : (b:ℝ) ≤ 2 * (β 1 * m) := by
    have := (Nat.ceil_lt_add_one (by linarith only [hβ1] : 0 ≤ β 1 * m)).le
    rw [← hb] at this
    linarith only [this, hβ1]
  have hbn : 1 ≤ b := by exact_mod_cast hβ1.trans hb1
  obtain ⟨h', hh⟩ : ∃ h' : ℕ, h' = ⌊z * m / (120*B)⌋₊ := ⟨_, rfl⟩
  have hx0 : 2 ≤ z * m / (120*B) := by rw [le_div_iff₀ (by positivity)]; linarith only [hzm]
  have hh1 : (h':ℝ) ≤ z * m / (120*B) := by rw [hh]; exact Nat.floor_le (by linarith only [hx0])
  have hh2 : z/(240*B) * m ≤ h' := by
    have h3 := (Nat.lt_floor_add_one (z * m / (120*B))).le
    rw [← hh] at h3
    have h4 : z/(240*B) * m = z * m / (120*B) / 2 := by field_simp; ring
    rw [h4]; linarith only [h3, hx0]
  have hh3 : 60 * B * h' < z * m := by
    rw [le_div_iff₀ (by positivity)] at hh1
    have : 0 < z * m := by positivity
    linarith only [hh1, this]
  have hh4 : 2 * (2*h') ≤ b := by
    have h3 := mul_le_mul_of_nonneg_right n7 hm0.le
    have h4 : (h':ℝ) ≤ B * h' := le_mul_of_one_le_left (Nat.cast_nonneg _) hB
    have h5 : (0:ℝ) ≤ B * h' := by positivity
    have h6 : (2:ℝ) * (2*h') ≤ b := by linarith only [h3, h4, h5, hh3, hb1]
    exact_mod_cast h6
  have hω : β 1 + β 2 ≤ ω := n1
  have hβω : β 1 ≤ ω := by linarith only [n1, hβ0 2]
  have hN := h₂ m hm2'
  have hN3 := h₃ m hm3'
  have hN4 := h₄ m hm4'
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ((m+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hNm : N = m + 1 := by rw [hNd]; push_cast; rfl
  have hN2 : N ≤ 2 * m := by rw [hNm]; linarith only [hm1]
  have hN0 : 0 < N := by rw [hNm]; positivity
  rw [← hNd] at hN hN3 hN4 hOD hεD
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = N^(-κ) := ⟨_, rfl⟩
  rw [← hρ] at hN hN3 hN4 hOD hεD
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hε2 : 2 * ε ≤ ca/2 := by
    rw [le_div_iff₀ (by positivity)] at hN
    linarith only [hN, hεD]
  -- the reserve
  have hden : ca * ca * c₂^2 ≤ (ν 0 ^ 2 * g - η)/2 * ca * c₂^2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hca0.le) (by positivity)
    linarith only [n5]
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hωm : β 1 * m ≤ ω * m := mul_le_mul_of_nonneg_right hβω hm0.le
  obtain ⟨H, R, Q, b1, b2, b3, b4, ⟨K, b5, b6⟩, b7, ⟨X, b8, b9⟩⟩ := hT.reserve hc hS hp hmn hε hβ0 hEc hbn hh4 hb1
    (by have := mul_le_mul_of_nonneg_right n2 hm0.le; linarith only [this, hb2]) (c₂:=c₂) (ca:=ca) (t₀:=T₀/m) (J:=20844*ω*m) hc20
    (by have := mul_le_mul_of_nonneg_left hω hl0; linarith only [this, n3]) hca0 (by linarith only [n4, hω, hε2]) hθ (by positivity)
    (by linarith only [hb2, hωm]) (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) k1
      refine (div_le_div_of_nonneg_left ?_ (by positivity) hden).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      · have := hβ0 1; have := hβ0 2; positivity
      · have f1 : 20844*ω*m * (T₀/m) = 20844*ω*T₀ := by field_simp; ring
        have f2 : 20844*ω*m * (27 / ((m+1 : ℕ) : ℝ)) ≤ 20844*ω*27 := by
          rw [← hNd, mul_div_assoc', div_le_iff₀ hN0]
          have : ω * m ≤ ω * N := mul_le_mul_of_nonneg_left (by rw [hNm]; linarith only) hω0.le
          linarith only [this]
        have f3 := mul_le_mul_of_nonneg_left hω hl0
        have f4 : l * (3 * (6 * (β 1 + β 2)) + 20844*ω*m * (T₀/m)) = 18 * (l * (β 1 + β 2)) + l * (20844*ω*T₀) := by rw [f1]; ring
        have f5 : 20844*ω*m * (9 * (T₀/m) + 27 / ((m+1 : ℕ) : ℝ)) = 9 * (20844*ω*T₀) + 20844*ω*m * (27 / ((m+1 : ℕ) : ℝ)) := by rw [← f1]; ring
        rw [f4, f5]
        unfold kR
        linarith only [f2, f3, hω])
  -- the rest
  have hKc : 2 * (K.card : ℝ) ≤ (20844 * ω * (5 + 6*l) * (2 + T₀)) * m := by
    have : 0 ≤ 20844 * ω * m * (5 + 6*l) * T₀ := by positivity
    linarith only [b5, this]
  have hKt : (K.card : ℝ) * (T₀/m) ≤ 20844 * ω * (5 + 6*l) * (2 + T₀) := by
    refine (mul_le_mul_of_nonneg_right b5 (by positivity)).trans ?_
    have f1 : 20844*ω*m * (5 + 6*l) * (T₀/m) = 20844*ω*(5 + 6*l)*T₀ := by field_simp; ring
    have : 0 ≤ 20844 * ω * (5 + 6*l) := by positivity
    rw [f1]; linarith only [this]
  have hZ := hT.small (Z:=H ∪ (R ∪ Q)) hc.nn b6 hKc hKt hθ (by positivity) (σ:=σ) (by linarith only [k2, hω])
  have hJ1 : 1 ≤ J := by
    have : (0:ℝ) < J := (by positivity : 0 < ξ * m).trans_le hJ
    exact_mod_cast this
  obtain ⟨w', hw'⟩ := hF.frac hZ hc hS hp hmn hk₀ hEc hc₁ hσ0.le s1 s2 hT₀ hθ hC hγ hγ1 hB0.le hB₁ hBw hW hr hJ1 hξ hξ1 hJ s3 s4 s5 hε₁.le he₃.le b3
    (bal_reserve b1 b2 b8 (b7 X b8 b9) b9) hO hocc hK
  rw [← hLk] at hw'
  have hOm : O / m ≤ 2 * D * ρ := by
    rw [div_le_iff₀ hm0]
    have := mul_le_mul_of_nonneg_left hN2 (by positivity : 0 ≤ D * ρ)
    linarith only [this, hOD]
  refine fin C m u E H R Q w' h' O hmn hC hO hocc b1 b2 b3 b7 (fun θ' => ?_) hh2 hh3 hF.bal (fun s hs => ?_) ⟨hw'.nn, hw'.row, hw'.load, fun a a' hne => ?_⟩ ?_
  · refine (mul_le_mul_of_nonneg_right n6 (by positivity)).trans ((hT.typed θ').trans (Nat.cast_le.2 (card_le_card fun e he => ?_)))
    obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨a1, a2, a3.trans b4, a4⟩
  · refine (mul_le_mul_of_nonneg_right n6 hm0.le).trans ((hT.core s (mem_sdiff.1 hs).1).trans (Nat.cast_le.2 (card_le_card fun e he => ?_)))
    obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨a1, a2, a3, fun y hy hne => b4 (a4 y hy hne)⟩
  · refine (hw'.link a a' hne).trans ((mul_le_mul_of_nonneg_right hOm hLk0.le).trans ?_)
    rw [le_div_iff₀ (by positivity)] at hN3
    linarith only [hN3]
  · have hMd : (Fintype.card (Option (Md C m)) : ℝ) ≤ (B+3) * N := by
      have h3 : Fintype.card (Option (Md C m)) = Fintype.card C + ((m+1) + (m+1)) + 1 := by simp [Md]
      rw [h3]; push_cast
      have := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ N by rw [hNm]; linarith only) hB0.le
      linarith only [this, hC, hNm, hm0]
    have hlog : Real.log (2 * Fintype.card (Option (Md C m)) + 1) ≤ Real.log ((2*B+7) * N) := by
      refine Real.log_le_log (by positivity) ?_
      linarith only [hMd, hNm, hm0]
    have hlog0 : 0 ≤ Real.log (2 * Fintype.card (Option (Md C m)) + 1) := Real.log_nonneg (by
      have : (0:ℝ) ≤ Fintype.card (Option (Md C m)) := Nat.cast_nonneg _
      linarith only [this])
    rw [le_div_iff₀ (by positivity)] at hN4
    rw [div_le_iff₀ hm0] at hOm
    calc _ ≤ (2 * D * ρ * m) * (Real.log ((2*B+7) * N) + 1) := mul_le_mul hOm (by linarith only [hlog]) (by linarith only [hlog0]) (by positivity)
      _ = (ρ * (Real.log ((2*B+7) * N) + 1) * (2*D)) * m := by ring
      _ ≤ γ₀ * m := mul_le_mul_of_nonneg_right hN4 hm0.le

end LargeTrees.Rows

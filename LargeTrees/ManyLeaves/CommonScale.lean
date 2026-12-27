import LargeTrees.ManyLeaves.Assembly
import LargeTrees.ManyLeaves.SiteBatches

/-!
# Class 2, large sites: all digits are powers of one scale

**`graceful_of_scale`**: with `y ^ 60 ≤ n < (y + 1) ^ 60` and `y` beyond a constant, the digits, the site data and the sizes are chosen; what is
left are the sections (`w`, `M`, `r`), the length `P` and the widths `Wd`, `E`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

set_option maxHeartbeats 1000000 in
/-- The sizes of the digits. -/
theorem scale_sizes {q L₁ Q K y : ℕ} (hK : 1000000000 * ((q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2) ≤ K) (hy : K ≤ y) {Km nY Kx V S₀ g₀ Er dm : ℕ}
    (hKm : Km = 32 * (Q * y ^ 8) + 4) (hnY : nY = 4 * y ^ 2 + 1) (hKx : Kx = 2 * (nY * (Km + 2) + 2) ^ 2)
    (hV : V = 8 * L₁ * q * 32767 * (2 * Kx + 2)) (hS₀ : S₀ = 8 * L₁ * 32767 * (Q * y ^ 56 + 8) + (q + 2) * V) (hg₀ : g₀ = 4 * (q + 2) * V)
    (hEr : Er = (4 * g₀ + 1) * (nY + 11) + (2 * g₀ + 1) * (3 * (nY + nY * (Km + 1)))) (hdm : dm = 3 * (nY + nY * (Km + 1)) + Er) :
    nY * (Km + 1) ≤ y ^ 12 ∧ nY * (nY * (Km + 1)) ≤ y ^ 15 ∧ S₀ ≤ y ^ 57 ∧ Er ≤ y ^ 43 ∧ dm ≤ y ^ 44 := by
  have c1 : 1 ≤ (q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have y30 : 1000000000 ≤ y := by
    have := Nat.mul_le_mul_left (1000000000) c1; omega
  have pw : ∀ i, y ^ (i + 1) = y * y ^ i := fun i => pow_succ' _ _
  have p1 : ∀ i, 1 ≤ y ^ i := fun i => Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
  -- a constant is absorbed by one factor `y`
  have ab : ∀ c i, c ≤ y → c * y ^ i ≤ y ^ (i + 1) := fun c i h => by rw [pw]; exact Nat.mul_le_mul_right _ h
  have hQ : 1000000000 * (Q + 1) ≤ y := by
    refine le_trans ?_ (hK.trans hy)
    refine Nat.mul_le_mul_left _ ?_
    calc Q + 1 ≤ 1 * (Q + 1) ^ 2 := by rw [one_mul]; exact Nat.le_self_pow two_ne_zero _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hLq : 1000000000 * ((L₁ + 1) * (q + 1) ^ 2) ≤ y := by
    refine le_trans ?_ (hK.trans hy)
    refine Nat.mul_le_mul_left _ ?_
    calc (L₁ + 1) * (q + 1) ^ 2 ≤ (L₁ + 1) ^ 2 * (q + 1) ^ 3 := Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (q + 1) ^ 3 * (L₁ + 1) ^ 2 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hLQ : 1000000000 * ((L₁ + 1) * (Q + 1)) ≤ y := by
    refine le_trans ?_ (hK.trans hy)
    refine Nat.mul_le_mul_left _ ?_
    calc (L₁ + 1) * (Q + 1) ≤ (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.le_self_pow two_ne_zero _)
      _ = 1 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 (by positivity)))
  have k1 : Km + 2 ≤ y ^ 9 := by
    have h1 := ab (32 * Q + 6) 8 (by omega)
    have h2 := p1 8
    calc Km + 2 = 32 * Q * y ^ 8 + 6 * 1 := by rw [hKm]; ring
      _ ≤ 32 * Q * y ^ 8 + 6 * y ^ 8 := by omega
      _ = (32 * Q + 6) * y ^ 8 := by ring
      _ ≤ _ := h1
  have n1 : nY ≤ 5 * y ^ 2 := by have := p1 2; omega
  have n2 : nY ≤ y ^ 3 := n1.trans (ab 5 2 (by omega))
  have e1 : nY * (Km + 2) ≤ y ^ 12 := (Nat.mul_le_mul n2 k1).trans (by rw [← pow_add])
  have e0 : nY * (Km + 1) ≤ y ^ 12 := (Nat.mul_le_mul_left _ (by omega)).trans e1
  have e2 : nY * (nY * (Km + 1)) ≤ y ^ 15 := (Nat.mul_le_mul n2 e0).trans (by rw [← pow_add])
  have x1 : Kx ≤ 18 * y ^ 24 := by
    have h1 : nY * (Km + 2) + 2 ≤ 3 * y ^ 12 := by have := p1 12; omega
    calc Kx ≤ 2 * (3 * y ^ 12) ^ 2 := by rw [hKx]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = _ := by ring
  have v1 : V * (q + 2) ≤ y ^ 25 := by
    have h1 : 2 * Kx + 2 ≤ 38 * y ^ 24 := by have := p1 24; omega
    calc V * (q + 2) = 262136 * (L₁ * (q * (q + 2))) * (2 * Kx + 2) := by rw [hV]; ring
      _ ≤ 262136 * ((L₁ + 1) * (q + 1) ^ 2) * (38 * y ^ 24) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by ring_nf; omega))) h1
      _ = (9961168 * ((L₁ + 1) * (q + 1) ^ 2)) * y ^ 24 := by ring
      _ ≤ _ := ab _ 24 (by omega)
  have g1 : g₀ ≤ 4 * y ^ 25 := by rw [hg₀]; calc _ = 4 * (V * (q + 2)) := by ring
                                       _ ≤ _ := Nat.mul_le_mul_left _ v1
  have s1 : S₀ ≤ y ^ 57 := by
    have h1 := p1 56
    have h2 : y ^ 25 ≤ y ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    calc S₀ = 262136 * L₁ * (Q * y ^ 56 + 8 * 1) + V * (q + 2) := by rw [hS₀]; ring
      _ ≤ 262136 * L₁ * (Q * y ^ 56 + 8 * y ^ 56) + y ^ 56 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (v1.trans h2)
      _ = (262136 * (L₁ * (Q + 8)) + 1) * y ^ 56 := by ring
      _ ≤ _ := ab _ 56 (by
        have : L₁ * (Q + 8) ≤ 8 * ((L₁ + 1) * (Q + 1)) :=
          (Nat.mul_le_mul (Nat.le_add_right L₁ 1) (show Q + 8 ≤ 8 * (Q + 1) by omega)).trans (le_of_eq (by ring))
        have : 1 ≤ (L₁ + 1) * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega)
  have r1 : Er ≤ y ^ 38 := by
    have h1 := p1 25; have h3 := p1 3; have h12 : y ^ 3 ≤ y ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    calc Er ≤ (17 * y ^ 25) * (12 * y ^ 12) + (9 * y ^ 25) * (6 * y ^ 12) := by
          rw [hEr]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
      _ = 258 * y ^ 37 := by ring
      _ ≤ _ := ab _ 37 (by omega)
  have r2 : y ^ 38 ≤ y ^ 43 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨e0, e2, s1, r1.trans r2, ?_⟩
  have h3 : y ^ 3 ≤ y ^ 43 := Nat.pow_le_pow_right (by omega) (by omega)
  have h12 : y ^ 12 ≤ y ^ 43 := Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : 7 * y ^ 43 ≤ y ^ 44 := ab 7 43 (by omega)
  omega

/-- The digits. -/
def dig (Q A' i : ℕ) : ℕ := Q * (A' ^ i - 1) + (i + 1)

theorem dig_facts {Q A' : ℕ} (hQ : 2 ≤ Q) (hA : 1 ≤ A') : dig Q A' 0 = 1 ∧ (∀ i, 0 < dig Q A' i) ∧ (∀ i, dig Q A' (i + 1) ≤ 2 * Q * A' * dig Q A' i) ∧
    (∀ i, (Q : ℤ) ∣ (dig Q A' i : ℤ) - (i + 1)) ∧ (∀ i ≤ 7, dig Q A' i ≤ Q * A' ^ 7 + 8) ∧ A' ^ 7 ≤ dig Q A' 7 := by
  have p1 : ∀ i, 1 ≤ A' ^ i := fun i => Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
  refine ⟨by simp [dig], fun i => by unfold dig; omega, fun i => ?_, fun i => ⟨(A' ^ i - 1 : ℕ), by unfold dig; push_cast; ring⟩, fun i hi => ?_, ?_⟩
  · unfold dig
    obtain ⟨t, ht⟩ : ∃ t, A' ^ i = t + 1 := ⟨A' ^ i - 1, by have := p1 i; omega⟩
    have h1 : A' ^ (i + 1) - 1 ≤ A' * (t + 1) := by rw [pow_succ', ht]; exact Nat.sub_le _ _
    rw [ht, Nat.add_sub_cancel]
    have h2 : Q * (A' ^ (i + 1) - 1) ≤ Q * A' * (t + 1) := (Nat.mul_le_mul_left Q h1).trans (by rw [mul_assoc])
    have h3 : 2 ≤ Q * A' := le_trans hQ (Nat.le_mul_of_pos_right _ hA)
    have h4 : Q * A' * (t + 1) ≤ Q * A' * (Q * t + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _)
    have h5 : i + 2 ≤ Q * A' * (i + 1) := le_trans (by omega) (Nat.mul_le_mul_right (i + 1) h3)
    calc _ ≤ Q * A' * (Q * t + 1) + Q * A' * (i + 1) := Nat.add_le_add (h2.trans h4) h5
      _ ≤ Q * A' * (Q * t + (i + 1)) + Q * A' * (Q * t + (i + 1)) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  · unfold dig
    have h1 : A' ^ i ≤ A' ^ 7 := Nat.pow_le_pow_right (by omega) hi
    have h2 := Nat.mul_le_mul_left Q (show A' ^ i - 1 ≤ A' ^ 7 by omega)
    omega
  · unfold dig
    have h1 : 1 * (A' ^ 7 - 1) ≤ Q * (A' ^ 7 - 1) := Nat.mul_le_mul_right _ (by omega)
    have := p1 7
    omega

/-- The constant beyond which `y` and the width `Wd` have to lie. -/
def scaleC (q L₁ Q : ℕ) : ℕ := 2 ^ 100 * ((q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2)

set_option maxHeartbeats 2000000 in
/-- The inequalities between the widths. `F = 8 L₁ 32767 Q q`. -/
theorem scale_ineqs {q L₁ Q c Y n s₀ r S₀ e₂ x Tb Wd P F : ℕ} (hF : F = 262136 * (L₁ * Q * q)) (h0 : 1 ≤ L₁ * Q * q) (c1 : L₁ * Q * (q * q) ≤ c)
    (hy : 2 ^ 100 * c ≤ Y) (hn : n ≤ 2 ^ 60 * Y ^ 60) (hsn : s₀ ≤ n) (hS : S₀ ≤ Y ^ 57) (S1 : 1 ≤ S₀) (he : e₂ ≤ Y ^ 15) (hx : x ≤ 4 * Y ^ 2)
    (hTb : Tb = 4 * (s₀ + S₀ * (2 * x + 1)) + 8) (hWd : 2 ^ 100 * c * (s₀ + r + Y ^ 59) ≤ Wd) (hWP : 8 * Wd < P) :
    14000 * (q * (q * Tb)) ≤ Y ^ 64 ∧ 2 * S₀ + 4 * F ≤ F * Tb ∧ 2 * S₀ < 12 * F * S₀ ∧ 16 * F ≤ Wd ∧ 16 * F < P ∧
      4 * (262136 * (L₁ * Q) * (14000 * (q * (q * Tb)) + 4 * q) + 4 * S₀) ≤ Wd ∧ L₁ * q * (1000 * (2 * s₀ + e₂ + 6 * r + 1)) ≤ Wd ∧ 2 * S₀ < P ∧ 8 * F ≤ Y := by
  have q0 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at h0; simp at h0
  have LQ0 : 1 ≤ L₁ * Q := Nat.pos_of_ne_zero fun h => by rw [h] at h0; simp at h0
  have Q0 : 1 ≤ Q := Nat.pos_of_ne_zero fun h => by rw [h] at h0; simp at h0
  have c2 : L₁ * Q * q ≤ c := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q0)).trans c1
  have c3 : q * q ≤ c := (Nat.le_mul_of_pos_left _ LQ0).trans c1
  have c4 : L₁ * q ≤ c := (Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right L₁ Q0)).trans c2
  have c0 : 1 ≤ c := h0.trans c2
  have Y1 : 2 ^ 100 ≤ Y := (Nat.le_mul_of_pos_right _ c0).trans hy
  have Y0 : 0 < Y := lt_of_lt_of_le (by norm_num) Y1
  have mono : ∀ i j, i ≤ j → Y ^ i ≤ Y ^ j := fun i j h => Nat.pow_le_pow_right Y0 h
  have up : ∀ i, 2 ^ 100 * Y ^ i ≤ Y ^ (i + 1) := fun i => by rw [pow_succ' Y i]; exact Nat.mul_le_mul_right _ Y1
  have hW1 : 2 ^ 100 * (c * (s₀ + r + Y ^ 59)) ≤ Wd := by rw [← mul_assoc]; exact hWd
  have hW2 : s₀ + r + Y ^ 59 ≤ c * (s₀ + r + Y ^ 59) := Nat.le_mul_of_pos_left _ c0
  have hW3 : c ≤ c * (s₀ + r + Y ^ 59) := Nat.le_mul_of_pos_right _ (by have := mono 0 59 (by omega); rw [pow_zero] at this; omega)
  have x1 : S₀ * (2 * x + 1) ≤ 9 * Y ^ 59 := by
    have := mono 0 2 (by omega); rw [pow_zero] at this
    calc _ ≤ Y ^ 57 * (9 * Y ^ 2) := Nat.mul_le_mul hS (by omega)
      _ = _ := by ring
  have T1 : Tb ≤ 44 * (s₀ + r + Y ^ 59) := by
    have := mono 0 59 (by omega); rw [pow_zero] at this; omega
  have T2 : Tb ≤ 2 ^ 63 * Y ^ 60 := by
    have := up 59; have := mono 0 60 (by omega); rw [pow_zero] at this; norm_num at *; omega
  have T3 : 4 * S₀ + 8 ≤ Tb := by have := Nat.le_mul_of_pos_right S₀ (show 0 < 2 * x + 1 by omega); omega
  have F0 : 262136 ≤ F := by omega
  have F1 : F ≤ 262136 * c := by omega
  have p57 : 16 * Y ^ 57 ≤ Y ^ 59 := by have := up 57; have := mono 58 59 (by omega); norm_num at *; omega
  have p15 : Y ^ 15 ≤ Y ^ 59 := mono 15 59 (by omega)
  have p0 : 1 ≤ Y ^ 59 := by have := mono 0 59 (by omega); rwa [pow_zero] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 14000 * (q * (q * Tb)) = 14000 * (q * q) * Tb := by ring
      _ ≤ 14000 * c * (2 ^ 63 * Y ^ 60) := Nat.mul_le_mul (Nat.mul_le_mul_left _ c3) T2
      _ = (14000 * 2 ^ 63 * c) * Y ^ 60 := by ring
      _ ≤ Y * Y ^ 60 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right c (by norm_num)).trans hy)
      _ = Y ^ 61 := (pow_succ' _ _).symm
      _ ≤ _ := mono 61 64 (by omega)
  · have h1 := Nat.mul_le_mul_left F T3
    have h2 : 1 * S₀ ≤ F * S₀ := Nat.mul_le_mul_right _ (by omega)
    have h3 : F * (4 * S₀ + 8) = 4 * (F * S₀) + 8 * F := by ring
    omega
  · have h2 : 1 * S₀ ≤ F * S₀ := Nat.mul_le_mul_right _ (by omega)
    have h3 : 12 * F * S₀ = 12 * (F * S₀) := by ring
    omega
  · norm_num at *; omega
  · norm_num at *; omega
  · have h1 : 262136 * (L₁ * Q) * (14000 * (q * (q * Tb))) ≤ 3669904000 * 44 * (c * (s₀ + r + Y ^ 59)) := by
      calc _ = 3669904000 * (L₁ * Q * (q * q) * Tb) := by ring
        _ ≤ 3669904000 * (c * (44 * (s₀ + r + Y ^ 59))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul c1 T1)
        _ = _ := by ring
    have h2 : 262136 * (L₁ * Q) * (14000 * (q * (q * Tb)) + 4 * q) = 262136 * (L₁ * Q) * (14000 * (q * (q * Tb))) + 4 * F := by rw [hF]; ring
    rw [h2]; norm_num at *; omega
  · have h1 : L₁ * q * (1000 * (2 * s₀ + e₂ + 6 * r + 1)) ≤ c * (8000 * (s₀ + r + Y ^ 59)) := Nat.mul_le_mul c4 (by omega)
    have h2 : c * (8000 * (s₀ + r + Y ^ 59)) = 8000 * (c * (s₀ + r + Y ^ 59)) := by ring
    norm_num at *; omega
  · norm_num at *; omega
  · norm_num at *; omega

set_option maxHeartbeats 4000000 in
theorem graceful_of_scale {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v) {u : Fin n} (huv : u ≠ v)
    {C X₀ X : Finset (Fin n)} (hu : u ∈ C) (hv : v ∈ C) (hcl : ∀ x, T₀.p x ∈ C) (hwX : T₀.p u ∈ X₀) (hzX : T₀.p (T₀.p u) ∈ X₀)
    (hcase : T₀.p u = v ∨ T₀.p (T₀.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X₀ ∧ x ≠ u ∧ T₀.p x = T₀.p u) ∨
      ((∀ x ∈ C, T₀.p x = T₀.p u → x = u) ∧
        ∃ x y₀, y₀ ∈ C ∧ x ∈ X₀ ∧ y₀ ∈ X₀ ∧ x ≠ v ∧ y₀ ≠ v ∧ T₀.p x = u ∧ T₀.p y₀ = x))
    (hX : ∀ m ∈ X, m ∈ C ∧ m ∉ X₀ ∧ m ≠ v ∧ m ≠ u) (hd0 : ∀ x ∈ C, x ∉ X → x ≠ u → x ≠ v → demand T₀.p C x = 0)
    {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))} {A : ℤ}
    (Md : Mods q L₁ D2 τ R1 Z1 R Z A) {Q : ℕ} (hQ9 : 9 < Q) (hMQ : ((8 * L₁ * 32767 * Q : ℕ) : ZMod q) = 1)
    -- the scale
    {y₁ : ℕ} (hy₁ : scaleC q L₁ Q ≤ y₁) (hn : n ≤ 2 ^ 60 * y₁ ^ 60) {B d : ℕ} (hd : d = 7 * D2.card + 4) (hB : ∀ m ∈ X, demand T₀.p C m ≤ B)
    (hXc : X.card ≤ 4 * y₁ ^ 2) (hDX : ∀ m ∈ X, 8 * ((C.filter fun c => T₀.p c = m).card + y₁ ^ 12) ≤ demand T₀.p C m ∧ y₁ ^ 58 ≤ demand T₀.p C m)
    (hDu : y₁ ^ 58 ≤ demand T₀.p C u) (hDv : y₁ ^ 58 ≤ demand T₀.p C v)
    (hsum : 3 * ((18 + d) * B) + 90 * B + y₁ ^ 58 ≤ ∑ m ∈ X, demand T₀.p C m)
    -- the sections
    {M w r : ℕ} (hLM : L₁ * q ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    {a : ℕ → ℕ} (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod (L₁ * q)) ∈ Z) (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    {Zn : ℤ → Prop} (hOcc : ∀ i < r, ∀ y : ℤ, Occ w M (a i) y → Zn y)
    (y : ℕ → ℕ → Fin n) (hy : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ u ∧ y i k ∉ X₀ ∧ y i k ≠ v ∧ y i k ∉ X)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20, y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → T₀.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → T₀.p x = y i k → x = y i (k + 1))
    {P : ℕ} {E : ℤ} (hE : 0 ≤ E) {Ed : Finset ℤ} (hEd9 : Ed.card ≤ 9)
    (hEd : ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (Zn (P - x') ↔ Zn (P - x)))
    (hZl : ∀ y : ℤ, 0 < y → 2 * y < P → Zn y) (hZE : ∀ y : ℤ, y < P - E → Zn y)
    (hZc : ∀ Z' : Finset ℕ, (∀ y ∈ Z', 0 < y ∧ y < P ∧ (y : ZMod L₁) ∈ Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y) → Z'.card ≤ r * (2 * w + 2))
    -- the widths
    {s₀ Wd : ℕ} (hs₀ : C.card ≤ s₀ + r * (2 * w + 18)) (hsn : s₀ ≤ n) (hWd : scaleC q L₁ Q * (s₀ + r + y₁ ^ 59) ≤ Wd)
    (hPL : 4 * (L₁ * q) ∣ P) (hPn : P + 32 * L₁ * 32767 * Q * q < n) (hnP : n ≤ P + 2 * (32 * L₁ * 32767 * Q * q))
    (hWP : 8 * Wd < P) (hU : (w + 9) * M + L₁ * q * (400 * (r + 1)) + 2 * Wd ≤ P)
    (hc : 2 * Wd + L₁ * q * (400 * (r + 1)) ≤ (w + 1) * M)
    (hcost : 24 * d * (2 * A * E + P) + A * (3 * ((18 + d) * B)) < A * ∑ m ∈ X, demand T₀.p C m) : Graceful G := by
  classical
  have q16 := Md.q16
  have L0 := Md.L0
  obtain ⟨c, hcdef⟩ : ∃ c, c = (q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := ⟨_, rfl⟩
  have hK : scaleC q L₁ Q = 2 ^ 100 * c := by rw [hcdef]; rfl
  rw [hK] at hy₁ hWd
  have hy9 : 1000000000 * ((q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2) ≤ y₁ := by
    rw [← hcdef]; exact (Nat.mul_le_mul_right c (by norm_num)).trans hy₁
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = 32 * (Q * y₁ ^ 8) + 4 := ⟨_, rfl⟩
  obtain ⟨nY, hnY⟩ : ∃ nY, nY = 4 * y₁ ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨Kx, hKx⟩ : ∃ Kx, Kx = 2 * (nY * (Km + 2) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 8 * L₁ * q * 32767 * (2 * Kx + 2) := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = 8 * L₁ * 32767 * (Q * y₁ ^ 56 + 8) + (q + 2) * V := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 4 * (q + 2) * V := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er, Er = (4 * g₀ + 1) * (nY + 11) + (2 * g₀ + 1) * (3 * (nY + nY * (Km + 1))) := ⟨_, rfl⟩
  obtain ⟨dm, hdm⟩ : ∃ dm, dm = 3 * (nY + nY * (Km + 1)) + Er := ⟨_, rfl⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := scale_sizes (K := y₁) hy9 le_rfl hKm hnY hKx hV hS₀ hg₀ hEr hdm
  have Q1 : 1 ≤ Q := by omega
  have q1 : 1 ≤ q := by omega
  have LQq : 1 ≤ L₁ * Q * q := Nat.one_le_iff_ne_zero.2 (by positivity)
  have cc1 : L₁ * Q * (q * q) ≤ c := by
    calc L₁ * Q * (q * q) = q ^ 2 * L₁ * Q := by ring
      _ ≤ (q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.le_succ q) 2).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _))) ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _))
      _ = c := hcdef.symm
  have cc2 : (q + 1) * L₁ ≤ c := by
    calc (q + 1) * L₁ = (q + 1) * L₁ * 1 := by ring
      _ ≤ (q + 1) ^ 3 * (L₁ + 1) ^ 2 * (Q + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow three_ne_zero _)
          ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _))) (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = c := hcdef.symm
  have c0 : 1 ≤ c := LQq.trans ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q1)).trans cc1)
  have Y1 : 2 ^ 100 ≤ y₁ := (Nat.le_mul_of_pos_right _ c0).trans hy₁
  have Y0 : 0 < y₁ := lt_of_lt_of_le (by norm_num) Y1
  have mono : ∀ i j, i ≤ j → y₁ ^ i ≤ y₁ ^ j := fun i j h => Nat.pow_le_pow_right Y0 h
  have up : ∀ i, 2 ^ 100 * y₁ ^ i ≤ y₁ ^ (i + 1) := fun i => by rw [pow_succ' y₁ i]; exact Nat.mul_le_mul_right _ Y1
  have S1 : L₁ + 1 ≤ S₀ := by
    have h1 : 1 ≤ (q + 2) * V + 262128 * L₁ := by omega
    have h2 : 262136 * L₁ * 8 ≤ 8 * L₁ * 32767 * (Q * y₁ ^ 56 + 8) := (Nat.mul_le_mul_left _ (Nat.le_add_left 8 (Q * y₁ ^ 56))).trans (le_of_eq (by ring))
    omega
  obtain ⟨F, hF⟩ : ∃ F, F = 262136 * (L₁ * Q * q) := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb, Tb = 4 * (s₀ + S₀ * (2 * X.card + 1)) + 8 := ⟨_, rfl⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := scale_ineqs hF LQq cc1 hy₁ hn hsn z3 (by omega) z2 hXc hTb hWd hWP
  have ht : 32 * L₁ * 32767 * Q * q = 4 * F := by rw [hF]; ring
  rw [ht] at hPn hnP
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dig_facts (Q := Q) (A' := y₁ ^ 8) (by omega) (Nat.one_le_iff_ne_zero.2 (by positivity))
  rw [← pow_mul] at d5 d6
  have big : 14000 * (q * (q * Tb)) * Q < 2 * Q * y₁ ^ 8 * dig Q (y₁ ^ 8) 7 := by
    have h1 := mono 0 64 (by omega); rw [pow_zero] at h1
    have h2 : 1 * 1 ≤ Q * y₁ ^ 64 := Nat.mul_le_mul Q1 h1
    calc 14000 * (q * (q * Tb)) * Q ≤ y₁ ^ 64 * Q := Nat.mul_le_mul_right _ i1
      _ = Q * y₁ ^ 64 := mul_comm _ _
      _ < 2 * (Q * y₁ ^ 64) := by omega
      _ = 2 * Q * y₁ ^ 8 * y₁ ^ (8 * 7) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d6
  have tg : 4 * F ≤ g₀ := by
    have h1 : nY ≤ (nY * (Km + 2) + 2) ^ 2 := ((Nat.le_mul_of_pos_right nY (by omega)).trans (Nat.le_add_right _ 2)).trans (Nat.le_self_pow two_ne_zero _)
    have h2 : 2 * Kx + 2 ≤ V := by rw [hV]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h3 : V ≤ g₀ := by rw [hg₀]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h4 := Nat.le_self_pow two_ne_zero y₁
    omega
  have pz : ∀ m ∈ X, T₀.p m ≠ m := fun m hm h => by
    have := T₀.step m (hX m hm).2.2.1; rw [h] at this; exact G.loopless m this
  have p58 : 1 ≤ y₁ ^ 58 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have p1 : y₁ ≤ y₁ ^ 57 := Nat.le_self_pow (by omega) _
  have p43 := mono 43 57 (by omega)
  have p44 := mono 44 57 (by omega)
  have p5 := up 57
  subst hd
  have hbg : 3 * ((2 * (7 + 2) + (7 * D2.card + 4)) * B) < ∑ m ∈ X, demand T₀.p C m := by
    have h1 : (2 * (7 + 2) + (7 * D2.card + 4)) * B = (18 + (7 * D2.card + 4)) * B := by norm_num
    rw [h1]; omega
  obtain ⟨N, Sp, K, Lw, o₁, o₂, aT, K₀, ref, nor, sur, kd, conv, μ, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ :=
    exists_layout (p := T₀.p) pz (demand T₀.p C) hB D2 (a := 7 + 2) (by omega) hbg
  refine graceful_of_layout T₀ huv hu hv hcl hwX hzX hcase hX hd0 Md (rc := 7) l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hLM hM hw hw5 ha hainj hcls
    hOcc y hy hyinj hch hbare hE hEd9 hEd hZl hZE hZc (Q := (Q : ℤ)) (by omega) (by omega) (M₀ := 8 * L₁ * 32767) rfl (by exact_mod_cast hMQ)
    (h := dig Q (y₁ ^ 8)) (ch := 2 * Q * y₁ ^ 8) (Km := Km) (Hm := Q * y₁ ^ (8 * 7) + 8) (nY := nY) (Kx := Kx) d1 d2 d3 d4 d5
    (by rw [hKm]; exact le_of_eq (by ring)) (by omega) hKx.ge (s₀ := s₀) (Tb := Tb) (Wb := S₀) (S₀ := S₀) (s := 2 * s₀ + nY * (nY * (Km + 1))) (Wd := Wd)
    (t := 4 * F) (V := V) hs₀ (by omega) (by omega) (by exact_mod_cast big) (by rw [hV]; push_cast; ring) (by rw [hS₀]; push_cast; ring) ?_ ?_
    (by rw [hF]; push_cast; ring) (by omega) (by omega) le_rfl ?_ hPL ?_ hWP hU hc (Dmin := y₁ ^ 58) (fun m hm => ⟨?_, (hDX m hm).2⟩) ?_ ?_ hg₀ tg
    (by omega) i8 hPn hEr hdm ?_ ?_ ?_
  · have : (2 * S₀ + 4 * F : ℤ) ≤ F * Tb := by exact_mod_cast i2
    rw [hF] at this; push_cast at this; linarith
  · have : (2 * S₀ : ℤ) < 12 * F * S₀ := by exact_mod_cast i3
    rw [hF] at this; push_cast at this; linarith
  · have : (4 * (262136 * (L₁ * Q) * (14000 * (q * (q * Tb)) + 4 * q) + 4 * S₀) : ℤ) ≤ Wd := by exact_mod_cast i6
    linarith
  · exact i7
  · have := (hDX m hm).1; omega
  · have h1 : 4 * (28 * (q + 1) * L₁) = 112 * ((q + 1) * L₁) := by ring
    rw [h1]; norm_num at *; omega
  · push_cast at hcost ⊢; linarith
  · norm_num at *; omega
  · norm_num at *; omega
  · norm_num at *; omega

end LargeTrees.ManyLeaves

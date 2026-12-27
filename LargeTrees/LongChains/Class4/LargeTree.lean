import LargeTrees.LongChains.Class4.TreeFromRoles
import LargeTrees.LongChains.Class4.TreeIntoRows
import LargeTrees.LongChains.Hubs.Constants
import LargeTrees.LongChains.Start.EverySequence

/-!
# Class 4: constants, and one large tree

**`hubK_exists`**: constants for every number `k` of half sites.
**`grace4`**: a large tree with a start and a small set of vertices of large total degree is graceful.
Order of the constants: `U₁, T_u` → `C₀, W₀` → `ε` → `N₁` → `c₄, Δt, K₁` → `ε₃, s` → `u, ρ, β, ρ₂, X₀, X₁, η` → `c₁, βF` → `ω₂, M` → `ω, v₀, W_row, c, q` → (for each `k`) `zt, B` → `ε₁, B₀, H₁` → `δ, K` → `J` → `H₀`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset Filter SimpleGraph RandomTree
open scoped Classical Topology

/-- `H = 20 u b' + 2 T'` with `T'` near `2 b'`. -/
theorem even_split4 {u N₁ B H : ℕ} (hH : H % 2 = 0) (hbig : (20*u + 4)*(B + 10*u + 2 + N₁) ≤ H) : ∃ b' T' : ℕ, B ≤ b' ∧ 2*b' ≤ T' ∧ T' + N₁ ≤ 3*b' ∧ 20*u*b' + 2*T' = H := by
  obtain ⟨b', hb'⟩ : ∃ b', b' = H/(20*u + 4) := ⟨_, rfl⟩
  have h1 : B + 10*u + 2 + N₁ ≤ b' := hb' ▸ (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hbig)
  have h2 := Nat.div_add_mod H (20*u + 4)
  have h3 := Nat.mod_lt H (show 0 < 20*u + 4 by omega)
  rw [← hb'] at h2
  have h4 : (20*u + 4)*b' = 20*u*b' + 4*b' := by ring
  have h5 : 20*u*b' = 2*(10*u*b') := by ring
  rw [h4] at h2
  obtain ⟨r, hr⟩ : ∃ r, r = H % (20*u + 4) := ⟨_, rfl⟩
  rw [← hr] at h2 h3
  exact ⟨b', 2*b' + r/2, by omega, by omega, by omega, by omega⟩

/-- `m` against `H = Q - 2N`. -/
theorem Scaled.m_bd {n : ℕ} {G : SimpleGraph (Fin n)} {f : ℕ} {ε : ℝ} {W Q : ℕ} {E : ℤ} (hSc : Scaled G f ε W Q E) (hε0 : 0 < ε) {H : ℕ} (hQH : Q ≤ 2*H) (hHQ : H ≤ Q) (hQ4 : 4 ≤ Q) : ε/4*H ≤ m G ∧ (m G : ℝ) ≤ 4*ε*H := by
  have hord : (n : ℝ) = (2 * W + 1) * Q + E := by exact_mod_cast hSc.order
  have herr := abs_le.1 (by exact_mod_cast hSc.err : |(E : ℝ)| ≤ 2 * W + 1)
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hWpos : (0 : ℝ) < 2 * W + 1 := by linarith only [hW0]
  have hml : meanLength G * m G = (n : ℝ) - 1 := by
    unfold meanLength
    by_cases hm0 : m G = 0
    · exfalso
      have hup := hSc.up
      simp [meanLength, hm0] at hup
      linarith
    · have hmR : (m G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0
      field_simp
  have hQ4R : (4 : ℝ) ≤ Q := by exact_mod_cast hQ4
  have q1 : (Q : ℝ) ≤ 2*H := by exact_mod_cast hQH
  have q2 : (H : ℝ) ≤ Q := by exact_mod_cast hHQ
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hSc.lo (Nat.cast_nonneg (α := ℝ) (m G))
    rw [mul_assoc, hml] at h1
    have h2 : (2 * W + 1 : ℝ) * (Q / 2 : ℝ) ≤ (n : ℝ) - 1 := by
      linarith only [hord, herr.1, hQ4R, hW0, mul_nonneg hWpos.le (show (0 : ℝ) ≤ Q / 2 - 2 by linarith)]
    have hQ2 : ε * (Q / 2 : ℝ) ≤ 2 * m G := by
      have : (2 * W + 1 : ℝ) * (ε * (Q / 2 : ℝ)) ≤ (2 * W + 1 : ℝ) * (2 * m G) := by linarith only [h1, h2, mul_le_mul_of_nonneg_left h2 hε0.le]
      exact le_of_mul_le_mul_left this hWpos
    linarith only [hQ2, mul_le_mul_of_nonneg_left q2 hε0.le]
  · have h1 := mul_le_mul_of_nonneg_right hSc.up (Nat.cast_nonneg (α := ℝ) (m G))
    rw [mul_assoc, hml] at h1
    have h2 : (n : ℝ) - 1 ≤ (2 * W + 1 : ℝ) * (4*H) := by
      have h3 := mul_le_mul_of_nonneg_left (show (Q : ℝ) + 1 ≤ 4*H by linarith only [q1, hQ4R]) hWpos.le
      linarith only [hord, herr.2, h3]
    have h4 : (2 * W + 1 : ℝ) * m G ≤ (2 * W + 1 : ℝ) * (4 * ε * H) := by
      linarith only [h1, mul_le_mul_of_nonneg_left h2 hε0.le]
    exact le_of_mul_le_mul_left h4 hWpos

/-- **Constants for `k` half sites.** -/
theorem hubK_exists {U₁ Δt u N₁ W_row v₀ L c₁ : ℕ} {s ρ β ρ₂ X₀ X₁ η c βF : ℝ} (hW : 9 ≤ W_row) (hX₁ : 0 < X₁) (hc1 : 2*10^10 ≤ c) (hc2 : 2 ≤ c*(ρ₂/1000)) (hc3 : 13 + ((N₁+U₁+2 : ℕ):ℝ) ≤ c)
    (hlay : ∀ (r W yc Kh ℓ o₀ : ℕ) (c : ℝ), 9 ≤ W → 600 ≤ r → (160 + 20*Kh)*u ≤ r → 3 ≤ ℓ → 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r → 2*10^10 ≤ c → 2 ≤ c*(ρ₂/1000) → 13 + (o₀:ℝ) ≤ c →
      ∃ zt : ℝ, 0 < zt ∧ ∃ j₀ B Xm : ℕ, Lay4K U₁ 1 Δt u s ρ β ρ₂ X₀ X₁ η r W yc Kh ℓ o₀ c zt j₀ B Xm)
    (hhub : ∀ nH Kh : ℕ, 2*nH + 1 ≤ Kh → ∃ ℓ Bs r₀ : ℕ, 3 ≤ ℓ ∧
      (∀ r : ℕ, r₀ ≤ r → 600 ≤ r ∧ (160 + 20*Kh)*u ≤ r ∧ 24000*(Kh+1)^2 + 2*(2*ℓ) ≤ r ∧ 10000*((Kh+1)^4*(2*(2*ℓ)+7))*(Bs+1) ≤ r^2) ∧
      ∀ Xm : ℕ, ∃ X₂ q₂ Sc Bc : ℕ, Xm ≤ X₂ ∧ X₂ + (N₁+2*U₁+2) + 2 ≤ 8*c₁*q₂ ∧ 2*U₁ < X₂ ∧ 10 ≤ η*X₂ ∧ 20*((X₂:ℝ) + ((N₁+2*U₁+2 : ℕ):ℝ)) ≤ η/2*((8*c₁ : ℕ)*X₂) ∧
        4*(N₁+2*U₁+2+1) + 8*c₁*(q₂ + 2*3^(2*nH)) + (U₁ + (N₁+U₁+2)) ≤ Sc ∧ Sc + 1 ≤ Bc ∧
      ∃ B₀ : ℕ, ∀ b' T' H : ℕ, B₀ ≤ b' → 2*b' ≤ T' → T' + N₁ ≤ 3*b' → 20*u*b' + 2*T' = H →
      ∀ nF nP : ℕ, (nF : ℝ) ≤ βF*b' → nP*Bc ≤ 2*⌈6*(X₁*b')⌉₊ →
      ∃ Dm NB X₃ : ℕ, 2*Dm + (N₁+2*U₁+2) + 1 ≤ X₃ ∧ X₃ + 2 ≤ T' ∧ 8*Dm + 8*(N₁+2*U₁+2) + 8 ≤ H ∧ 4*U₁ + 8 ≤ H ∧
        8*c₁*(q₂ + 50*(nF + (2*nH+1)*((2*nP+2)*3^(2*nH)+1)) + 2) + 800*NB ≤ Dm ∧
        256*((Kh+1)^4*(2*(2*ℓ)+6+1))*Bs + 768*((Kh+1)^4*(2*(2*ℓ)+6+1))*⌈6*(X₁*b')⌉₊ < Bs*(NB+1) ∧
        T' ≤ 3*(u*b') ∧ 2*⌈6*(X₁*b')⌉₊ + (U₁ + (N₁+U₁+2)) + 4 ≤ u*b' ∧ ℓ ≤ b' ∧ b' + (U₁ + (N₁+U₁+2)) ≤ T' ∧ Dm < T' ∧ (N₁+2*U₁+2) + 2 < T' ∧ N₁ < T' ∧
        (Sc:ℝ)/Bc + 4/ℓ ≤ ρ₂) (k : ℕ) :
    ∃ zt : ℝ, 0 < zt ∧ ∃ B, 1 ≤ B ∧ ∃ ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc : ℕ, HubK U₁ Δt u N₁ W_row v₀ L c₁ s ρ β ρ₂ X₀ X₁ η c βF k zt B ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc := by
  obtain ⟨ℓ, Bs, r₀, hℓ, hr, hX⟩ := hhub k (2*k+1) le_rfl
  obtain ⟨w, hw⟩ : ∃ w, w = W_row + (9*W_row^2 + 4*v₀*(Fintype.card (SV 500 L) + (Fintype.card (SL 500 L) + 1))) + 3*W_row := ⟨_, rfl⟩
  obtain ⟨r, hr0⟩ : ∃ r, r = r₀ + u + w := ⟨_, rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := hr r (by omega)
  obtain ⟨zt, zt0, j₀, BL, Xm, hK4⟩ := hlay r W_row (3*U₁+3) (2*k+1) ℓ (N₁+U₁+2) c hW a1 a2 hℓ a3 hc1 hc2 hc3
  obtain ⟨X₂, q₂, Sc, Bc, b1, b2, b3, b4, b5, b6, b7, B₁, hB₁⟩ := hX Xm
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1000*(X₁+1) + 100*((k:ℝ)+1) + 24*c^2 := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℕ, g/zt ≤ B₂ := ⟨_, Nat.le_ceil _⟩
  obtain ⟨B, hB⟩ : ∃ B, B = BL + 2*Bc + B₁ + B₂ + 1 := ⟨_, rfl⟩
  have hg1 : g ≤ zt*B := by
    have h1 := (div_le_iff₀ zt0).1 hB₂
    have h2 : (B₂:ℝ) ≤ B := by exact_mod_cast (show B₂ ≤ B by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 zt0.le
    linarith only [h1, h3]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have c0 := sq_nonneg c
  exact ⟨zt, zt0, B, by omega, ℓ, Bs, r, j₀, BL, Xm, X₂, q₂, Sc, Bc, {
    K4 := hK4
    zt0 := zt0
    r1 := by omega
    r2 := by rw [← hw]; omega
    r3 := a4
    l3 := hℓ
    x1 := b1
    x2 := b2
    x3 := b3
    x4 := b4
    x5 := b5
    x6 := b6
    x7 := b7
    big := fun b' T' H h => hB₁ b' T' H (le_trans (by omega) h)
    b1 := by omega
    b2 := by omega
    b3 := by linarith only [hg, hg1, k0, c0]
    b4 := by linarith only [hg, hg1, hX₁, c0]
    b5 := by linarith only [hg, hg1, hX₁, k0] }⟩

set_option maxHeartbeats 6400000 in
/-- **One large tree of Class 4.** -/
theorem grace4 : ∃ U₁ T_u : ℕ, ∃ εb : ℝ, 0 < εb ∧ ∀ {cX ε : ℝ} {far : Bool} {d N₁ : ℕ}, 0 < cX → 0 < ε → ε ≤ εb → ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ {J : ℕ}, 2 ≤ J → ∃ H₀ : ℕ,
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, G.IsTree → ∀ {f W Q : ℕ} {E e b : ℤ}, Scaled G f ε W Q E → H₀ ≤ Q → H₀ ≤ W → Shifts W e b → e ≤ 18 + 16*(2*(20000+40000)+1) → (40000:ℤ)*b ≤ 2*W →
    ∀ {Xx : Finset (Fin n)} {x : Fin n}, cX*m G ≤ ((∑ v ∈ Xx, G.degree v : ℕ) : ℝ) → (Xx.card : ℝ) ≤ δ*m G → (tailMass G Xx J : ℝ) ≤ δ*m G → (far = true → K ≤ G.degree x) →
      Start4 G x far d U₁ (10^60*(3*U₁+1) + U₁ + 10) N₁ ((T_u+2)*(2*W+1)) Q ⌊δ*m G⌋₊ W e b → Graceful G := by
  have sm : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0:ℝ), x ≤ a := fun ha => (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
  have sm0 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := eventually_mem_nhdsWithin
  have bg : ∀ a : ℝ, ∀ᶠ k : ℕ in atTop, a ≤ k := fun a => tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  obtain ⟨U₁, hU₁, hlay⟩ := lay4k
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 108000*1022 := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = 500+14+14*L := ⟨_, rfl⟩
  obtain ⟨Zb, hZb⟩ : ∃ Zb : ℕ, Unit → Zb = ZbC U₁ := ⟨_, fun _ => rfl⟩ -- hidden from `positivity`, which would evaluate it
  obtain ⟨T_u, hTu⟩ : ∃ T_u : ℕ, T_u = 10^5*Zb + 2*n₁ + 10^12 + kP.n + 2*U₁ + 2000 := ⟨_, rfl⟩
  have hT12 : 10^12 ≤ T_u := by rw [hTu]; omega
  have T1 : (10:ℝ)^12 ≤ T_u := by exact_mod_cast hT12
  have T0 : (0:ℝ) < T_u := lt_of_lt_of_le (by norm_num) T1
  obtain ⟨C₀, W₀, hin⟩ := tree_in (T := T_u) (by omega)
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = C₀ + 1 := ⟨_, rfl⟩
  have CR1 : 1 ≤ CR := by rw [hCR]; linarith only [Nat.cast_nonneg (α := ℝ) C₀]
  have CR0 : 0 < CR := one_pos.trans_le CR1
  obtain ⟨εb, εb0, eb1, eb2⟩ : ∃ εb : ℝ, 0 < εb ∧ εb ≤ 1 ∧ εb ≤ 1/(10^7*CR*T_u) := (sm0.and ((sm one_pos).and (sm (by positivity)))).exists
  refine ⟨U₁, T_u, εb, εb0, fun {cX ε far d N₁} cX0 ε0 hε => ?_⟩
  have ε1 := hε.trans eb1
  have ε2 : 10^7*CR*T_u*ε ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hε.trans eb2); linarith only [this]
  -- roles
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ, c₄ = cX*ε/8 := ⟨_, rfl⟩
  have c40 : 0 < c₄ := by rw [hc₄]; positivity
  obtain ⟨Δt, Kr, hΔt, hro⟩ := roles4 (C := 1) one_pos c40
  have Kr0 : (0:ℝ) ≤ Kr := Nat.cast_nonneg _
  obtain ⟨ε₃, e30, e31, e32⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ 5/4*c₄ ∧ ε₃ ≤ 1/T_u := (sm0.and ((sm (by positivity)).and (sm (by positivity)))).exists
  have D0 : (0:ℝ) < ((Δt+7 : ℕ):ℝ) := by positivity
  obtain ⟨s, s0, s1, s2, s3, s4⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ ε₃/((Δt+7 : ℕ):ℝ) ∧ s ≤ 1/(10^6*T_u) ∧ s ≤ 1/((Kr:ℝ)+1) :=
    (sm0.and ((sm one_pos).and ((sm (by positivity)).and ((sm (by positivity)).and (sm (by positivity)))))).exists
  have s2' : ((Δt+7 : ℕ):ℝ)*s ≤ ε₃ := by have := (le_div_iff₀ D0).1 s2; linarith only [this]
  have e33 : ε₃ ≤ 1 := e32.trans ((div_le_one T0).2 (le_trans (by norm_num) T1))
  have s5 : s ≤ ε₃ := (le_mul_of_one_le_left s0.le (by exact_mod_cast (show 1 ≤ Δt+7 by omega))).trans s2'
  have s3' : s*(10^6*T_u) ≤ 1 := (le_div_iff₀ (by positivity)).1 s3
  have s4' : s*Kr ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 s4; linarith only [this, s0]
  obtain ⟨u, ρ, β, ρ₂, X₀, X₁, η, hu, ρ0, β0, r0, η0, sβ, r22, u2, sr, βρ, X00, x2, u1, hlay⟩ := hlay s0 s1 le_rfl (Δ := Δt) (s2'.trans e33)
  have uR : (0:ℝ) < u := by exact_mod_cast hu
  have uR1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have X10 := X00.trans x2
  have β1 : β ≤ 1 := by linarith only [sβ, s1]
  have βs0 : 0 < β*s := mul_pos β0 s0
  have βs1 : β*s ≤ 1 := mul_le_one₀ β1 s0.le s1
  have βs2 : β*s ≤ s := mul_le_of_le_one_left s0.le β1
  have r2s : ρ₂ ≤ β*s/10^66 := by linarith only [sr, mul_le_mul_of_nonneg_left βs1 βs0.le]
  have r21 : ρ₂ ≤ 1/10^66 := by linarith only [r2s, βs1]
  have r2K : ρ₂*Kr ≤ β*s/10^66 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_one₀ β1 (mul_nonneg s0.le Kr0) s4') βs0.le
    linarith only [mul_le_mul_of_nonneg_right sr Kr0, h1]
  have r2T : ρ₂ ≤ β/(800*T_u) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right r2s (show (0:ℝ) ≤ 800*T_u by positivity), mul_le_mul_of_nonneg_left s3' β0.le, β0]
  obtain ⟨c₁, βF, hc₁, βF0, hhub⟩ := hub_const (U₁ := U₁) (N := N₁+2*U₁+2) (oN := N₁) (o₀ := N₁+U₁+2) (u := u) (ρ₂ := ρ₂) (X₁ := X₁) (η := η) (by omega) (by omega) (by omega) hu r0
    (by linarith only [r21]) X10 u1 η0
  obtain ⟨ω₂, ω20, w1, w2, w3, w4, w5, w6⟩ : ∃ ω₂ : ℝ, 0 < ω₂ ∧ ω₂ ≤ 0.00001*β/T_u ∧ ω₂ ≤ 0.005*ε₃ ∧ ω₂ ≤ 0.001*β ∧ ω₂ ≤ η/40/(26*u) ∧ ω₂ ≤ ρ₂/10^10/(26*u) ∧ ω₂ ≤ βF/2/(26*u) :=
    (sm0.and ((sm (by positivity)).and ((sm (by positivity)).and ((sm (by positivity)).and ((sm (by positivity)).and ((sm (by positivity)).and (sm (by positivity)))))))).exists
  obtain ⟨M, hM1, hro⟩ := hro ω20
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = min (c₄/16) (min (0.00001*β/T_u) (0.005*ε₃)) := ⟨_, rfl⟩
  have ω0 : 0 < ω := by rw [hω]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ωa : ω ≤ c₄/16 := by rw [hω]; exact min_le_left _ _
  have ωb : ω ≤ 0.00001*β/T_u := by rw [hω]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ωc : ω ≤ 0.005*ε₃ := by rw [hω]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ωK : ρ₂*Kr ≤ ω := by
    rw [hω]; refine le_min ?_ (le_min ?_ ?_)
    · linarith only [r2K, βs2, s5, e31, c40]
    · rw [le_div_iff₀ T0]
      linarith only [mul_le_mul_of_nonneg_right r2K T0.le, mul_le_mul_of_nonneg_left s3' β0.le, β0]
    · linarith only [r2K, βs2, s5, e30]
  -- row constants
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨v₀, v1, v2, v3, v4, v5, v6⟩ : ∃ v₀ : ℕ, ((1000000 : ℕ):ℝ) ≤ v₀ ∧ 10^20/s ≤ (v₀:ℝ) ∧ (10:ℝ)^15/β ≤ v₀ ∧ 10*(M*(M+1)^4 : ℝ) ≤ v₀ ∧ (M*2*(M+1)^4 : ℝ)*(10^10*T_u)/β ≤ v₀ ∧ (M*(M+1)^4 : ℝ)*10^4/ε₃ ≤ v₀ :=
    ((bg _).and ((bg _).and ((bg _).and ((bg _).and ((bg _).and (bg _)))))).exists
  have v1 : 1000000 ≤ v₀ := by exact_mod_cast v1
  have v3 : (10:ℝ)^15 ≤ v₀*β := (div_le_iff₀ β0).1 v3
  have v5 := (div_le_iff₀ β0).1 v5
  have v6 := (div_le_iff₀ e30).1 v6
  obtain ⟨W_row, hWr⟩ : ∃ W_row : ℕ, Unit → W_row = max (3*Fintype.card kP.J) (2*v₀*(3*T_u+8)) := ⟨_, fun _ => rfl⟩
  have hW9 : 9 ≤ W_row := hWr () ▸ le_max_of_le_right (le_trans (by omega : 9 ≤ 2*v₀) (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨c, c1, c2, c3, c4⟩ : ∃ c : ℝ, 2*10^10 ≤ c ∧ 2000/ρ₂ ≤ c ∧ 13 + ((N₁+U₁+2 : ℕ):ℝ) ≤ c ∧ 10*(2*2^L)^(4*v₀) ≤ c :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  have c0 : 0 < c := lt_of_lt_of_le (by norm_num) c1
  have c2' : 2 ≤ c*(ρ₂/1000) := by have := (div_le_iff₀ r0).1 c2; linarith only [this]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1/(416*u*c^2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : 416*u*c^2*q ≤ 1 := by rw [hq, mul_one_div_cancel (by positivity)]
  obtain ⟨θ₁, hθ⟩ : ∃ θ₁ : ℝ, θ₁ = 6*X₁/(26*u) := ⟨_, rfl⟩
  have θ0 : 0 < θ₁ := by rw [hθ]; positivity
  obtain ⟨ε₁, ε10, B₀, H₁, hro⟩ := hro (θ₁ := θ₁) ω0 ωa θ0 q0
    (P := fun k zt B => ∃ ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc : ℕ, HubK U₁ Δt u N₁ W_row v₀ L c₁ s ρ β ρ₂ X₀ X₁ η c βF k zt B ℓ Bs r j₀ BL Xm X₂ q₂ Sc Bc)
    (hubK_exists hW9 X10 c1 c2' c3 hlay hhub)
  have B00 : (0:ℝ) ≤ B₀ := Nat.cast_nonneg _
  -- the small quantities
  obtain ⟨κ, κ0, κ1, κ2, κ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ε₁ ∧ κ ≤ c₄ ∧ κ ≤ 1/(u*((B₀:ℝ)+1)) := (sm0.and ((sm ε10).and ((sm c40).and (sm (by positivity))))).exists
  obtain ⟨D₀, hD3, hDd⟩ : ∃ D₀ : ℕ, 3 ≤ D₀ ∧ d < D₀ := ⟨d+3, by omega, by omega⟩
  have DR : (3:ℝ) ≤ D₀ := by exact_mod_cast hD3
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ κ/(64*((D₀:ℝ)+2)) ∧ δ ≤ 1/(60*10^6*CR*T_u) := (sm0.and ((sm (by positivity)).and (sm (by positivity)))).exists
  have δ1 := (le_div_iff₀ (by positivity)).1 δ1
  have δ2 := (le_div_iff₀ (by positivity)).1 δ2
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, 8*((B₀:ℝ)+1)/κ ≤ K₂ := (bg _).exists
  have hK₂ := (div_le_iff₀ κ0).1 hK₂
  refine ⟨δ, U₁+N₁+1+(B₀+1)+K₂, δ0, fun {J} hJ => ?_⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = B₀ + 1 + 10*(2*(N₁+2*U₁+2) + 36*U₁ + 100) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.1 ((bg H₁).and ((bg (8*((U₁:ℝ)+2*N₁+d+D₀+J+10)/κ)).and ((bg (CR*(2*N₁+3*U₁+6)*(10^6*T_u))).and ((bg (10^10*(T_u:ℝ)*v₀/(2*β))).and ((bg (10^9*(u:ℝ)*T_u*v₀/(β*ρ₂))).and
    ((bg ((4*(N₁+2*U₁+2) + 2*(10^60*(3*U₁+1)+U₁+10) + 101 : ℕ):ℝ)).and ((bg ((20*(N₁+2*U₁+2) : ℕ):ℝ)).and ((bg ((4*U₁+4 : ℝ)/(0.001*β))).and ((bg (2*Kr/ω)).and (bg (((20*u+4)*(Bb+10*u+2+N₁) : ℕ):ℝ)))))))))))
  refine ⟨H₂ + 4*N₁ + 100 + W₀ + 10^11 + 10^9*v₀*T_u, fun {n G} hG {f W Q E e b} hSc hQ hW hsh he hb {Xx x} hcX hXx htail hK hSt => ?_⟩
  obtain ⟨N, q_t, l, A, g, EA, a₀, S, h2N, hNN, hq1, hq2, ⟨z, hzA, R, hcl⟩, hKA, ⟨σ, y, sp, p, hinj, hmono, hsp, hΔ, hfar, hnear⟩, w, w0, winj, wpath⟩ := hSt
  obtain ⟨H, hHd⟩ : ∃ H, H = Q - 2*N := ⟨_, rfl⟩
  rw [← hHd] at S
  simp only [← hHd] at hsp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hH₂ H (by omega)
  have h1 : H₁ ≤ H := by exact_mod_cast h1
  have h2 := (div_le_iff₀ κ0).1 h2
  have h4 := (div_le_iff₀ (by positivity)).1 h4
  have h6 : 4*(N₁+2*U₁+2) + 2*(10^60*(3*U₁+1)+U₁+10) + 101 ≤ H := by exact_mod_cast h6
  have h7 : 20*(N₁+2*U₁+2) ≤ H := by exact_mod_cast h7
  have h8 := (div_le_iff₀ (by positivity)).1 h8
  have h9 := (div_le_iff₀ ω0).1 h9
  have h10 : (20*u+4)*(Bb+10*u+2+N₁) ≤ H := by exact_mod_cast h10
  have HR1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have HR : (0:ℝ) < H := one_pos.trans_le HR1
  have hHev : H % 2 = 0 := by have := hSc.par; omega
  obtain ⟨m1, m2⟩ := hSc.m_bd ε0 (H := H) (by omega) (by omega) (by omega)
  have mR : (0:ℝ) ≤ m G := Nat.cast_nonneg _
  have m3 : (m G : ℝ) ≤ 4*H := m2.trans (by linarith only [mul_le_mul_of_nonneg_right ε1 HR.le])
  obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = ⌊δ*m G⌋₊ := ⟨_, rfl⟩
  rw [← hΔd] at hΔ
  -- `t = δH` is small
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ*H := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tm : δ*m G ≤ 4*t := by rw [ht]; linarith only [mul_le_mul_of_nonneg_left m3 δ0.le]
  have dΔ : (Δ:ℝ) ≤ 4*t := by rw [hΔd]; exact (Nat.floor_le (by positivity)).trans tm
  have dX := hXx.trans tm
  have dT := htail.trans tm
  have tD : 64*(D₀*t) + 128*t ≤ κ*H := by rw [ht]; linarith only [mul_le_mul_of_nonneg_right δ1 HR.le]
  have tD3 : 3*t ≤ D₀*t := mul_le_mul_of_nonneg_right DR t0.le
  have tC : 60*10^6*CR*T_u*t ≤ H := by rw [ht]; linarith only [mul_le_mul_of_nonneg_right δ2 HR.le]
  -- units
  obtain ⟨ι, fι, U, x₀, x₁, y₁, su, Xs, seed, res, ti, cS, cB, cSd, cR, cR0, cKd, cDg⟩ := hin W (show W₀ ≤ W by omega) hG R (Xx := Xx) (x := x) (a₀ := a₀) (far := far) (U₁ := U₁) (N₁ := N₁) (Δ := Δ) (d := d) (D₀ := D₀) (J := J) (B := B₀+1)
    (L := (T_u+2)*(2*W+1)) (y := y) (sp := sp) (w := w) hzA hcl S.tipA (by omega) hinj (fun i => ⟨(hsp i).1, (hsp i).2.1, (hsp i).2.2.1, (hsp i).2.2.2.1⟩) hKA hΔ (fun h => (hfar h).2.1) hnear w0 winj wpath
    (by rw [Nat.add_mul]; omega) hD3 hDd hJ (fun h => by have := hK h; omega)
  have hr : ∀ i j, uPar U i = some j → U.rk j < U.rk i := fun i j h => U.dec i j (uPar_some.1 h)
  -- short units
  have rSh : ((univ.filter fun i => (U.C i).length < T_u*(2*W+1)).card : ℝ) ≤ 10/10^6*H/T_u := by
    rw [le_div_iff₀ T0]
    have a1 : ((univ.filter fun i => (U.C i).length < T_u*(2*W+1)).card : ℝ) ≤ C₀*(8*m G + 2*N₁ + 15*Xx.card + 3*U₁ + 6) := by exact_mod_cast cS
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = 8*m G + 2*N₁ + 15*Xx.card + 3*U₁ + 6 := ⟨_, rfl⟩
    have a2 : M₁ ≤ 32*(ε*H) + 60*t + (2*N₁ + 3*U₁ + 6) := by rw [hM₁]; linarith only [m2, dX]
    have a3 : 0 ≤ M₁ := by rw [hM₁]; positivity
    rw [← hM₁] at a1
    have a4 : (C₀:ℝ)*M₁ ≤ CR*(32*(ε*H) + 60*t + (2*N₁ + 3*U₁ + 6)) := mul_le_mul (by rw [hCR]; linarith) a2 a3 CR0.le
    have a5 := mul_le_mul_of_nonneg_right (a1.trans a4) T0.le
    have a6 := mul_le_mul_of_nonneg_right ε2 HR.le
    linarith only [a5, a6, tC, h3]
  -- number of units
  have rI : (Fintype.card ι : ℝ) ≤ 1*H := by
    have tot := U.total S
    have b1 : (univ.filter fun i => ¬ (U.C i).length < T_u*(2*W+1)).card*(T_u*(2*W+1)) ≤ ∑ i, (U.C i).length := by
      rw [← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ fun i hi => not_lt.1 (mem_filter.1 hi).2).trans (sum_le_sum_of_subset (filter_subset _ _))
    have b2 : (∑ i, (U.C i).length : ℕ) ≤ (H+1)*(2*W+1) := by
      have : ((∑ i, (U.C i).length : ℕ) : ℤ) ≤ ((H+1)*(2*W+1) : ℕ) := by
        push_cast; rw [tot]; linarith only [hsh.he', hsh.he]
      exact_mod_cast this
    have b3 : (univ.filter fun i => ¬ (U.C i).length < T_u*(2*W+1)).card*T_u ≤ H+1 :=
      Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact b1.trans b2) (show 0 < 2*W+1 by omega)
    have b4 : ((univ.filter fun i => ¬ (U.C i).length < T_u*(2*W+1)).card : ℝ)*T_u ≤ H+1 := by exact_mod_cast b3
    have b5 : ((univ.filter fun i => ¬ (U.C i).length < T_u*(2*W+1)).card : ℝ)*4 ≤ H+1 := (mul_le_mul_of_nonneg_left (le_trans (by norm_num) T1) (Nat.cast_nonneg _)).trans b4
    have b6 : ((univ.filter fun i => (U.C i).length < T_u*(2*W+1)).card : ℝ) + (univ.filter fun i => ¬ (U.C i).length < T_u*(2*W+1)).card = Fintype.card ι := by
      exact_mod_cast filter_card_add_filter_neg_card_eq_card (s := (univ : Finset ι)) fun i => (U.C i).length < T_u*(2*W+1)
    have b7 : 10/10^6*(H:ℝ)/T_u ≤ 1/4*H := by
      rw [div_le_iff₀ T0]
      linarith only [mul_le_mul_of_nonneg_left T1 HR.le, HR]
    linarith only [rSh, b5, b6, b7, HR1]
  -- branches kept for greedy use
  have rR : (res.card : ℝ) ≤ κ/8*H := by
    cases hf : far
    · rw [cR0 hf, card_empty]; push_cast; positivity
    · have a1 := (Nat.mul_le_mul_left res.card (show K₂ ≤ G.degree x - (U₁+N₁+1+(B₀+1)) by have := hK hf; omega)).trans (cR hf)
      have a2 : (res.card:ℝ)*K₂ ≤ ((B₀:ℝ)+1)*Fintype.card ι := by exact_mod_cast a1
      have a3 := a2.trans (mul_le_mul_of_nonneg_left rI (by positivity))
      have a4 := mul_le_mul_of_nonneg_left hK₂ (Nat.cast_nonneg (α := ℝ) res.card)
      refine le_of_mul_le_mul_right (a := 8*((B₀:ℝ)+1)) ?_ (by positivity)
      linarith only [a4, mul_le_mul_of_nonneg_left a3 κ0.le]
  have rS : (seed.card : ℝ) ≤ κ*H := by
    have a1 : (seed.card : ℝ) ≤ U₁ + Δ + 2*N₁ + d + Xx.card := by exact_mod_cast cSd
    linarith only [a1, dΔ, dX, tD, tD3, h2, t0, Nat.cast_nonneg (α := ℝ) D₀, Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) U₁, Nat.cast_nonneg (α := ℝ) N₁, Nat.cast_nonneg (α := ℝ) d]
  have rKd : ∀ i ∉ Xs, ((univ.filter fun j => uPar U j = some i).card : ℝ) ≤ κ*H := fun i hi => by
    have a1 : ((univ.filter fun j => uPar U j = some i).card : ℝ) ≤ res.card + D₀ + Δ + J + tailMass G Xx J := by exact_mod_cast cKd i hi
    linarith only [a1, rR, dΔ, dT, tD, tD3, h2, t0, Nat.cast_nonneg (α := ℝ) D₀, Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) U₁, Nat.cast_nonneg (α := ℝ) N₁, Nat.cast_nonneg (α := ℝ) d, mul_pos κ0 HR]
  have rD : c₄*H ≤ ((univ.filter fun i => Att4 U x far su i ∨ ∃ j ∈ Xs, uPar U i = some j).card : ℝ) := by
    have a1 : ((∑ v ∈ Xx, G.degree v : ℕ) : ℝ) ≤ (univ.filter fun i => Att4 U x far su i ∨ ∃ j ∈ Xs, uPar U i = some j).card + (res.card + (D₀+1)*Xx.card + Δ + N₁ + U₁ + 1 + d) := by exact_mod_cast cDg
    have a2 := mul_le_mul_of_nonneg_left m1 cX0.le
    have a3 := mul_le_mul_of_nonneg_left dX (show (0:ℝ) ≤ D₀+1 by positivity)
    have a4 := mul_le_mul_of_nonneg_right κ2 HR.le
    have a5 : 2*(c₄*H) = cX*(ε/4*H) := by rw [hc₄]; ring
    linarith only [a1, a2, a3, a4, a5, hcX, rR, dΔ, tD, tD3, h2, t0, Nat.cast_nonneg (α := ℝ) D₀, Nat.cast_nonneg (α := ℝ) J, Nat.cast_nonneg (α := ℝ) U₁, Nat.cast_nonneg (α := ℝ) N₁, Nat.cast_nonneg (α := ℝ) d]
  have κH : κ*H ≤ ε₁*H := mul_le_mul_of_nonneg_right κ1 HR.le
  -- parity and scales
  obtain ⟨π₀, hπ⟩ := forest_par hr fun i => (U.C i).length
  obtain ⟨b', T', k1, k2, k3, k4⟩ := even_split4 hHev h10
  have bR : (0:ℝ) < b' := by exact_mod_cast (show 0 < b' by omega)
  have hHu : (H:ℝ) ≤ 26*u*b' := by
    have a1 : (20:ℝ)*u*b' + 2*T' = H := by exact_mod_cast k4
    have a2 : (T':ℝ) ≤ 3*b' := by exact_mod_cast (show T' ≤ 3*b' by omega)
    linarith only [a1, a2, mul_le_mul_of_nonneg_right uR1 bR.le]
  have hHl : (20:ℝ)*u*b' ≤ H := by exact_mod_cast (show 20*u*b' ≤ H by omega)
  have Xb : 0 < X₁*b' := mul_pos X10 bR
  have tl : θ₁*H ≤ (⌈6*(X₁*b')⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hHu (show (0:ℝ) ≤ 6*X₁ by positivity)]
  have tk : (⌈6*(X₁*b')⌉₊ : ℝ)*Kr ≤ ω*H := by
    have a1 := (Nat.ceil_lt_add_one (show 0 ≤ 6*(X₁*b') by positivity)).le
    have a2 : 6*(X₁*b') ≤ ρ₂*H/16 := by linarith only [mul_le_mul_of_nonneg_right u1 bR.le, mul_le_mul_of_nonneg_left hHl r0.le, bR]
    have a3 := mul_le_mul_of_nonneg_right (a1.trans (add_le_add_right a2 1)) Kr0
    linarith only [a3, mul_le_mul_of_nonneg_right ωK HR.le, h9, mul_pos ω0 HR]
  -- roles
  obtain ⟨k, zt, B, zt0, hBB, ⟨ℓ, Bs, r, j₀, BL, Xm, X₂, q₂, Sc, Bc, HK⟩, cut, Na, Cs, Tl, tp, Ps, Hs, w₂, Kc, κ', ro⟩ := hro (par := uPar U) (rk := U.rk) hr (att := Att4 U x far su) (fun i h => uPar_none.2 ⟨_, h.2.1⟩)
    (Xs := Xs) (seed := seed) (res := res) (fun i => decide (π₀ i % 2 = 1)) (x₁ := x₁) (H := H) (T := ⌈6*(X₁*b')⌉₊) h1 ti.sd.2.2.2.2 ti.br.1 ti.br.2
    (by
      cases hf : far
      · exact .inr fun i h => by have := h.1; cases this
      · have := cB hf; rw [hf] at this; exact .inl (le_trans (by omega) this))
    ti.leaf.2.2.2.1 ti.leaf.2.2.2.2 (fun y h => ti.leaf.2.1 y (uPar_some.1 h)) (by rw [uPar_some.2 ti.leaf.2.2.1]; simp) rI (rS.trans κH) (rR.trans (by linarith only [κH, mul_pos κ0 HR])) (fun y hy => (rKd y hy).trans κH) rD tl tk
  have hne : far = true → ∃ i, Att4 U x far su i := fun hf => by
    obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) (cB hf))
    exact ⟨i, (mem_filter.1 hi).2⟩
  have hXs : (Xs.card : ℝ) ≤ zt*b'/2 := by
    have a1 : (Xs.card : ℝ) ≤ κ*H := le_trans (by exact_mod_cast card_le_card ti.sd.2.2.2.2) rS
    have a2 := (le_div_iff₀ (by positivity)).1 κ3
    have a3 : 1000 ≤ zt*((B₀:ℝ)+1) := by
      have a4 : (B:ℝ) ≤ (B₀:ℝ)+1 := by exact_mod_cast (show B ≤ B₀+1 by omega)
      linarith only [HK.b3, mul_le_mul_of_nonneg_left a4 zt0.le, X10]
    refine le_of_mul_le_mul_right (a := (B₀:ℝ)+1) ?_ (by positivity)
    have a5 := mul_le_mul_of_nonneg_right a2 (show (0:ℝ) ≤ 26*b' by positivity)
    have a6 := mul_le_mul_of_nonneg_left hHu (show (0:ℝ) ≤ κ*((B₀:ℝ)+1) by positivity)
    linarith only [mul_le_mul_of_nonneg_right a1 (show (0:ℝ) ≤ (B₀:ℝ)+1 by positivity), a5, a6, mul_le_mul_of_nonneg_right a3 bR.le, bR]
  have d26 : ∀ {a : ℝ}, ω₂ ≤ a/(26*u) → 26*u*ω₂ ≤ a := fun h => by have := (le_div_iff₀ (by positivity)).1 h; linarith only [this]
  obtain ⟨rp, Xs', seed', res', Cs', Tl', π', tp', Ps', Hs', w₀', Kc', rd⟩ := rows_tree (v₀ := v₀) (Δt := Δt) (M := M) (B := B) (k := k) (j₀ := j₀) (BL := BL) (η := η) (βF := βF) (q := q) (zt := zt) (by omega) (by omega) hu β0 β1 r0 r21 r2T X00 x2 u1 e30 e31 v1
    (by linarith only [v4]) (by rw [le_div_iff₀ (by positivity)]; linarith only [v5]) (by rw [le_div_iff₀ (by norm_num)]; linarith only [v6]) ω20.le
    ((add_le_add ωb w1).trans (le_of_eq (by ring))) (by linarith only [ωc, w2]) w3 (d26 w4) (d26 w5) (by linarith only [d26 w6])
    hsh S hNN hq1 hq2 hinj hmono hsp hfar k2 k3 k4 (by omega) (by have := HK.b1; omega) (by linarith only [h4]) h5 (by omega) h7
    (by have : ((10*(2*(N₁+2*U₁+2) + 36*U₁ + 100) : ℕ):ℝ) ≤ b' := by exact_mod_cast (show 10*(2*(N₁+2*U₁+2) + 36*U₁ + 100) ≤ b' by omega)
        push_cast at this; linarith only [this]) (by linarith only [h8]) ti hne rSh hπ ro hXs
  exact lay_tree hG hU₁ hL hn₁ (hZb ()) hTu e30 e32 s2' s0 s1 s3 hu ρ0 β0 r0 η0 sβ r22 u2 sr βρ X00 x2 u1 v1 v2 v3 (hWr ()) c4 hc₁ q0 q1 hsh he hb (by omega) (by omega) HK rd

end LargeTrees.LongChains

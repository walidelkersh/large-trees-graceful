import LargeTrees.LongChains.Contacts.PathLoads
import LargeTrees.LongChains.Hubs.MainRowFamily
import LargeTrees.LongChains.Stage.WithHubs

/-!
# Class 4: the coin of a block of labels

Between the depths `T` and `2T` the labels next to contacts are also used by main rows. `coin`: every label belongs to a block of at most `ℓ` neighbouring depths; the reserve trial of its first label decides whether contacts or main rows use the block.
`coin_near`, `coin_card`, `coin_ul`: depth, size, load of a block; `ulE_hi`: high labels; `coin_tie`: the labels next to a tied label are in its block, or in none. **`HTie.geo`**: geometry of the hubs with this coin. **`con_share`**, **`con_coin`**: the contacts carry `4/5` of the boundary load of a label, so they fit into nine tenths of the probability of their block.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {H u b T ℓ : ℕ}

/-- Depth of a label from its end. -/
def x₀F (H x : ℕ) : ℕ := if 2*x < H then x else H-1-x

/-- First label of the block of `w`; `none` below the depth `T`. -/
def coin (T b ℓ : ℕ) (w : Fin H) : Option (Fin H) :=
  if h : T ≤ x₀F H w then some ⟨T + ((x₀F H w - T)/b*b + (x₀F H w - T)%b/ℓ*ℓ), by
    have h1 := Nat.div_add_mod' (x₀F H w - T) b; have h2 := Nat.div_mul_le_self ((x₀F H w - T)%b) ℓ
    have h3 : x₀F H w < H := by unfold x₀F; split_ifs <;> omega
    omega⟩ else none

theorem coin_some {w c : Fin H} (h : coin T b ℓ w = some c) : T ≤ x₀F H w ∧ c.1 = T + ((x₀F H w - T)/b*b + (x₀F H w - T)%b/ℓ*ℓ) := by
  unfold coin at h; split_ifs at h with h1
  exact ⟨h1, congrArg Fin.val (Option.some.inj h).symm⟩

theorem coin_ex {w : Fin H} (h : T ≤ x₀F H w) : ∃ c, coin T b ℓ w = some c := by unfold coin; rw [dif_pos h]; exact ⟨_, rfl⟩

theorem x₀F_lt (w : Fin H) : 2*x₀F H w < H := by unfold x₀F; have := w.2; split_ifs <;> omega

theorem coin_near (hℓ : 0 < ℓ) {w c : Fin H} (h : coin T b ℓ w = some c) : T ≤ c.1 ∧ c.1 ≤ x₀F H w ∧ x₀F H w < c.1 + ℓ := by
  obtain ⟨h1, h2⟩ := coin_some h
  have h3 := Nat.div_add_mod' (x₀F H w - T) b
  have h4 := Nat.div_add_mod' ((x₀F H w - T)%b) ℓ; have h5 := Nat.mod_lt ((x₀F H w - T)%b) hℓ
  omega

theorem coin_dep (hℓ : 0 < ℓ) {w c : Fin H} (h : coin T b ℓ w = some c) : ldep H c ≤ ldep H w + 2*ℓ ∧ ldep H w ≤ ldep H c + 2*ℓ := by
  obtain ⟨-, h2, h3⟩ := coin_near hℓ h
  have h4 := w.2
  unfold x₀F at h2 h3; unfold ldep; split_ifs at h2 h3 ⊢ <;> omega

theorem coin_card (hℓ : 0 < ℓ) (c : Fin H) : (univ.filter fun w : Fin H => coin T b ℓ w = some c).card ≤ 2*ℓ := by
  have h1 : ((univ.filter fun w : Fin H => coin T b ℓ w = some c).image Fin.val) ⊆ Ico c.1 (c.1+ℓ) ∪ (Ico c.1 (c.1+ℓ)).image fun x => H-1-x := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
    obtain ⟨-, h2, h3⟩ := coin_near hℓ (mem_filter.1 hw).2
    have h4 := w.2
    unfold x₀F at h2 h3
    split_ifs at h2 h3 with h5
    · exact mem_union_left _ (mem_Ico.2 ⟨h2, h3⟩)
    · exact mem_union_right _ (mem_image.2 ⟨H-1-w.1, mem_Ico.2 ⟨h2, h3⟩, by omega⟩)
  rw [← card_image_of_injective _ Fin.val_injective]
  refine (card_le_card h1).trans ((card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_))
  rw [Nat.card_Ico]; omega

/-- The load of a high label is at most `log 12 / log (X₁/X₀)` above the one of its mirror image. -/
theorem ul_hi {N j : ℕ} {X₀ X₁ : ℝ} (hj : 2*j < N) (hN : 2 ≤ N) (h0 : 2 ≤ X₀) (h1 : X₀ < X₁) : ul N X₀ X₁ (N-1-j) ≤ ul N X₀ X₁ j + Real.log 12 / Real.log (X₁/X₀) := by
  have X0 : 0 < X₀ := by linarith
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X0).2 h1)).le
  have e1 : uw N X₀ X₁ (2*(N-1-j)) = uw N X₀ X₁ (2*j) := by rw [uw_eq (by omega), uw_eq (by omega), show dep N (2*(N-1-j)) = dep N (2*j) by unfold dep; omega]
  have e2 : uw N X₀ X₁ (2*(N-1-j)+1) ≤ uw N X₀ X₁ (2*j+1) + Real.log 12 / Real.log (X₁/X₀) := by
    rw [uw_eq (k := 2*j+1) (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · have h3 : dep N (2*0+1) ≤ 1 := by unfold dep; omega
      have h4 : ((dep N (2*0+1) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h3
      rw [prof_one X0 h1 (by positivity) (by linarith)]; linarith [uw_le (N := N) (X₀ := X₀) (X₁ := X₁) (2*(N-1-0)+1)]
    · rw [uw_eq (by omega)]
      refine prof_cmp X0 h1 (by norm_num) (by positivity) (by positivity) ?_
      have h3 : dep N (2*j+1) + 1 ≤ 12*(dep N (2*(N-1-j)+1) + 1) := by unfold dep; omega
      exact_mod_cast h3
  unfold ul; rw [e1]; linarith

/-- The load is the same on the whole block, on the low side. -/
theorem coin_ul (hb : 0 < b) (hℓ : 0 < ℓ) (hH : 20*(u*b) + 2*T = H) (X₀ X₁ : ℝ) {w c : Fin H} (h : coin T b ℓ w = some c) : ulE (20*u) X₀ X₁ b T c = ulE (20*u) X₀ X₁ b T (x₀F H w) := by
  obtain ⟨h1, h2⟩ := coin_some h
  obtain ⟨-, n2, -⟩ := coin_near hℓ h
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have lt := x₀F_lt w
  have e1 : (c.1 - T)/b = (x₀F H w-T)/b := by
    rw [h2, Nat.add_sub_cancel_left, mul_comm ((x₀F H w-T)/b), Nat.mul_add_div hb, Nat.div_eq_of_lt ((Nat.div_mul_le_self _ _).trans_lt (Nat.mod_lt _ hb)), add_zero]
  unfold ulE; rw [if_pos (by omega), if_pos (by omega), e1]

/-- High labels. -/
theorem ulE_hi (hb : 0 < b) (hu : 0 < u) (hH : 20*(u*b) + 2*T = H) {X₀ X₁ : ℝ} (h0 : 2 ≤ X₀) (h1 : X₀ < X₁) {w : ℕ} (hw : w < H) (h : T ≤ x₀F H w) (h2 : H ≤ 2*w) : ulE (20*u) X₀ X₁ b T w ≤ ulE (20*u) X₀ X₁ b T (x₀F H w) + Real.log 12 / Real.log (X₁/X₀) := by
  have e20 : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  obtain ⟨x, hx⟩ : ∃ x, x = x₀F H w := ⟨_, rfl⟩
  have hx' := hx
  unfold x₀F at hx'; rw [if_neg (by omega)] at hx'
  rw [← hx] at h ⊢
  have h5 : 2*((x-T)/b) < 20*u := by
    have g1 := Nat.div_mul_le_self (x-T) b
    by_contra g2
    have g3 := Nat.mul_le_mul_right b (not_lt.1 g2)
    rw [mul_assoc 2] at g3; omega
  have h6 : (w-T)/b = 20*u-1-(x-T)/b := by
    have g1 := Nat.div_add_mod' (x-T) b; have g2 := Nat.mod_lt (x-T) hb
    obtain ⟨D, hD⟩ : ∃ D, D = (x-T)/b := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (x-T)%b := ⟨_, rfl⟩
    rw [← hD] at g1 h5 ⊢; rw [← hm] at g1 g2
    have g3 : (20*u-1-D)*b + D*b + b = 20*(u*b) := by
      rw [← add_mul, ← Nat.succ_mul, show (20*u-1-D+D).succ = 20*u by omega]; exact e20
    have g4 : w - T = b*(20*u-1-D) + (b-1-m) := by rw [mul_comm b]; omega
    rw [g4, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega), add_zero]
  unfold ulE; rw [if_pos (by omega), if_pos (by omega), h6]
  exact ul_hi h5 (by omega) h0 h1

/-- **Labels next to a tied label.** `z` high; the last depth of a block has no tie. -/
theorem coin_tie {z x : Fin H} (hz : H < 2*z.1) (hn : T ≤ H - z.1 → (H - z.1 - T) % b % ℓ ≠ 0) (hx : x ∈ cl3 z) : coin T b ℓ x = coin T b ℓ z := by
  have h1 := z.2
  have e1 : x₀F H z = H-1-z.1 := if_neg (by omega)
  have key : ∀ w : Fin H, x₀F H w = x₀F H z → coin T b ℓ w = coin T b ℓ z := fun w hw => by unfold coin; simp only [hw]
  rcases mem_cl3.1 hx with h | h | h
  · rw [Fin.ext h]
  · have e2 : x₀F H x = H - z.1 := by unfold x₀F; rw [h, if_pos (by omega)]
    by_cases h2 : T ≤ H - z.1
    · have h3 := hn h2
      have h4 : H - z.1 - T ≠ 0 := fun h => h3 (by rw [h]; simp)
      obtain ⟨y, hy⟩ : ∃ y, H - z.1 - T = y + 1 := Nat.exists_eq_succ_of_ne_zero h4
      rw [hy] at h3
      have h5 : (y+1) % b ≠ 0 := fun h => h3 (by rw [h]; simp)
      have h6 : (y+1)/b = y/b := Nat.succ_div_of_not_dvd fun h => h5 (Nat.mod_eq_zero_of_dvd h)
      have h7 : (y+1)%b = y%b + 1 := by
        have g1 := Nat.div_add_mod' (y+1) b; have g2 := Nat.div_add_mod' y b; rw [h6] at g1; omega
      have h8 : (y+1)%b/ℓ = y%b/ℓ := by rw [h7] at h3 ⊢; exact Nat.succ_div_of_not_dvd fun h => h3 (Nat.mod_eq_zero_of_dvd h)
      unfold coin
      rw [dif_pos (by omega), dif_pos (by omega)]
      refine congrArg some (Fin.ext ?_)
      dsimp only
      rw [e1, e2, hy, show H-1-z.1-T = y by omega, h6, h8]
    · unfold coin; rw [dif_neg (by omega), dif_neg (by omega)]
  · exact key x (by unfold x₀F at e1 ⊢; rw [e1, h, if_pos (by omega)])

/-- Geometry of ties and big hubs. -/
structure HTie {H Kh : ℕ} (M T : ℕ) (eHub : Fin Kh → ℤ) (g : Fin H → Option (Fin H)) (supOf : Fin H → ℤ) (θ₁ G : ℕ) : Prop where
  th : H + 4*T + 10 ≤ 2*θ₁
  gt : θ₁ + G + T < H
  g1 : G ≤ θ₁
  tie : ∀ d d' y, g d = some y → g d' = some y → d = d'
  top : ∀ a, Out H T M (eHub a)
  sup : ∀ d y₀, g d = some y₀ → H ≤ y₀.1 + G ∧ θ₁ < d.1 ∧ d.1 = ((y₀.1 : ℤ) - supOf y₀).natAbs ∧ supOf y₀ < H

theorem HTie.geo {Kh M θ₁ G : ℕ} {eHub : Fin Kh → ℤ} {g : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} (h : HTie M T eHub g supOf θ₁ G) (hH : M + 2*T = H) (hℓ : 3 ≤ ℓ) : HGeo M T eHub g (coin T b ℓ) (2*ℓ) supOf θ₁ G :=
  { th := h.th
    c6 := by omega
    cn := fun y c hc => coin_dep (by omega) hc
    cT := fun y c hc => by have h1 := coin_near (by omega) hc; have h2 := y.2; have h3 := h1.1.trans h1.2.1; unfold x₀F at h3; split_ifs at h3 <;> omega
    gt := h.gt
    g1 := h.g1
    tie := h.tie
    top := h.top
    sup := h.sup }

section share
variable {U m N I σ Ic σc : ℕ} {Q : ℕ → ℕ} {X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe : ℝ} {kf ff : ℕ → ℝ}

/-- **Share of the contacts**: at most four fifths of the bound for all boundary families. -/
theorem con_share (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hI : Ic + 2*σ = H) (nu : S4Num u b T I σ U Q kf ff X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe) (tg : Fin H → Option (Fin H)) (x : Fin H) :
    (T ≤ x.1 ∧ x.1 < T + 20*(u*b) → ∑ j ∈ range m, ctL U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σ tg j (0, x) ≤ 4/5*(ζL*ulE (20*u) X₀ X₁ b T x + ζL*la)) ∧
      ∑ j ∈ range m, ctL U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σ tg j (0, x) ≤ 4/5*lo := by
  have hU := nu.U1
  have hbT := nu.bT
  have eM : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have hTI : 20*u*b + 2*(T-σ) = Ic := by omega
  have X6 : 6*(2:ℕ)*X₁*b + 1 ≤ Ic := by have h := nu.X6; rwa [hTI] at h
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have k0 : ∀ j, 0 ≤ kf j := fun j => (nu.all j).1.1
  have k2 : ∀ j, 0 ≤ 2*kf j := fun j => mul_nonneg zero_le_two (k0 j)
  have Q0 : ∀ j, 0 < Q j := fun j => (nu.all j).2.1.1
  have QU : ∀ j, Q j ≤ 2^j*U := fun j => (nu.all j).2.1.2
  have la0 : 0 ≤ la := by rw [nu.lae]; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X00).2 nu.X2)).le
  have e2 : ∑ j ∈ range m, ctL U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σ tg j (0, x) = ∑ j ∈ range m, ctB.load U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σ j (0, x) := sum_congr rfl fun j _ => if_neg (by decide : ¬ (0 : Fin 4) = 3)
  rw [e2]
  have lab {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hx : σ ≤ x.1 ∧ x.1 - σ < Ic) (h : ∀ j < m, min (x.1-σ) (Ic-1-(x.1-σ)) ≤ 3*(2*(2^j*U)) → (Q j:ℝ) ≤ ϑ*((2^j*U : ℕ) : ℝ)) :
      ∑ j ∈ range m, ctB.load U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σ j (0, x) ≤ 2*kb*(ulE (20*u) X₀ X₁ b (T-σ) (x-σ) + la)*(1 + 6*ϑ) := by
    have p2 := sb_lab (m := m) ctB_ok one_le_two hU Q0 QU k2 X00 nu.X2 hb hbT hTI X6 hx (mul_nonneg zero_le_two nu.k0) hϑ fun j hj hh => ⟨mul_le_mul_of_nonneg_left (nu.all j).1.2 zero_le_two, h j hj hh⟩
    rw [← nu.lae, univ_unique, sum_singleton] at p2
    have w0 : 0 ≤ 2*kb*(ulE (20*u) X₀ X₁ b (T-σ) (x-σ) + la)*(1 + 6*ϑ) := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two nu.k0) (add_nonneg (ulE_mem _ _ _ _).1 la0)) (by positivity)
    refine p2.trans (mul_le_of_le_one_right w0 ?_)
    rw [show ctB.a default = 1 from rfl]; split_ifs <;> norm_num
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · have h := lab nu.t0 ⟨by omega, by omega⟩ fun j _ hj => (nu.late j (by omega)).1
    have w3 : ulE (20*u) X₀ X₁ b (T-σ) (x-σ) = ulE (20*u) X₀ X₁ b T x := by
      unfold ulE; rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨h1, by omega⟩, show x.1-σ-(T-σ) = x.1-T by omega]
    rw [w3] at h
    refine h.trans_eq ?_
    rw [nu.ζLe]; ring
  · have k5 : 0 ≤ kb*(1 + 6*ϑ₁) := by have := nu.k0; have := nu.t1; positivity
    by_cases hx : σ ≤ x.1 ∧ x.1 - σ < Ic
    · have h := lab nu.t1 hx fun j _ _ => (nu.all j).2.2.1
      have h1 := mul_le_mul_of_nonneg_left (add_le_add_right (ulE_mem (X₀ := X₀) (X₁ := X₁) (20*u) b (T-σ) (x-σ)).2 la) k5
      rw [nu.loe]; linarith
    · refine (sum_eq_zero fun j _ => ?_).trans_le (by rw [nu.loe]; have := mul_nonneg k5 (add_nonneg zero_le_one la0); linarith)
      rw [SBun.load_lab, if_neg hx]

/-- **The contacts fit into nine tenths of the probability of their block.** -/
theorem con_coin (hu : 0 < u) (hb : 0 < b) (hH : 20*u*b + 2*T = H) (hIc : Ic + 2*σc = H) (hℓ : 0 < ℓ) (nu : S4Num u b T I σc U Q kf ff X₀ X₁ kb ϑ₀ ϑ₁ ι₀ la lo ζL ζD p₀ pe) {tg : Fin H → Option (Fin H)} {ls : ℕ → Fin 4 × Fin H → ℝ}
    (hls : ls = ls4 U Q (eta U (bn kf X₀ X₁ U b)) (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) I σ Ic σc tg m) (bd : Bnd u b T H (m+m) 208 X₀ X₁ ls (ff4 ff m) ζL ζD la lo p₀ pe) {ρ₀ : ℝ} (hρ : ρ₀ = ((208:ℕ)+1)*p₀) (p0 : 0 ≤ p₀) (hpe : 0 ≤ pe) (L0 : 0 ≤ ζL) (ct0 : lo + 208*pe ≤ 942/1000) (hpe1 : 208*pe ≤ 1/10) (x0 : 2 ≤ X₀) (L1 : ζL ≤ 1) (hla : la ≤ 100*p₀)
    {y : Fin H} (hy : H < 2*y.1) :
    ∑ k ∈ univ.filter (fun j : Fin (m+m) => m ≤ j.1), alG ls (ff4 ff m) k (0, y) ≤ (coin T b ℓ y).elim 1 (piC (20*u) X₀ X₁ b T ζL la ρ₀) * (9/10) := by
  have eM : 20*u*b = 20*(u*b) := mul_assoc _ _ _
  have X00 : 0 < X₀ := by linarith [nu.X1]
  have la0 : 0 ≤ la := by rw [nu.lae]; exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos ((one_lt_div X00).2 nu.X2)).le
  obtain ⟨l', hl'⟩ : ∃ l' : ℕ → Fin 4 × Fin H → ℝ, l' = fun j z => if m ≤ j then ls j z else 0 := ⟨_, rfl⟩
  have e1 : ∑ k ∈ univ.filter (fun j : Fin (m+m) => m ≤ j.1), alG ls (ff4 ff m) k (0, y) = ∑ j ∈ range (m+m), alG l' (ff4 ff m) j (0, y) := by
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range fun j => alG l' (ff4 ff m) j (0, y)]
    refine sum_congr rfl fun j _ => ?_
    unfold alG; rw [hl']; dsimp only
    by_cases h : m ≤ j.1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg (lt_irrefl _)]
  have n' : ∀ j, 0 ≤ l' j (0, y) := fun j => by rw [hl']; dsimp only; split_ifs; exacts [bd.nn _ _, le_rfl]
  have c' : ((range (m+m)).filter fun j => 0 < l' j (0, y)).card ≤ 208 := (card_le_card (monotone_filter_right _ fun j h => by
    rw [hl'] at h; dsimp only at h; split_ifs at h with h1; exacts [h, absurd h (lt_irrefl _)])).trans (bd.cnt (0, y))
  have ne : ∀ j, l' j (0, y) ≠ 0 → ls j (0, y) ≠ 0 := fun j h => by rw [hl'] at h; dsimp only at h; split_ifs at h with h1; exacts [h, absurd rfl h]
  have e2 : ∑ j ∈ range (m+m), l' j (0, y) = ∑ j ∈ range m, ctL U Q (eta U (bn (fun j => 2*kf j) X₀ X₁ U b)) Ic σc tg j (0, y) := by
    rw [sum_range_add, sum_eq_zero fun j hj => by rw [hl']; exact if_neg (not_le.2 (mem_range.1 hj)), zero_add]
    refine sum_congr rfl fun j _ => ?_
    rw [hl']; dsimp only; rw [if_pos (Nat.le_add_right _ _), hls]; unfold ls4; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  obtain ⟨s1, s2⟩ := con_share (m := m) hb hH hIc nu tg y
  rw [e1]
  cases hc : coin T b ℓ y with
  | none =>
    refine (alG_sum n' c' hpe fun j _ => bd.fe j).trans ?_
    rw [e2]; show _ ≤ (1:ℝ)*(9/10)
    push_cast; linarith
  | some c =>
    have h2 := coin_near hℓ hc
    have h3 : T ≤ y.1 ∧ y.1 < T + 20*(u*b) := by have := y.2; have h4 := h2.1.trans h2.2.1; unfold x₀F at h4; rw [if_neg (by omega)] at h4; omega
    refine (alG_sum n' c' p0 fun j hj => bd.labf j y h3.1 h3.2 (ne j hj)).trans ?_
    rw [e2]; show _ ≤ piC (20*u) X₀ X₁ b T ζL la ρ₀ c * (9/10)
    unfold piC; rw [coin_ul hb hℓ (by omega) X₀ X₁ hc, hρ]
    have h4 := s1 h3
    have h5 := mul_nonneg L0 (ulE_mem (X₀ := X₀) (X₁ := X₁) (20*u) b T (x₀F H y)).1
    have h6 := mul_le_mul L1 hla la0 zero_le_one
    have h7 := mul_le_mul_of_nonneg_left (ulE_hi (X₀ := X₀) (X₁ := X₁) hb hu (by omega : 20*(u*b) + 2*T = H) x0 nu.X2 y.2 (h2.1.trans h2.2.1) hy.le) L0
    rw [show Real.log 12 / Real.log (X₁/X₀) = la by rw [nu.lae]; norm_num] at h7
    push_cast; linarith
end share
end LargeTrees.LongChains

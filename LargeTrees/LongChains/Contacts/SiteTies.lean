import LargeTrees.LongChains.Contacts.BlockEndTies
import LargeTrees.LongChains.Contacts.SwitchingSites

/-!
# Class 4: ties for the sites of the layout

Site `j` has the label `2U - σc + Q j`, `Q 0 ≤ 1`, `Q j ≤ 1 + S j`, and serves `s j ≥ B` candidates one after the other.
**`sched_rate`**: the offset at depth `t` is at most `1 + (S/B) t`, and at most `t` for `t ≥ 1`.
**`site_sched`**: the ties for `lay4`. The candidate at depth `0` is dropped, so the loss is `(κ + 4/ℓ) hi + 2`.
**`good_lab`**: few labels are bad for `LinkLab`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem sched_rate {s Q : ℕ → ℕ} {B S : ℕ} (hs : ∀ j, 0 < s j) (hB : ∀ j, B ≤ s j) (B0 : 0 < B) (hSB : S + 1 ≤ B) (hQ : Monotone Q) (hS : ∀ j, Q j ≤ 1 + S*j) :
    Monotone (fun t => Q (siteOf s hs t)) ∧ (∀ t, 1 ≤ t → Q (siteOf s hs t) ≤ t) ∧ ∀ t, (Q (siteOf s hs t) : ℝ) ≤ (S:ℝ)/B*t + 1 := by
  refine ⟨hQ.comp siteOf_mono, fun t ht => ?_, fun t => ?_⟩
  · have h1 := siteOf_mul (hs := hs) hB t; have h2 := hS (siteOf s hs t)
    rcases Nat.eq_zero_or_pos (siteOf s hs t) with h | h
    · rw [h] at h2 ⊢; omega
    · have h3 := Nat.mul_le_mul_left (siteOf s hs t) hSB
      rw [mul_add, mul_one, mul_comm _ S] at h3; omega
  · have h1 : (siteOf s hs t : ℝ) ≤ (t:ℝ)/B := (le_div_iff₀ (Nat.cast_pos.2 B0)).2 (by exact_mod_cast siteOf_mul (hs := hs) hB t)
    have h2 : (Q (siteOf s hs t) : ℝ) ≤ 1 + S*(siteOf s hs t : ℝ) := by exact_mod_cast hS (siteOf s hs t)
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) S)
    rw [div_mul_eq_mul_div, mul_div_assoc]; linarith

/-- The candidate at depth `t ≥ 1` gets the length `I - 1 - t - q t`. -/
def sTg (H I Ic σc tm : ℕ) (q : ℕ → ℕ) (d : Fin H) : Option (Fin H) :=
  if h : ∃ t, (1 ≤ t ∧ t < tm ∧ d.1 + t + q t + 1 = I) ∧ σc + (Ic-1-t) < H then some ⟨σc + (Ic-1-h.choose), h.choose_spec.2⟩ else none

theorem sTg_some {H I Ic σc tm : ℕ} {q : ℕ → ℕ} {d z : Fin H} (h : sTg H I Ic σc tm q d = some z) : ∃ t, 1 ≤ t ∧ t < tm ∧ d.1 + t + q t + 1 = I ∧ z.1 = σc + (Ic-1-t) := by
  unfold sTg at h; split_ifs at h with h1
  exact ⟨h1.choose, h1.choose_spec.1.1, h1.choose_spec.1.2.1, h1.choose_spec.1.2.2, (congrArg Fin.val (Option.some.inj h)).symm⟩

theorem sTg_at {H I Ic σc tm : ℕ} {q : ℕ → ℕ} {d : Fin H} {t : ℕ} (h0 : 1 ≤ t) (h1 : t < tm) (h2 : d.1 + t + q t + 1 = I) (h3 : σc + (Ic-1-t) < H) : sTg H I Ic σc tm q d ≠ none := by
  have ex : ∃ t, (1 ≤ t ∧ t < tm ∧ d.1 + t + q t + 1 = I) ∧ σc + (Ic-1-t) < H := ⟨t, ⟨h0, h1, h2⟩, h3⟩
  unfold sTg; rw [dif_pos ex]; exact Option.some_ne_none _

theorem site_sched {H U I Ic σc M T tm b ℓ Kh : ℕ} {q : ℕ → ℕ} {κ : ℝ} (hI : I + 2*U = H) (hIc : Ic + 2*σc = H) (hσ : U ≤ σc) (hH : 20*M + 2*T = H) (hT : T ≤ 3*M) (htm : 2*tm + σc + 4 ≤ M)
    (hq : Monotone q) (hqt : ∀ t, 1 ≤ t → q t ≤ t) (hκ : 0 ≤ κ) (hR : ∀ t, (q t : ℝ) ≤ κ*t + 1) (hℓ : 0 < ℓ) (hℓb : ℓ ≤ b) (hG : b + σc ≤ T + 2*U) (eHub : Fin Kh → ℤ) (hHub : ∀ a, Out H T (20*M) (eHub a)) :
    ∃ tg : Fin H → Option (Fin H), (∀ d d' z, tg d = some z → tg d' = some z → d = d') ∧
      (∀ d z, tg d = some z → ∃ t, 1 ≤ t ∧ t < tm ∧ z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t ∧ (z.1:ℤ) = 2*(U:ℤ) - σc + q t + d.1) ∧ (∀ d z, tg d = some z → 16*M < d.1) ∧
      HTie (20*M) T eHub tg (fun z => 2*(U:ℤ) - σc + q (σc + (Ic-1) - z.1)) (H/2 + 2*T + 6) (tm + σc) ∧ (∀ d z, tg d = some z → T ≤ H - z.1 → (H - z.1 - T) % b % ℓ ≠ 0) ∧
      ∀ lo hi : ℕ, 2*U ≤ lo → hi ≤ tm → (((Ioo lo hi).filter (Unt tg)).card : ℝ) ≤ (κ + 4/ℓ)*hi + 2 := by
  obtain ⟨g, hg'⟩ : ∃ g, g = sTg H I Ic σc tm q := ⟨_, rfl⟩
  have hg : ∀ {d z}, g d = some z → ∃ t, 1 ≤ t ∧ t < tm ∧ z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t ∧ (z.1:ℤ) = 2*(U:ℤ) - σc + q t + d.1 ∧ 16*M < d.1 ∧ d.1 + t + q t + 1 = I := fun {d z} h => by
    rw [hg'] at h
    obtain ⟨t, h0, h1, h2, h3⟩ := sTg_some h
    have h4 := hqt t h0
    exact ⟨t, h0, h1, h3, ⟨by omega, by omega⟩, by omega, by omega, by omega, h2⟩
  have inj : ∀ d d' z, g d = some z → g d' = some z → d = d' := fun d d' z h h' => by
    obtain ⟨t, h0, h1, h2, h3, -, -, -, h4⟩ := hg h; obtain ⟨t', h0', h1', h2', h3', -, -, -, h4'⟩ := hg h'
    obtain rfl : t = t' := by omega
    exact Fin.ext (by omega)
  have hTie : HTie (20*M) T eHub g (fun z => 2*(U:ℤ) - σc + q (σc + (Ic-1) - z.1)) (H/2 + 2*T + 6) (tm + σc) := by
    refine ⟨by omega, by omega, by omega, inj, hHub, fun d z h => ?_⟩
    obtain ⟨t, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hg h
    have h8 := hqt t h0
    rw [show σc + (Ic-1) - z.1 = t by omega]
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨tg, sub, coin, rem⟩ := tie_drop hI hIc hℓ hℓb hG inj fun d z h => by
    obtain ⟨t, h0, h1, h2, h3, h4, -⟩ := hg h; exact ⟨t, h2, h3, h4⟩
  refine ⟨tg, fun d d' z h h' => inj d d' z (sub _ _ h) (sub _ _ h'), fun d z h => ?_, fun d z h => ?_, hTie.mono sub, coin, fun lo hi h1 h2 => ?_⟩
  · obtain ⟨t, h0, h1, h2, h3, h4, h5, -⟩ := hg (sub d z h); exact ⟨t, h0, h1, h2, h3, h4, h5⟩
  · obtain ⟨t, h0, h1, h2, h3, h4, h5, h6, -⟩ := hg (sub d z h); exact h6
  -- untied lengths: `t + a t`, `a t = 2U + 1 + q t`, `t ≥ 1`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, a = fun t => 2*(U:ℤ) + 1 + q t := ⟨_, rfl⟩
  have am : Monotone a := fun i j h => by have := hq h; rw [ha]; dsimp only; omega
  have m1 := switch_miss am {0} (hi:ℤ)
  obtain ⟨n, hn⟩ : ∃ n, n = ((hi:ℤ) - a 0).toNat := ⟨_, rfl⟩
  rw [← hn] at m1
  have n1 : n ≤ hi := by rw [hn, ha]; dsimp only; omega
  have m2 : (({0} : Finset ℕ).filter (· < n)).card ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
  have m3 : (Ioo lo hi).filter (Unt g) ⊆ Ico (2*U+1) (2*U+1+q 0) ∪ ((Ico (a 0) (hi:ℤ)).filter fun h => ¬ ∃ t : ℕ, t ∉ ({0} : Finset ℕ) ∧ (t:ℤ) + a t = h).image Int.toNat := fun x hx => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    have h5 := mem_Ioo.1 h3
    by_cases h6 : x < 2*U+1+q 0
    · exact mem_union_left _ (mem_Ico.2 ⟨by omega, h6⟩)
    refine mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_Ico.2 ⟨by rw [ha]; dsimp only; omega, by omega⟩, ?_⟩, Int.toNat_natCast x⟩)
    rintro ⟨t, h7, h8⟩
    have h7 : 1 ≤ t := by rw [mem_singleton] at h7; omega
    rw [ha] at h8; dsimp only at h8
    have h9 : H - x < H := by omega
    refine sTg_at (d := (⟨H-x, h9⟩ : Fin H)) h7 (by omega : t < tm) (show H - x + t + q t + 1 = I by omega) (by omega : σc + (Ic-1-t) < H) ?_
    rw [← hg']; exact h4 h9
  have m4 := (card_le_card m3).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at m4
  have m5 : ((Ioo lo hi).filter (Unt g)).card ≤ q n + 1 := by
    have h3 : a n - a 0 = q n - q 0 := by rw [ha]; dsimp only; ring
    omega
  have m6 : (((Ioo lo hi).filter (Unt g)).card : ℝ) ≤ q n + 1 := by exact_mod_cast m5
  have m7 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 n1) hκ
  have m8 := hR n; have m9 := rem lo hi (by omega)
  linarith

/-- **Bad labels are few.** -/
theorem good_lab {H Kh Bs Nt N L : ℕ} {eHub : Fin Kh → ℤ} {g : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hN : (univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀).card ≤ Nt) :
    ∃ BadL : Finset ℕ, (∀ x : ℕ, x ≤ L → x ∉ BadL → LinkLab H eHub g supOf N Bs x) ∧ Bs*BadL.card ≤ 256*((Kh+1)^4*(N+1))*Bs + 768*((Kh+1)^4*(N+1))*Nt := by
  refine ⟨(((range (L+1)).image fun x : ℕ => (x:ℤ)).filter fun e => ¬ LinkLab H eHub g supOf N Bs e).image Int.toNat, fun x h1 h2 => ?_, (Nat.mul_le_mul_left _ card_image_le).trans (linkLab_few hg hN _)⟩
  refine by_contra fun h3 => h2 (mem_image.2 ⟨x, mem_filter.2 ⟨mem_image_of_mem _ (mem_range.2 (by omega)), h3⟩, Int.toNat_natCast x⟩)

/-- **Bad high labels are few**: the labels `H - x`. -/
theorem good_lab_high {H Kh Bs Nt N L : ℕ} {eHub : Fin Kh → ℤ} {g : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hN : (univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀).card ≤ Nt) :
    ∃ BadH : Finset ℕ, (∀ x : ℕ, x ≤ L → x ∉ BadH → LinkLab H eHub g supOf N Bs ((H:ℤ) - x)) ∧ Bs*BadH.card ≤ 256*((Kh+1)^4*(N+1))*Bs + 768*((Kh+1)^4*(N+1))*Nt := by
  refine ⟨(((range (L+1)).image fun x : ℕ => (H:ℤ) - x).filter fun e => ¬ LinkLab H eHub g supOf N Bs e).image fun e => ((H:ℤ) - e).toNat, fun x h1 h2 => ?_, (Nat.mul_le_mul_left _ card_image_le).trans (linkLab_few hg hN _)⟩
  exact by_contra fun h3 => h2 (mem_image.2 ⟨(H:ℤ) - x, mem_filter.2 ⟨mem_image_of_mem _ (mem_range.2 (by omega)), h3⟩, by omega⟩)

end LargeTrees.LongChains

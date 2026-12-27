import LargeTrees.BoundedSkeleton.RootedTrees
import LargeTrees.ManyLeaves.Signed

/-!
# Signed consistent labellings on a vertex subset, and grafting of sections

`SCons C z p g`: `g` is zero at the root `z`, nonzero elsewhere, `|g|` is injective on `C`, and the
absolute labels equal the edge lengths as multisets. `exists_scons` transports `signed`;
`SCons.sections` prepares `r` sections (`chains.tex`, "Replacing a section"): the root edge of `c i`
is subdivided by `q, (q - c)/2, (q + c)/2` and a path `(a + e)/2, (a - e)/2, -e` is hung at `a i`.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

structure SCons (C : Finset V) (z : V) (p : V → V) (g : V → ℤ) : Prop where
  root : z ∈ C
  zero : g z = 0
  ne : ∀ v ∈ C, v ≠ z → g v ≠ 0
  inj : ∀ v ∈ C, ∀ w ∈ C, |g v| = |g w| → v = w
  bal : (C.erase z).val.map (fun v => |g v|) = (C.erase z).val.map fun v => |g v - g (p v)|

/-- `signed` on a vertex set ordered by an injective key, scaled by `4L`, positive at `t`. -/
theorem exists_scons {C : Finset V} {z : V} {p : V → V} (hz : z ∈ C)
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (κ : V → ℕ) (hκ : Set.InjOn κ C)
    (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) {L : ℕ} (hL : 0 < L) (t : V) (ht : t ∈ C) (htz : t ≠ z) :
    ∃ g : V → ℤ, SCons C z p g ∧ 0 < g t ∧ (∀ v ∈ C, (4 * L : ℤ) ∣ g v) ∧
      ∀ v ∈ C, |g v| ≤ 4 * L * (256 * C.card + 1032) := by
  obtain ⟨s', idx, hs1, hs2, hmono⟩ := BoundedSkeleton.enum z C κ hκ
  have hidx : ∀ v ∈ C, ∀ w ∈ C, idx v = idx w → v = w := fun v hv w hw e => by
    rw [← (hs2 v hv).2, ← (hs2 w hw).2, e]
  have hidxz : idx z = 0 := by
    by_contra h0
    obtain ⟨h0C, h0i⟩ := hs1 0 (card_pos.2 ⟨z, hz⟩)
    have hne : s' 0 ≠ z := fun h => h0 (by rw [← h, h0i])
    have := hmono _ (hin _ h0C hne) _ h0C (hdec _ h0C hne)
    omega
  have hs0 : ∀ v, 1 ≤ v → v < C.card → s' v ≠ z := fun v h1 h2 h => by
    have := (hs1 v h2).2
    rw [h, hidxz] at this; omega
  have hIco : ∀ v ∈ C, v ≠ z → idx v ∈ Ico 1 C.card := fun v hv hvz =>
    mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 fun h => hvz (hidx v hv z hz (h.trans hidxz.symm)),
      (hs2 v hv).1⟩
  obtain ⟨f, hf0, hf1, hfinj, hfb⟩ := signed C.card (fun v => idx (p (s' v))) fun v h1 h2 => by
    obtain ⟨hvC, hvi⟩ := hs1 v h2
    have := hmono _ (hin _ hvC (hs0 v h1 h2)) _ hvC (hdec _ hvC (hs0 v h1 h2))
    rwa [hvi] at this
  have hval : (C.erase z).val.map idx = (Ico 1 C.card).val := by
    have himg : (C.erase z).image idx = Ico 1 C.card := by
      ext i
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨v, ⟨hvz, hvC⟩, rfl⟩
        exact hIco v hvC hvz
      · intro hi
        obtain ⟨h1, h2⟩ := mem_Ico.1 hi
        exact ⟨s' i, ⟨hs0 i h1 h2, (hs1 i h2).1⟩, (hs1 i h2).2⟩
    rw [← himg, image_val_of_injOn fun v hv w hw h =>
      hidx v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) h]
  have hL' : (0 : ℤ) < 4 * L := by positivity
  -- the sign making the label at `t` positive
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℤ, |σ| = 1 ∧ 0 < σ * f (idx t) := by
    rcases lt_or_gt_of_ne (hf1 _ (hIco t ht htz)).1 with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have habs : ∀ x : ℤ, |4 * L * (σ * x)| = 4 * L * |x| := fun x => by
    rw [abs_mul, abs_mul σ, hσ, one_mul, abs_of_pos hL']
  refine ⟨fun v => 4 * L * (σ * f (idx v)), ⟨hz, by simp [hidxz, hf0], ?_, ?_, ?_⟩,
    mul_pos hL' hσt, fun v _ => dvd_mul_right _ _, ?_⟩
  · intro v hv hvz
    exact mul_ne_zero hL'.ne' (mul_ne_zero hσ0 (hf1 _ (hIco v hv hvz)).1)
  · intro v hv w hw e
    simp only [habs] at e
    have e' := mul_left_cancel₀ hL'.ne' e
    by_cases hvz : v = z <;> by_cases hwz : w = z
    · rw [hvz, hwz]
    · rw [hvz, hidxz, hf0, abs_zero] at e'
      exact absurd (abs_eq_zero.1 e'.symm) (hf1 _ (hIco w hw hwz)).1
    · rw [hwz, hidxz, hf0, abs_zero] at e'
      exact absurd (abs_eq_zero.1 e') (hf1 _ (hIco v hv hvz)).1
    · exact hidx v hv w hw (hfinj _ (hIco v hv hvz) _ (hIco w hw hwz) e')
  · have := congrArg (Multiset.map fun n : ℕ => (4 * L * n : ℤ)) hfb
    rw [← hval, Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map] at this
    refine (Multiset.map_congr rfl fun v _ => ?_).trans
      (this.trans (Multiset.map_congr rfl fun v hv => ?_))
    · simp only [Function.comp_apply, Int.natCast_natAbs, habs]
    · simp only [Function.comp_apply, Int.natCast_natAbs]
      rw [(hs2 v (mem_of_mem_erase (mem_def.2 hv))).2, ← mul_sub, ← mul_sub, habs]
  · intro v hv
    show |4 * L * (σ * f (idx v))| ≤ _
    rw [habs]
    refine mul_le_mul_of_nonneg_left ?_ hL'.le
    by_cases hvz : v = z
    · rw [hvz, hidxz, hf0, abs_zero]; positivity
    · exact (hf1 _ (hIco v hv hvz)).2

/-- A multiple `u ∈ (M, 2M]` of `q` for which `T(X + u)`, `T(u - X)`, `2Tu` avoid a small set `B`. -/
theorem exists_fresh (B : Finset ℤ) {T : ℤ} (hT : 0 < T) (X : ℤ) {M q : ℤ} (hq : 0 < q) (hM : 3 * (B.card : ℤ) < M / q) :
    ∃ u, q ∣ u ∧ M < u ∧ u ≤ 2 * M ∧ T * (X + u) ∉ B ∧ T * (u - X) ∉ B ∧ T * (2 * u) ∉ B := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = M / q := ⟨_, rfl⟩
  rw [← hM'] at hM
  obtain ⟨u, hu, hun⟩ : ∃ u ∈ Ioc M' (2 * M'), u ∉ (B.image fun b => (b / T - X) / q) ∪
      ((B.image fun b => (b / T + X) / q) ∪ B.image fun b => b / T / 2 / q) := by
    apply exists_mem_not_mem_of_card_lt_card
    have h1 := card_union_le (B.image fun b => (b / T - X) / q)
      ((B.image fun b => (b / T + X) / q) ∪ B.image fun b => b / T / 2 / q)
    have h2 := card_union_le (B.image fun b => (b / T + X) / q) (B.image fun b => b / T / 2 / q)
    have h3 : (B.image fun b => (b / T - X) / q).card ≤ B.card := card_image_le
    have h4 : (B.image fun b => (b / T + X) / q).card ≤ B.card := card_image_le
    have h5 : (B.image fun b => b / T / 2 / q).card ≤ B.card := card_image_le
    have h6 : (Ioc M' (2 * M')).card = (2 * M' - M').toNat := Int.card_Ioc _ _
    omega
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hun
  have hd : ∀ x, T * x / T = x := fun x => Int.mul_ediv_cancel_left x hT.ne'
  have hdq : ∀ x, q * x / q = x := fun x => Int.mul_ediv_cancel_left x hq.ne'
  have a1 := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 (mem_Ioc.1 hu).1) hq.le
  have a2 := mul_le_mul_of_nonneg_left (mem_Ioc.1 hu).2 hq.le
  have a3 := Int.lt_ediv_add_one_mul_self M hq
  have a4 := Int.ediv_mul_le M hq.ne'
  rw [← hM'] at a3 a4
  refine ⟨q * u, dvd_mul_right _ _, by linarith, by linarith, fun hb => hun.1 _ hb (by rw [hd, add_sub_cancel_left, hdq]),
    fun hb => hun.2.1 _ hb (by rw [hd, sub_add_cancel, hdq]), fun hb => hun.2.2 _ hb (by
      rw [hd, Int.mul_ediv_cancel_left _ two_ne_zero, hdq])⟩

set_option maxHeartbeats 1000000 in
/-- One section: a path of three vertices hung at `a`, and the root edge of `c` subdivided. The residues modulo `q` stay in
a set `Dq` closed under halving and `x ↦ -x`. -/
theorem SCons.graft {C : Finset V} {z : V} {p p' : V → V} {g : V → ℤ} (h : SCons C z p g)
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) {L : ℕ} (hL : 0 < L) {q : ℕ} (hq : 0 < q) (Dq : Finset (ZMod q)) (hq0 : 0 ∈ Dq)
    (hq2 : ∀ x, 2 * x ∈ Dq → x ∈ Dq) (hqn : ∀ x ∈ Dq, -x ∈ Dq) {a c : V} {S : ℕ → V}
    (ha : a ∈ C ∧ a ≠ z) (hc : c ∈ C ∧ c ≠ z ∧ p c = z) (hda : (4 * L : ℤ) ∣ g a)
    (hdc : (4 * L : ℤ) ∣ g c) (hra : (g a : ZMod q) ∈ Dq) (hrc : (g c : ZMod q) ∈ Dq) (hSnew : ∀ k < 6, S k ∉ C)
    (hSinj : ∀ k < 6, ∀ k' < 6, S k = S k' → k = k')
    (hp : p' (S 0) = a ∧ p' (S 1) = S 0 ∧ p' (S 2) = S 1 ∧ p' (S 3) = z ∧
      p' (S 4) = S 3 ∧ p' (S 5) = S 4 ∧ p' c = S 5)
    (hpold : ∀ v ∈ C, v ≠ c → p' v = p v) {W : ℤ} (hW : (L : ℤ) * (1000 * (q * (C.card + 1))) ≤ W)
    (hba : 4 * |g a| ≤ W) (hbc : 4 * |g c| ≤ W) :
    ∃ g' : V → ℤ, SCons (C ∪ (range 6).image S) z p' g' ∧ (∀ v ∈ C, g' v = g v) ∧
      (∀ k < 6, (2 * L : ℤ) ∣ g' (S k) ∧ |g' (S k)| ≤ 2 * W ∧ (g' (S k) : ZMod q) ∈ Dq ∧ W ≤ 4 * |g' (S k)|) ∧
      (4 * L : ℤ) ∣ g' (S 2) ∧ -(2 * W) ≤ g' (S 2) ∧ g' (S 2) ≤ -W ∧
        (4 * L : ℤ) ∣ g' (S 3) ∧ W ≤ g' (S 3) ∧ g' (S 3) ≤ 2 * W := by
  obtain ⟨A, hA⟩ := hda
  obtain ⟨D, hD⟩ := hdc
  have hL4 : (0 : ℤ) < 4 * L := by positivity
  have hT : (0 : ℤ) < 2 * L := by positivity
  have hA0 : A ≠ 0 := by rintro rfl; exact h.ne a ha.1 ha.2 (by rw [hA, mul_zero])
  have hD0 : D ≠ 0 := by rintro rfl; exact h.ne c hc.1 hc.2.1 (by rw [hD, mul_zero])
  obtain ⟨M, hM⟩ : ∃ M, M = W / (4 * L) := ⟨_, rfl⟩
  have hM1 : 4 * L * M ≤ W := hM ▸ Int.mul_ediv_self_le hL4.ne'
  have hM2 : W < 4 * L * (M + 1) := by
    have := Int.lt_ediv_add_one_mul_self W hL4
    rw [← hM] at this; linarith only [this]
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hM3' : 250 * ((C.card : ℤ) + 1) ≤ M / q := by
    refine Int.le_ediv_of_mul_le hqZ ?_
    rw [hM]; exact Int.le_ediv_of_mul_le hL4 (by linarith only [hW])
  have hM3 : 250 * ((C.card : ℤ) + 1) ≤ M := hM3'.trans (Int.ediv_le_self _ (by
    rw [hM]; exact Int.ediv_nonneg ((by positivity : (0 : ℤ) ≤ L * (1000 * (q * (C.card + 1)))).trans hW) hL4.le))
  have small : ∀ X : ℤ, 4 * |4 * L * X| ≤ W → 4 * |X| ≤ M := fun X hX => by
    rw [abs_mul, abs_of_pos hL4] at hX
    have : 4 * (L : ℤ) * (4 * |X|) < 4 * L * (M + 1) := by linarith only [hX, hM2]
    have := lt_of_mul_lt_mul_left this hL4.le
    omega
  have hA4 := small A (hA ▸ hba)
  have hD4 := small D (hD ▸ hbc)
  have hA1 := neg_abs_le A
  have hA2 := le_abs_self A
  have hD1 := neg_abs_le D
  have hD2 := le_abs_self D
  -- the free parameters `e = 4 L u`, `q = 4 L y`
  have hB1 : (C.image fun v => |g v|).card ≤ C.card := card_image_le
  obtain ⟨u, hqu, hu1, hu2, hf0, hf1, hf2⟩ := exists_fresh (C.image fun v => |g v|) hT A (M := M) hqZ
    (by omega)
  obtain ⟨y, hqy, hy1, hy2, hf5, hf4, hf3⟩ := exists_fresh ((C.image fun v => |g v|) ∪
    {2 * L * (A + u), 2 * L * (u - A), 2 * L * (2 * u)}) hT D (M := M) hqZ (by
      have h1 := card_union_le (C.image fun v => |g v|)
        {2 * L * (A + u), 2 * L * (u - A), 2 * L * (2 * u)}
      have h2 : ({2 * L * (A + u), 2 * L * (u - A), 2 * L * (2 * u)} : Finset ℤ).card ≤ 3 :=
        card_le_three
      omega)
  simp only [mem_union, mem_insert, mem_singleton, not_or, mul_right_inj' hT.ne'] at hf3 hf4 hf5
  -- signed labels `2 L n k` and their absolute values `2 L m k`
  obtain ⟨n, n0, n1, n2, n3, n4, n5⟩ : ∃ n : ℕ → ℤ, n 0 = A + u ∧ n 1 = A - u ∧ n 2 = -(2 * u) ∧
      n 3 = 2 * y ∧ n 4 = y - D ∧ n 5 = D + y :=
    ⟨fun | 0 => A + u | 1 => A - u | 2 => -(2 * u) | 3 => 2 * y | 4 => y - D | _ => D + y,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a0 : |n 0| = A + u := by rw [n0, abs_of_pos (by omega)]
  have a1 : |n 1| = u - A := by rw [n1, abs_of_neg (by omega)]; ring
  have a2 : |n 2| = 2 * u := by rw [n2, abs_of_neg (by omega)]; ring
  have a3 : |n 3| = 2 * y := by rw [n3, abs_of_pos (by omega)]
  have a4 : |n 4| = y - D := by rw [n4, abs_of_pos (by omega)]
  have a5 : |n 5| = D + y := by rw [n5, abs_of_pos (by omega)]
  have hTabs : ∀ x : ℤ, |2 * L * x| = 2 * L * |x| := fun x => by rw [abs_mul, abs_of_pos hT]
  have hnpos : ∀ k < 6, 0 < |n k| ∧ |n k| ≤ 4 * M ∧ 3 * M < 4 * |n k| := fun k hk => by
    interval_cases k <;> simp only [a0, a1, a2, a3, a4, a5] <;> omega
  have hnB : ∀ k < 6, ∀ v ∈ C, 2 * L * |n k| ≠ |g v| := fun k hk v hv e => by
    have hm : 2 * L * |n k| ∈ C.image fun v => |g v| := mem_image.2 ⟨v, hv, e.symm⟩
    interval_cases k
    · exact hf0 (a0 ▸ hm)
    · exact hf1 (a1 ▸ hm)
    · exact hf2 (a2 ▸ hm)
    · exact hf3.1 (a3 ▸ hm)
    · exact hf4.1 (a4 ▸ hm)
    · exact hf5.1 (a5 ▸ hm)
  have hninj : ∀ k < 6, ∀ k' < 6, |n k| = |n k'| → k = k' := fun k hk k' hk' e => by
    obtain ⟨-, b1, b2, b3⟩ := hf3
    obtain ⟨-, b4, b5, b6⟩ := hf4
    obtain ⟨-, b7, b8, b9⟩ := hf5
    interval_cases k <;> interval_cases k' <;> simp only [a0, a1, a2, a3, a4, a5] at e <;> omega
  obtain ⟨g', hS, hC⟩ : ∃ g' : V → ℤ, (∀ k < 6, g' (S k) = 2 * L * n k) ∧ ∀ v ∈ C, g' v = g v := by
    classical
    refine ⟨fun v => if v ∈ C then g v else
      if hk : ∃ k < 6, S k = v then 2 * L * n hk.choose else 0, fun k hk => ?_, fun v hv => if_pos hv⟩
    have hex : ∃ k' < 6, S k' = S k := ⟨k, hk, rfl⟩
    simp only [if_neg (hSnew k hk), dif_pos hex]
    rw [hSinj _ hex.choose_spec.1 k hk hex.choose_spec.2]
  have hmem : ∀ v, v ∈ C ∪ (range 6).image S → v ∈ C ∨ ∃ k < 6, v = S k := fun v hv => by
    rcases mem_union.1 hv with hv | hv
    · exact Or.inl hv
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
      exact Or.inr ⟨k, mem_range.1 hk, rfl⟩
  have hSabs : ∀ k < 6, |g' (S k)| = 2 * L * |n k| := fun k hk => by rw [hS k hk, hTabs]
  refine ⟨g', ⟨mem_union_left _ h.root, by rw [hC z h.root, h.zero], ?_, ?_, ?_⟩, hC, ?_, ?_⟩
  · intro v hv hvz
    rcases hmem v hv with hv | ⟨k, hk, rfl⟩
    · rw [hC v hv]; exact h.ne v hv hvz
    · rw [hS k hk]; exact mul_ne_zero hT.ne' (abs_pos.1 (hnpos k hk).1)
  · intro v hv w hw e
    rcases hmem v hv with hv | ⟨k, hk, rfl⟩ <;> rcases hmem w hw with hw | ⟨k', hk', rfl⟩
    · rw [hC v hv, hC w hw] at e; exact h.inj v hv w hw e
    · rw [hC v hv, hSabs k' hk'] at e; exact absurd e.symm (hnB k' hk' v hv)
    · rw [hC w hw, hSabs k hk] at e; exact absurd e (hnB k hk w hw)
    · rw [hSabs k hk, hSabs k' hk'] at e
      rw [hninj k hk k' hk' (mul_left_cancel₀ hT.ne' e)]
  · have hdis : Disjoint (C.erase z) ((range 6).image S) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hv'
      exact hSnew k (mem_range.1 hk) (mem_of_mem_erase hv)
    have hzS : z ∉ (range 6).image S := fun hz => by
      obtain ⟨k, hk, e⟩ := mem_image.1 hz
      exact hSnew k (mem_range.1 hk) (e ▸ h.root)
    have hcE : c ∈ C.erase z := mem_erase.2 ⟨hc.2.1, hc.1⟩
    have her : ((C ∪ (range 6).image S).erase z).val =
        c ::ₘ ((C.erase z).erase c).val + (Multiset.range 6).map S := by
      rw [erase_union_distrib, erase_eq_of_not_mem hzS, ← disjUnion_eq_union _ _ hdis]
      show (C.erase z).val + ((range 6).image S).val = _
      rw [image_val_of_injOn fun k hk k' hk' e =>
        hSinj k (mem_range.1 hk) k' (mem_range.1 hk') e, range_val, ← insert_val_of_not_mem
        (not_mem_erase c _), insert_erase hcE]
    have hold : ((C.erase z).erase c).val.map (fun v => |g v|) =
        ((C.erase z).erase c).val.map fun v => |g v - g (p v)| := by
      have := h.bal
      rw [← insert_erase hcE, insert_val_of_not_mem (not_mem_erase c _), Multiset.map_cons,
        Multiset.map_cons, hc.2.2, h.zero, sub_zero] at this
      exact (Multiset.cons_inj_right _).1 this
    have e1 : ((C.erase z).erase c).val.map (fun v => |g' v|) =
        ((C.erase z).erase c).val.map fun v => |g v| := Multiset.map_congr rfl fun v hv => by
      rw [hC v (mem_of_mem_erase (mem_of_mem_erase (mem_def.2 hv)))]
    have e2 : ((C.erase z).erase c).val.map (fun v => |g' v - g' (p' v)|) =
        ((C.erase z).erase c).val.map fun v => |g v - g (p v)| :=
      Multiset.map_congr rfl fun v hv => by
        obtain ⟨hvc, hv⟩ := mem_erase.1 (mem_def.2 hv)
        obtain ⟨hvz, hv⟩ := mem_erase.1 hv
        rw [hpold v hv hvc, hC v hv, hC _ (hin v hv hvz)]
    obtain ⟨p0, p1, p2, p3, p4, p5, pc⟩ := hp
    have s0 := hS 0 (by norm_num)
    have s1 := hS 1 (by norm_num)
    have s2 := hS 2 (by norm_num)
    have s3 := hS 3 (by norm_num)
    have s4 := hS 4 (by norm_num)
    have s5 := hS 5 (by norm_num)
    have gc := hC c hc.1
    -- the seven changed edge lengths
    have l0 : |g' (S 0) - g' (p' (S 0))| = |g' (S 1)| := by
      rw [p0, hC a ha.1, s0, s1, hA, n0, n1, ← abs_neg]; congr 1; ring
    have l1 : |g' (S 1) - g' (p' (S 1))| = |g' (S 2)| := by
      rw [p1, s0, s1, s2, n0, n1, n2]; congr 1; ring
    have l2 : |g' (S 2) - g' (p' (S 2))| = |g' (S 0)| := by
      rw [p2, s0, s1, s2, n0, n1, n2, ← abs_neg]; congr 1; ring
    have l3 : |g' (S 3) - g' (p' (S 3))| = |g' (S 3)| := by
      rw [p3, hC z h.root, h.zero, sub_zero]
    have l4 : |g' (S 4) - g' (p' (S 4))| = |g' (S 5)| := by
      rw [p4, s3, s4, s5, n3, n4, n5, ← abs_neg]; congr 1; ring
    have l5 : |g' (S 5) - g' (p' (S 5))| = |g' c| := by
      rw [p5, s4, s5, gc, hD, n4, n5]; congr 1; ring
    have lc : |g' c - g' (p' c)| = |g' (S 4)| := by
      rw [pc, s4, s5, gc, hD, n4, n5, ← abs_neg]; congr 1; ring
    rw [her]
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_map, Function.comp_apply,
      Multiset.range_succ, Multiset.range_zero, Multiset.map_zero, e1, e2, hold, l0, l1, l2, l3, l4,
      l5, lc]
    simp only [← Multiset.singleton_add]
    abel
  · intro k hk
    refine ⟨hS k hk ▸ dvd_mul_right _ _, ?_, ?_, ?_⟩
    · rw [hSabs k hk]
      have := mul_le_mul_of_nonneg_left (hnpos k hk).2.1 hT.le
      linarith only [this, hM1]
    · have u0 : (u : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hqu
      have y0 : (y : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hqy
      rw [hA] at hra
      rw [hD] at hrc
      push_cast at hra hrc
      rw [hS k hk]
      interval_cases k <;> simp only [n0, n1, n2, n3, n4, n5] <;> push_cast <;> simp only [u0, y0]
      · refine hq2 _ ?_; convert hra using 1; ring
      · refine hq2 _ ?_; convert hra using 1; ring
      · convert hq0 using 1; ring
      · convert hq0 using 1; ring
      · refine hq2 _ ?_; convert hqn _ hrc using 1; ring
      · refine hq2 _ ?_; convert hrc using 1; ring
    · rw [hSabs k hk]
      have h1 := (hnpos k hk).2.2
      have := mul_le_mul_of_nonneg_left (show M + 1 ≤ 2 * |n k| by omega) hL4.le
      linarith only [this, hM2]
  · have b1 := mul_le_mul_of_nonneg_left (show M + 1 ≤ u by omega) hL4.le
    have b2 := mul_le_mul_of_nonneg_left hu2 hL4.le
    have b3 := mul_le_mul_of_nonneg_left (show M + 1 ≤ y by omega) hL4.le
    have b4 := mul_le_mul_of_nonneg_left hy2 hL4.le
    rw [hS 2 (by norm_num), hS 3 (by norm_num), n2, n3]
    refine ⟨⟨-u, by ring⟩, ?_, ?_, ⟨y, by ring⟩, ?_, ?_⟩ <;>
      linarith only [b1, b2, b3, b4, hM1, hM2]

theorem SCons.sections {C C' : Finset V} {z : V} {p p' : V → V} {g : V → ℤ} (h : SCons C z p g)
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) {L : ℕ} (hL : 0 < L) {q : ℕ} (hq : 0 < q) (Dq : Finset (ZMod q)) (hq0 : 0 ∈ Dq)
    (hq2 : ∀ x, 2 * x ∈ Dq → x ∈ Dq) (hqn : ∀ x ∈ Dq, -x ∈ Dq) 
    (hdvd : ∀ v ∈ C, (4 * L : ℤ) ∣ g v) {r : ℕ} (a c : ℕ → V) (S : ℕ → ℕ → V)
    (hcol : ∀ i < r, (g (a i) : ZMod q) ∈ Dq ∧ (g (c i) : ZMod q) ∈ Dq)
    (ha : ∀ i < r, a i ∈ C ∧ a i ≠ z) (hc : ∀ i < r, c i ∈ C ∧ c i ≠ z ∧ p (c i) = z)
    (hcinj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hSnew : ∀ i < r, ∀ k < 6, S i k ∉ C)
    (hSinj : ∀ i < r, ∀ k < 6, ∀ i' < r, ∀ k' < 6, S i k = S i' k' → i = i' ∧ k = k')
    (hC' : ∀ v, v ∈ C' ↔ v ∈ C ∨ ∃ i < r, ∃ k < 6, v = S i k)
    (hp : ∀ i < r, p' (S i 0) = a i ∧ p' (S i 1) = S i 0 ∧ p' (S i 2) = S i 1 ∧ p' (S i 3) = z ∧
      p' (S i 4) = S i 3 ∧ p' (S i 5) = S i 4 ∧ p' (c i) = S i 5)
    (hpold : ∀ v ∈ C, (∀ i < r, v ≠ c i) → p' v = p v)
    (W : ℤ) (hW : (L : ℤ) * (1000 * (q * (C.card + 6 * r + 1))) ≤ W) (hb : ∀ v ∈ C, 4 * |g v| ≤ W) :
    ∃ g' : V → ℤ, SCons C' z p' g' ∧ (∀ v ∈ C, g' v = g v) ∧ (∀ v ∈ C', (2 * L : ℤ) ∣ g' v ∧ (v ∉ C → (g' v : ZMod q) ∈ Dq ∧ W ≤ 4 * |g' v|)) ∧
      (∀ v ∈ C', |g' v| ≤ 2 * W) ∧
      ∀ i < r, (4 * L : ℤ) ∣ g' (S i 2) ∧ -(2 * W) ≤ g' (S i 2) ∧ g' (S i 2) ≤ -W ∧
        (4 * L : ℤ) ∣ g' (S i 3) ∧ W ≤ g' (S i 3) ∧ g' (S i 3) ≤ 2 * W := by
  induction r generalizing C' p' with
  | zero =>
    have hCC : C' = C := by ext v; simp [hC']
    subst hCC
    refine ⟨g, ⟨h.root, h.zero, h.ne, h.inj, h.bal.trans (Multiset.map_congr rfl fun v hv => ?_)⟩,
      fun _ _ => rfl, fun v hv => ⟨(mul_dvd_mul_right (by norm_num) _).trans (hdvd v hv), fun h => absurd hv h⟩,
      fun v hv => ?_, by simp⟩
    · rw [hpold v (mem_of_mem_erase (mem_def.2 hv)) (by simp)]
    · have := hb v hv
      have := abs_nonneg (g v)
      linarith
  | succ r ih =>
    have hr : ∀ {i}, i < r → i < r + 1 := fun hi => Nat.lt_succ_of_lt hi
    have hrr : r < r + 1 := Nat.lt_succ_self r
    obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = C ∪ (range r ×ˢ range 6).image fun x => S x.1 x.2 := ⟨_, rfl⟩
    have hm₁ : ∀ v, v ∈ C₁ ↔ v ∈ C ∨ ∃ i < r, ∃ k < 6, v = S i k := fun v => by
      simp only [hC₁, mem_union, mem_image, mem_product, mem_range, Prod.exists]
      constructor
      · rintro (hv | ⟨i, k, ⟨hi, hk⟩, rfl⟩)
        exacts [Or.inl hv, Or.inr ⟨i, hi, k, hk, rfl⟩]
      · rintro (hv | ⟨i, hi, k, hk, rfl⟩)
        exacts [Or.inl hv, Or.inr ⟨i, k, ⟨hi, hk⟩, rfl⟩]
    have hcard : C₁.card ≤ C.card + 6 * r := by
      have h1 := card_union_le C ((range r ×ˢ range 6).image fun x => S x.1 x.2)
      have h2 : ((range r ×ˢ range 6).image fun x => S x.1 x.2).card ≤ r * 6 :=
        card_image_le.trans (by rw [card_product, card_range, card_range])
      rw [hC₁]; omega
    have hL0 : (0 : ℤ) ≤ L := by positivity
    obtain ⟨hcC, hcz, hpc⟩ := hc r hrr
    -- the last section is still missing: `c r` hangs from the root
    obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = Function.update p' (c r) z := ⟨_, rfl⟩
    have hpr : p₁ (c r) = z := by rw [hp₁, Function.update_self]
    have hpne : ∀ v, v ≠ c r → p₁ v = p' v := fun v hv => by rw [hp₁, Function.update_of_ne hv]
    have hSc : ∀ i < r, ∀ k < 6, p₁ (S i k) = p' (S i k) := fun i hi k hk =>
      hpne _ fun e => hSnew i (hr hi) k hk (e ▸ hcC)
    have hps : ∀ i < r, p₁ (S i 0) = a i ∧ p₁ (S i 1) = S i 0 ∧ p₁ (S i 2) = S i 1 ∧
        p₁ (S i 3) = z ∧ p₁ (S i 4) = S i 3 ∧ p₁ (S i 5) = S i 4 ∧ p₁ (c i) = S i 5 := fun i hi => by
      rw [hSc i hi 0 (by norm_num), hSc i hi 1 (by norm_num), hSc i hi 2 (by norm_num),
        hSc i hi 3 (by norm_num), hSc i hi 4 (by norm_num), hSc i hi 5 (by norm_num),
        hpne (c i) fun e => hi.ne (hcinj i (hr hi) r hrr e)]
      exact hp i (hr hi)
    have hpo : ∀ v ∈ C, (∀ i < r, v ≠ c i) → p₁ v = p v := fun v hv hvc => by
      by_cases e : v = c r
      · rw [e, hpr, hpc]
      · rw [hpne v e]
        exact hpold v hv fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (hvc i) fun h => h ▸ e
    obtain ⟨g₁, h₁, old₁, dvd₁, bd₁, sec₁⟩ := ih (C' := C₁) (p' := p₁) (fun i hi => hcol i (hr hi)) (fun i hi => ha i (hr hi))
      (fun i hi => hc i (hr hi)) (fun i hi j hj => hcinj i (hr hi) j (hr hj))
      (fun i hi => hSnew i (hr hi))
      (fun i hi k hk i' hi' => hSinj i (hr hi) k hk i' (hr hi')) hm₁ hps hpo
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by push_cast; linarith)
        (Int.natCast_nonneg q)) (by norm_num)) hL0).trans hW)
    have hin₁ : ∀ v ∈ C₁, v ≠ z → p₁ v ∈ C₁ := fun v hv hvz => by
      have hS₁ : ∀ i < r, ∀ k < 6, S i k ∈ C₁ := fun i hi k hk =>
        (hm₁ _).2 (Or.inr ⟨i, hi, k, hk, rfl⟩)
      rcases (hm₁ v).1 hv with hv | ⟨i, hi, k, hk, rfl⟩
      · by_cases e : ∃ i < r, v = c i
        · obtain ⟨i, hi, rfl⟩ := e
          rw [(hps i hi).2.2.2.2.2.2]; exact hS₁ i hi 5 (by norm_num)
        · push_neg at e
          rw [hpo v hv e]; exact (hm₁ _).2 (Or.inl (hin v hv hvz))
      · obtain ⟨q0, q1, q2, q3, q4, q5, -⟩ := hps i hi
        interval_cases k
        · rw [q0]; exact (hm₁ _).2 (Or.inl (ha i (hr hi)).1)
        · rw [q1]; exact hS₁ i hi 0 (by norm_num)
        · rw [q2]; exact hS₁ i hi 1 (by norm_num)
        · rw [q3]; exact h₁.root
        · rw [q4]; exact hS₁ i hi 3 (by norm_num)
        · rw [q5]; exact hS₁ i hi 4 (by norm_num)
    have haC := (ha r hrr).1
    obtain ⟨g₂, h₂, old₂, new₂, sec₂⟩ := h₁.graft (p' := p') (S := S r) hin₁ hL hq Dq hq0 hq2 hqn (W := W)
      ⟨(hm₁ _).2 (Or.inl haC), (ha r hrr).2⟩ ⟨(hm₁ _).2 (Or.inl hcC), hcz, hpr⟩
      (by rw [old₁ _ haC]; exact hdvd _ haC) (by rw [old₁ _ hcC]; exact hdvd _ hcC)
      (by rw [old₁ _ haC]; exact (hcol r hrr).1) (by rw [old₁ _ hcC]; exact (hcol r hrr).2)
      (fun k hk hv => by
        rcases (hm₁ _).1 hv with hv | ⟨i, hi, k', hk', e⟩
        · exact hSnew r hrr k hk hv
        · exact hi.ne' (hSinj r hrr k hk i (hr hi) k' hk' e).1)
      (fun k hk k' hk' e => (hSinj r hrr k hk r hrr k' hk' e).2) (hp r hrr)
      (fun v _ hvc => (hpne v hvc).symm)
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
        have : (C₁.card : ℤ) ≤ C.card + 6 * r := by exact_mod_cast hcard
        push_cast; linarith) (Int.natCast_nonneg q)) (by norm_num)) hL0).trans hW)
      (by rw [old₁ _ haC]; exact hb _ haC) (by rw [old₁ _ hcC]; exact hb _ hcC)
    have hCC : C₁ ∪ (range 6).image (S r) = C' := by
      ext v
      rw [mem_union, hm₁, hC']
      constructor
      · rintro ((hv | ⟨i, hi, hk⟩) | hv)
        · exact Or.inl hv
        · exact Or.inr ⟨i, hr hi, hk⟩
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
          exact Or.inr ⟨r, hrr, k, mem_range.1 hk, rfl⟩
      · rintro (hv | ⟨i, hi, k, hk, rfl⟩)
        · exact Or.inl (Or.inl hv)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact Or.inl (Or.inr ⟨i, hi, k, hk, rfl⟩)
          · exact Or.inr (mem_image.2 ⟨k, mem_range.2 hk, rfl⟩)
    have hsplit : ∀ v ∈ C', v ∈ C₁ ∨ ∃ k < 6, S r k = v := fun v hv => by
      rw [← hCC, mem_union, mem_image] at hv
      simpa only [mem_range] using hv
    refine ⟨g₂, hCC ▸ h₂, fun v hv => (old₂ v ((hm₁ v).2 (Or.inl hv))).trans (old₁ v hv),
      fun v hv => ?_, fun v hv => ?_, fun i hi => ?_⟩
    · rcases hsplit v hv with hv | ⟨k, hk, rfl⟩
      · rw [old₂ v hv]; exact dvd₁ v hv
      · exact ⟨(new₂ k hk).1, fun _ => (new₂ k hk).2.2⟩
    · rcases hsplit v hv with hv | ⟨k, hk, rfl⟩
      · rw [old₂ v hv]; exact bd₁ v hv
      · exact (new₂ k hk).2.1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [old₂ _ ((hm₁ _).2 (Or.inr ⟨i, hi, 2, by norm_num, rfl⟩)),
          old₂ _ ((hm₁ _).2 (Or.inr ⟨i, hi, 3, by norm_num, rfl⟩))]
        exact sec₁ i hi
      · exact sec₂

end LargeTrees.ManyLeaves

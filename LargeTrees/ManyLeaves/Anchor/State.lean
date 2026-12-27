import LargeTrees.ManyLeaves.Anchor.Fresh
import LargeTrees.ManyLeaves.FillAtZero

/-!
# Anchor, module 2: the labelling state

A state labels a set `Lb ∋ 0` of vertices of the rooted tree `par` and keeps pending pairs
`Q k = (H, t)` for `k ∈ act`: a length `H` still owed as a label and a label `t` still owed as a
length. Attached vertices (both ends labelled) satisfy

  attached labels + pending `H` = attached lengths + pending `t`     (as multisets).

Every label is a seed divided by `2^lv` (`lv ≤ h`), a vertex of level `lv > 0` being the unique half
child of its parent; seeds (level-0 labels and pending `H`) are pairwise `RF h`. This makes labels
injective (`Good.inj`). A finished state is a consistent labelling (`Good.consistent`).
`Good.extend` adds new vertices and changes pending pairs under a local balance condition.
-/

open Finset LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves.Anchor

structure St where
  Lb : Finset ℕ
  f : ℕ → ℤ
  lv : ℕ → ℕ
  Q : ℕ → ℤ × ℤ
  act : Finset ℕ

/-- Attached labelled vertices: both ends of the parent edge are labelled. -/
def St.att (par : ℕ → ℕ) (st : St) : Finset ℕ := st.Lb.filter fun v => v ≠ 0 ∧ par v ∈ st.Lb

structure Good (s : ℕ) (par : ℕ → ℕ) (h : ℕ) (st : St) : Prop where
  mem : ∀ v ∈ st.Lb, v < s
  root : 0 ∈ st.Lb
  f0 : st.f 0 = 0
  lv0 : st.lv 0 = 0
  pos : ∀ v ∈ st.Lb, v ≠ 0 → 0 < st.f v
  lvle : ∀ v ∈ st.Lb, st.lv v ≤ h
  half : ∀ v ∈ st.Lb, 0 < st.lv v →
    par v ∈ st.Lb ∧ par v ≠ 0 ∧ st.f (par v) = 2 * st.f v ∧ st.lv (par v) + 1 = st.lv v
  halfu : ∀ v ∈ st.Lb, ∀ w ∈ st.Lb, 0 < st.lv v → 0 < st.lv w → par v = par w → v = w
  rfv : ∀ v ∈ st.Lb, ∀ w ∈ st.Lb, v ≠ 0 → w ≠ 0 → st.lv v = 0 → st.lv w = 0 → v ≠ w →
    RF h (st.f v) (st.f w)
  rfq : ∀ k ∈ st.act, ∀ k' ∈ st.act, k ≠ k' → RF h (st.Q k).1 (st.Q k').1
  rfvq : ∀ v ∈ st.Lb, v ≠ 0 → st.lv v = 0 → ∀ k ∈ st.act, RF h (st.f v) (st.Q k).1
  bal : (st.att par).val.map st.f + st.act.val.map (fun k => (st.Q k).1) =
    (st.att par).val.map (fun v => |st.f v - st.f (par v)|) + st.act.val.map (fun k => (st.Q k).2)

variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ} {st : St}

theorem Good.seed (hg : Good s par h st) :
    ∀ k, ∀ v ∈ st.Lb, v ≠ 0 → st.lv v = k →
      par^[k] v ∈ st.Lb ∧ par^[k] v ≠ 0 ∧ st.lv (par^[k] v) = 0 ∧ st.f (par^[k] v) = 2 ^ k * st.f v
  | 0, v, hv, hv0, hk => ⟨hv, hv0, hk, by simp⟩
  | k + 1, v, hv, hv0, hk => by
    obtain ⟨hpv, hp0, hf, hl⟩ := hg.half v hv (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hg.seed k (par v) hpv hp0 (by omega)
    rw [Function.iterate_succ_apply]
    exact ⟨h1, h2, h3, by rw [h4, hf, pow_succ]; ring⟩

theorem Good.desc (hg : Good s par h st) :
    ∀ k, ∀ v ∈ st.Lb, ∀ w ∈ st.Lb, st.lv v = k → st.lv w = k → par^[k] v = par^[k] w → v = w
  | 0, v, _, w, _, _, _, he => he
  | k + 1, v, hv, w, hw, hkv, hkw, he => by
    obtain ⟨hpv, -, -, hlv⟩ := hg.half v hv (by omega)
    obtain ⟨hpw, -, -, hlw⟩ := hg.half w hw (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at he
    have := hg.desc k (par v) hpv (par w) hpw (by omega) (by omega) he
    exact hg.halfu v hv w hw (by omega) (by omega) this

/-- Labels are injective. -/
theorem Good.inj (hg : Good s par h st) {v w : ℕ} (hv : v ∈ st.Lb) (hw : w ∈ st.Lb)
    (he : st.f v = st.f w) : v = w := by
  by_cases hv0 : v = 0
  · subst hv0
    by_contra hne
    have := hg.pos w hw (Ne.symm hne)
    rw [← he, hg.f0] at this
    exact lt_irrefl _ this
  by_cases hw0 : w = 0
  · subst hw0
    have := hg.pos v hv hv0
    rw [he, hg.f0] at this
    exact absurd this (lt_irrefl _)
  obtain ⟨a1, a2, a3, a4⟩ := hg.seed _ v hv hv0 rfl
  obtain ⟨b1, b2, b3, b4⟩ := hg.seed _ w hw hw0 rfl
  have hpos := hg.pos v hv hv0
  -- the two seeds
  have key : par^[st.lv v] v = par^[st.lv w] w ∧ st.lv v = st.lv w := by
    rcases le_total (st.lv v) (st.lv w) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hrel : st.f (par^[st.lv w] w) = 2 ^ d * st.f (par^[st.lv v] v) := by
        rw [b4, a4, ← he, hd, pow_add]; ring
      by_cases hs : par^[st.lv v] v = par^[st.lv w] w
      · refine ⟨hs, ?_⟩
        rw [hs] at hrel
        have hp : 0 < st.f (par^[st.lv w] w) := hg.pos _ b1 b2
        have : (2 : ℤ) ^ d = 1 := by
          have := mul_right_cancel₀ hp.ne' (show 2 ^ d * st.f (par^[st.lv w] w) =
            1 * st.f (par^[st.lv w] w) by rw [← hrel]; ring)
          exact this
        have hd0 : d = 0 := by
          by_contra hd0
          have : (2 : ℤ) ≤ 2 ^ d := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        omega
      · exfalso
        have hrf := hg.rfv _ a1 _ b1 a2 b2 a3 b3 hs
        exact (hrf d (by have := hg.lvle w hw; omega)).2 hrel
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hrel : st.f (par^[st.lv v] v) = 2 ^ d * st.f (par^[st.lv w] w) := by
        rw [a4, b4, he, hd, pow_add]; ring
      by_cases hs : par^[st.lv v] v = par^[st.lv w] w
      · refine ⟨hs, ?_⟩
        rw [hs] at hrel
        have hp : 0 < st.f (par^[st.lv w] w) := hg.pos _ b1 b2
        have : (2 : ℤ) ^ d = 1 := by
          have := mul_right_cancel₀ hp.ne' (show 2 ^ d * st.f (par^[st.lv w] w) =
            1 * st.f (par^[st.lv w] w) by rw [← hrel]; ring)
          exact this
        have hd0 : d = 0 := by
          by_contra hd0
          have : (2 : ℤ) ≤ 2 ^ d := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        omega
      · exfalso
        have hrf := hg.rfv _ a1 _ b1 a2 b2 a3 b3 hs
        exact (hrf d (by have := hg.lvle v hv; omega)).1 hrel
  obtain ⟨hs, hl⟩ := key
  exact hg.desc (st.lv v) v hv w hw rfl hl.symm (by rw [hs, hl])

theorem len_toNat {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    len s(x.toNat, y.toNat) = |x - y|.toNat := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  simp only [Int.toNat_natCast, len, Sym2.lift_mk]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (by omega : (a : ℤ) - b ≤ 0), Nat.sub_eq_zero_of_le hab, zero_add,
      show -((a : ℤ) - b) = ((b - a : ℕ) : ℤ) by push_cast [Nat.cast_sub hab]; ring, Int.toNat_natCast]
  · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ a - b), Nat.sub_eq_zero_of_le hab, add_zero,
      show ((a : ℤ) - b) = ((a - b : ℕ) : ℤ) by push_cast [Nat.cast_sub hab]; ring, Int.toNat_natCast]

/-- A finished state is a consistent labelling. -/
theorem Good.consistent (hg : Good s par h st) (hpar : ∀ v, 1 ≤ v → v < s → par v < v)
    (hall : ∀ v < s, v ∈ st.Lb) (hact : st.act = ∅) :
    Consistent s par (fun v => (st.f v).toNat) := by
  have hnn : ∀ v ∈ st.Lb, 0 ≤ st.f v := fun v hv => by
    by_cases hv0 : v = 0
    · rw [hv0, hg.f0]
    · exact (hg.pos v hv hv0).le
  refine ⟨by simp [hg.f0], fun v hv w hw he => ?_, ?_⟩
  · have hv' := hall v (mem_range.1 hv)
    have hw' := hall w (mem_range.1 hw)
    refine hg.inj hv' hw' ?_
    have := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Int.toNat_of_nonneg (hnn v hv'), Int.toNat_of_nonneg (hnn w hw')] using this
  · have hatt : st.att par = Ico 1 s := by
      ext v
      simp only [St.att, mem_filter, mem_Ico]
      constructor
      · rintro ⟨hv, hv0, -⟩
        exact ⟨by omega, hg.mem v hv⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hall v h2, by omega, hall _ (by have := hpar v h1 h2; omega)⟩
    have hb := hg.bal
    rw [hact, hatt] at hb
    simp only [Finset.empty_val, Multiset.map_zero, add_zero] at hb
    have := congrArg (Multiset.map Int.toNat) hb
    rw [Multiset.map_map, Multiset.map_map] at this
    refine this.trans (Multiset.map_congr rfl fun v hv => ?_)
    have hv' : v ∈ Ico 1 s := hv
    rw [mem_Ico] at hv'
    simp only [Function.comp_apply]
    rw [len_toNat (hnn v (hall v hv'.2)) (hnn _ (hall _ (by have := hpar v hv'.1 hv'.2; omega)))]

end LargeTrees.ManyLeaves.Anchor

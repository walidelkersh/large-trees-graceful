import LargeTrees.BoundedSkeleton.MergeSeeds
import LargeTrees.BoundedSkeleton.TwoBands

/-!
# Returning paths (Younso, `fixed.tex`, "Returning paths")

State at a cut `F` with `b` open paths: path `k < b` runs from `(S k, F - k - 1)` to
`(!S k, F - 2b + k)` using cross links only; with the material `OV, OX` set aside (reserved indices,
reserved sums, disposed paths) the paths use exactly both sides of `[0, F)` and the sums `[0, 2F)`
except the open sums `2F - 2k - 1`, `k < b` (`Cut`).

Operations: `Cut.grow` (`b → b + 1`, new path one on rungs `F, F + 2b + 1`, all ends advanced by
`2b + 1`), `Cut.step` (reserved index `F`, reserved sums `2F, 2F + l`, all ends advanced by
`l = 2b + 1`), `Cut.dispose` (path one set aside, the others advanced by `l = 2b + 1`, reserved sum
`2F' - l`). The reading was replayed by computer.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-! ### Progressions -/

/-- `a, a + d, …, a + (n-1) d`. -/
def prog (a d : ℤ) (n : ℕ) : Multiset ℤ := (range n).map fun k : ℕ => a + d * k

theorem map_prog {f : ℕ → ℤ} {a d : ℤ} {n : ℕ} (h : ∀ k < n, f k = a + d * k) :
    (range n).map f = prog a d n :=
  map_congr rfl fun k hk => h k (mem_range.1 hk)

theorem map_prog_rev {f : ℕ → ℤ} {a d : ℤ} {n : ℕ} (h : ∀ k < n, f k = a + d * ((n - 1 - k : ℕ) : ℤ)) :
    (range n).map f = prog a d n := by
  rw [show (range n).map f = (range n).map (fun j => (fun i : ℕ => a + d * i) (n - 1 - j)) from
    map_congr rfl fun k hk => h k (mem_range.1 hk)]
  exact map_range_rev n (fun i : ℕ => a + d * i)

theorem sum_single {α : Type*} (f : ℕ → α) :
    ∀ n, ∑ k ∈ Finset.range n, ({f k} : Multiset α) = (range n).map f
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_single f n, Multiset.range_succ, Multiset.map_cons, add_comm,
      singleton_add]

/-! ### Rungs -/

/-- The rung at index `i`: both sides. -/
def rung (i : ℤ) : Multiset BV := {(false, i)} + {(true, i)}

theorem rung_eq (i : ℤ) : rung i = bands i (i + 1) := by
  unfold rung bands
  rw [Ico_one]
  rfl

theorem side_pair (s : Bool) (i : ℤ) : ({(s, i)} : Multiset BV) + {(!s, i)} = rung i := by
  cases s
  · rfl
  · exact add_comm _ _

theorem side_pair' (s : Bool) (i : ℤ) : ({(!s, i)} : Multiset BV) + {(s, i)} = rung i := by
  rw [add_comm, side_pair]

theorem bands_add_gen {a b b' c : ℤ} (h1 : a ≤ b) (h2 : b' ≤ c) (hb : b = b') :
    bands a b + bands b' c = bands a c := by
  subst hb
  exact bands_add h1 h2

theorem bands_congr {a a' b b' : ℤ} (ha : a = a') (hb : b = b') : bands a b = bands a' b' := by
  rw [ha, hb]

theorem sum_rung (a : ℤ) : ∀ n : ℕ, ∑ k ∈ Finset.range n, rung (a + k) = bands a (a + n)
  | 0 => by simp [bands]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_rung a n, rung_eq,
      bands_add_gen (by omega) (by omega) rfl]
    exact bands_congr rfl (by push_cast; ring)

theorem sum_rung_rev (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, rung (a + ((n - 1 - k : ℕ) : ℤ)) = bands a (a + n) := by
  rw [Finset.sum_range_reflect (fun k => rung (a + (k : ℤ))) n]
  exact sum_rung a n

/-! ### Advancing both ends -/

theorem lk_ns (s : Bool) (x y : ℤ) : lk (s, x) (!s, y) = {x + y} := by cases s <;> rfl
theorem lk_sn (s : Bool) (x y : ℤ) : lk (!s, x) (s, y) = {x + y} := by cases s <;> rfl
theorem ld_ns (s : Bool) (x y : ℤ) : ld (s, x) (!s, y) = 0 := by cases s <;> rfl
theorem ld_sn (s : Bool) (x y : ℤ) : ld (!s, x) (s, y) = 0 := by cases s <;> rfl

theorem PD.cast {p : List BV} {a a' b b' : BV} {M M' : Multiset BV} {X X' D D' : Multiset ℤ}
    (h : PD p a b M X D) (ha : a = a') (hb : b = b') (hM : M = M') (hX : X = X') (hD : D = D') :
    PD p a' b' M' X' D' := by
  subst ha hb hM hX hD
  exact h

/-- Both ends of a path from `(s, u)` to `(t, v)` advanced by `d`: new rungs at `u + d`, `v + d`. -/
def advL (d : ℤ) (s : Bool) (u : ℤ) (t : Bool) (v : ℤ) (p : List BV) : List BV :=
  [(s, u + d), (!s, u + d)] ++ p ++ [(!t, v + d), (t, v + d)]

theorem PD.adv {p : List BV} {s t : Bool} {u v : ℤ} {M : Multiset BV} {X D : Multiset ℤ}
    (h : PD p (s, u) (t, v) M X D) (d : ℤ) :
    PD (advL d s u t v p) (s, u + d) (t, v + d) (rung (u + d) + M + rung (v + d))
      ({2 * u + 2 * d} + {2 * u + d} + X + {2 * v + d} + {2 * v + 2 * d}) D := by
  have J := ((((PD.single (s, u + d)).join (PD.single (!s, u + d))).join h).join
    (PD.single (!t, v + d))).join (PD.single (t, v + d))
  have e : advL d s u t v p = [(s, u + d)] ++ [(!s, u + d)] ++ p ++ [(!t, v + d)] ++ [(t, v + d)] := by
    simp [advL]
  rw [e]
  refine J.cast rfl rfl ?_ ?_ ?_
  · rw [← side_pair s, ← side_pair' t]
    abel
  · rw [lk_ns, lk_sn, lk_ns, lk_sn]
    rw [show u + d + (u + d) = 2 * u + 2 * d by ring, show u + d + u = 2 * u + d by ring,
      show v + (v + d) = 2 * v + d by ring, show v + d + (v + d) = 2 * v + 2 * d by ring]
    abel
  · rw [ld_ns, ld_sn, ld_ns, ld_sn]
    abel

/-! ### Counting progressions -/

theorem count_prog2 (a x : ℤ) (n : ℕ) :
    count x (prog a 2 n) = if a ≤ x ∧ x < a + 2 * n ∧ (x - a) % 2 = 0 then 1 else 0 := by
  have hnd : (prog a 2 n).Nodup := (nodup_range n).map fun i j (h : a + 2 * (i : ℤ) = a + 2 * j) => by omega
  rw [count_eq_of_nodup hnd]
  simp only [prog, mem_map, mem_range]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; obtain ⟨k, hk, hx⟩ := h1; exact h2 (by omega)
  · exfalso; exact h1 ⟨((x - a) / 2).toNat, by omega, by omega⟩
  · rfl

theorem count_Ico (a b x : ℤ) : count x (Finset.Ico a b).val = if a ≤ x ∧ x < b then 1 else 0 := by
  rw [count_eq_of_nodup (Finset.nodup _)]
  simp only [Finset.mem_val, Finset.mem_Ico]

theorem Ico_split {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (Finset.Ico a c).val = (Finset.Ico a b).val + (Finset.Ico b c).val :=
  (Ico_add_gen h1 h2 rfl).symm

/-- Identities among progressions of step two, intervals and singletons (other terms are atoms). -/
macro "count_tac" : tactic =>
  `(tactic| (ext x; simp only [count_add, count_prog2, count_Ico, count_singleton, count_zero]; split_ifs <;> omega))

/-! ### Advancing all ends at a cut -/

theorem card_rung (i : ℤ) : card (rung i) = 2 := by simp [rung]

theorem advAll {b : ℕ} {F : ℤ} (d : ℤ) {s : ℕ → Bool} {p : ℕ → List BV} {M : ℕ → Multiset BV}
    {X : ℕ → Multiset ℤ}
    (h : ∀ r < b, PD (p r) (s r, F - 1 - r) (!s r, F - 2 * b + r) (M r) (X r) 0) :
    ∃ (p' : ℕ → List BV) (M' : ℕ → Multiset BV) (X' : ℕ → Multiset ℤ),
      (∀ r < b, PD (p' r) (s r, F + d - 1 - r) (!s r, F + d - 2 * b + r) (M' r) (X' r) 0) ∧
      (∀ r, card (M' r) = card (M r) + 4) ∧
      ∑ r ∈ Finset.range b, M' r = ∑ r ∈ Finset.range b, M r + bands (F + d - 2 * b) (F + d) ∧
      ∑ r ∈ Finset.range b, X' r = ∑ r ∈ Finset.range b, X r +
        prog (2 * (F + d - 2 * b)) 2 (2 * b) + prog (2 * F + d - 4 * b) 2 (2 * b) := by
  refine ⟨fun r => advL d (s r) (F - 1 - r) (!s r) (F - 2 * b + r) (p r),
    fun r => rung (F - 1 - r + d) + M r + rung (F - 2 * b + r + d),
    fun r => {2 * (F - 1 - r) + 2 * d} + {2 * (F - 1 - r) + d} + X r +
      {2 * (F - 2 * b + r) + d} + {2 * (F - 2 * b + r) + 2 * d},
    fun r hr => ((h r hr).adv d).cast (by congr 1; ring) (by congr 1; ring) rfl rfl rfl,
    fun r => by simp only [card_add, card_rung]; omega, ?_, ?_⟩
  · have e1 : ∑ r ∈ Finset.range b, rung (F - 1 - r + d) = bands (F + d - b) (F + d) := by
      refine (Finset.sum_congr rfl fun r hr => ?_).trans
        ((sum_rung_rev (F + d - b) b).trans (bands_congr rfl (by ring)))
      have hr' := Finset.mem_range.1 hr
      have e : ((b - 1 - r : ℕ) : ℤ) = b - 1 - r := by omega
      rw [e]; congr 1; ring
    have e2 : ∑ r ∈ Finset.range b, rung (F - 2 * b + r + d) = bands (F + d - 2 * b) (F + d - b) :=
      (Finset.sum_congr rfl fun r _ => by congr 1; ring).trans
        ((sum_rung (F + d - 2 * b) b).trans (bands_congr rfl (by ring)))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2,
      ← bands_add (show F + d - 2 * b ≤ F + d - b by omega) (show F + d - b ≤ F + d by omega)]
    abel
  · have m1 : (range b).map (fun r : ℕ => 2 * (F - 1 - r) + 2 * d) = prog (2 * (F + d - b)) 2 b :=
      map_prog_rev fun k hk => by
        have e : ((b - 1 - k : ℕ) : ℤ) = b - 1 - k := by omega
        rw [e]; ring
    have m2 : (range b).map (fun r : ℕ => 2 * (F - 1 - r) + d) = prog (2 * F + d - 2 * b) 2 b :=
      map_prog_rev fun k hk => by
        have e : ((b - 1 - k : ℕ) : ℤ) = b - 1 - k := by omega
        rw [e]; ring
    have m3 : (range b).map (fun r : ℕ => 2 * (F - 2 * b + r) + d) = prog (2 * F + d - 4 * b) 2 b :=
      map_prog fun k _ => by ring
    have m4 : (range b).map (fun r : ℕ => 2 * (F - 2 * b + r) + 2 * d) =
        prog (2 * (F + d - 2 * b)) 2 b :=
      map_prog fun k _ => by ring
    simp only [Finset.sum_add_distrib, sum_single]
    rw [m1, m2, m3, m4]
    count_tac

/-! ### Cuts -/

/-- At cut `F` with `b` open paths: path `r` runs from `(s r, F - 1 - r)` to `(!s r, F - 2b + r)`
and has `c r` vertices; with `MS, XS` set aside, both bands on `[0, F)` are used and the sums
`[0, 2F)` except the open sums `2F - 2b + 1, …, 2F - 1`. -/
def Cut (F : ℤ) (b : ℕ) (s : ℕ → Bool) (c : ℕ → ℕ) (MS : Multiset BV) (XS : Multiset ℤ) : Prop :=
  2 * (b : ℤ) ≤ F ∧ ∃ (p : ℕ → List BV) (M : ℕ → Multiset BV) (X : ℕ → Multiset ℤ),
    (∀ r < b, PD (p r) (s r, F - 1 - r) (!s r, F - 2 * b + r) (M r) (X r) 0) ∧
    (∀ r < b, card (M r) = c r) ∧
    ∑ r ∈ Finset.range b, M r + MS = bands 0 F ∧
    ∑ r ∈ Finset.range b, X r + XS + prog (2 * F - 2 * b + 1) 2 b = (Finset.Ico 0 (2 * F)).val

theorem cut_zero (s : ℕ → Bool) (c : ℕ → ℕ) : Cut 0 0 s c 0 0 :=
  ⟨le_refl _, fun _ => [], fun _ => 0, fun _ => 0, fun r hr => absurd hr (Nat.not_lt_zero r),
    fun r hr => absurd hr (Nat.not_lt_zero r), by simp [bands], by simp [prog]⟩

theorem Cut.congr {F F' : ℤ} {b : ℕ} {s s' : ℕ → Bool} {c c' : ℕ → ℕ} {MS MS' : Multiset BV}
    {XS XS' : Multiset ℤ} (h : Cut F b s c MS XS) (hF : F = F') (hs : s = s') (hc : c = c')
    (hM : MS = MS') (hX : XS = XS') : Cut F' b s' c' MS' XS' := by
  subst hF hs hc hM hX
  exact h

def cons0 {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | r + 1 => f r

@[simp] theorem cons0_zero {α : Type*} (x : α) (f : ℕ → α) : cons0 x f 0 = x := rfl
@[simp] theorem cons0_succ {α : Type*} (x : α) (f : ℕ → α) (r : ℕ) : cons0 x f (r + 1) = f r := rfl

/-- A step at stride `l = 2b + 1`: reserved index `F`, reserved sums `2F`, `2F + l`. -/
theorem Cut.step {F : ℤ} {b : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV} {XS : Multiset ℤ}
    (h : Cut F b s c MS XS) :
    Cut (F + (2 * b + 1)) b s (fun r => c r + 4) (MS + rung F)
      (XS + {2 * F} + {2 * F + (2 * b + 1)}) := by
  obtain ⟨hF, p, M, X, hp, hc, hM, hX⟩ := h
  obtain ⟨p', M', X', hp', hc', hM', hX'⟩ := advAll (2 * b + 1) hp
  refine ⟨by omega, p', M', X', hp', fun r hr => by rw [hc', hc r hr], ?_, ?_⟩
  · rw [hM', rung_eq]
    calc _ = (∑ r ∈ Finset.range b, M r + MS) + bands F (F + 1) +
          bands (F + (2 * b + 1) - 2 * b) (F + (2 * b + 1)) := by abel
      _ = _ := by
        rw [hM, bands_add (by omega) (by omega), bands_add_gen (by omega) (by omega) (by ring)]
  · rw [hX', Ico_split (show (0 : ℤ) ≤ 2 * F by omega)
      (show 2 * F ≤ 2 * (F + (2 * b + 1)) by omega), ← hX]
    count_tac

set_option maxHeartbeats 1000000 in
/-- Growing from `b` to `b + 1` paths: `2b + 2` rungs, the first and last make the new path `0`,
starting on side `σ`. -/
theorem Cut.grow {F : ℤ} {b : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV} {XS : Multiset ℤ}
    (σ : Bool) (h : Cut F b s c MS XS) :
    Cut (F + (2 * b + 2)) (b + 1) (cons0 σ s) (cons0 4 fun r => c r + 4) MS XS := by
  obtain ⟨hF, p, M, X, hp, hc, hM, hX⟩ := h
  obtain ⟨p', M', X', hp', hc', hM', hX'⟩ := advAll (2 * b + 1) hp
  have P0 := (((PD.single (σ, F + (2 * b + 1))).join (PD.single (!σ, F + (2 * b + 1)))).join
    (PD.single (σ, F))).join (PD.single (!σ, F))
  refine ⟨by push_cast; omega,
    cons0 ([(σ, F + (2 * b + 1))] ++ [(!σ, F + (2 * b + 1))] ++ [(σ, F)] ++ [(!σ, F)]) p',
    cons0 (rung (F + (2 * b + 1)) + rung F) M',
    cons0 ({F + (2 * b + 1) + (F + (2 * b + 1))} + {F + (2 * b + 1) + F} + {F + F}) X',
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases r with
    | zero =>
      refine P0.cast (by congr 1; push_cast; ring) (by congr 1; push_cast; ring) ?_ ?_ ?_
      · rw [cons0_zero, ← side_pair σ (F + (2 * b + 1)), ← side_pair σ F]; abel
      · simp only [lk_ns, lk_sn, add_zero, zero_add, cons0_zero]
      · simp only [ld_ns, ld_sn, add_zero]
    | succ r =>
      exact (hp' r (by omega)).cast (by congr 1; push_cast; ring) (by congr 1; push_cast; ring)
        rfl rfl rfl
  · intro r hr
    cases r with
    | zero => simp only [cons0_zero, card_add, card_rung]
    | succ r => simp only [cons0_succ]; rw [hc', hc r (by omega)]
  · rw [Finset.sum_range_succ']
    simp only [cons0_succ, cons0_zero]
    rw [hM', rung_eq, rung_eq]
    calc _ = (∑ r ∈ Finset.range b, M r + MS) + bands F (F + 1) +
          bands (F + (2 * b + 1) - 2 * b) (F + (2 * b + 1)) +
          bands (F + (2 * b + 1)) (F + (2 * b + 1) + 1) := by abel
      _ = _ := by
        rw [hM, bands_add (by omega) (by omega), bands_add_gen (by omega) (by omega) (by ring),
          bands_add_gen (by omega) (by omega) rfl]
        exact bands_congr rfl (by ring)
  · rw [Finset.sum_range_succ']
    simp only [cons0_succ, cons0_zero]
    rw [hX', Ico_split (show (0 : ℤ) ≤ 2 * F by omega)
      (show 2 * F ≤ 2 * (F + (2 * b + 2)) by omega), ← hX]
    count_tac

/-- Setting path `0` aside: stride `l = 2b + 1`, new cut `G = F + 2b`; the path ends at `G - l`,
`G - 2l`; reserved sum `2G - l`. -/
theorem Cut.dispose {F : ℤ} {b : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV}
    {XS : Multiset ℤ} (h : Cut F (b + 1) s c MS XS) :
    ∃ q MQ XQ, PD q (s 0, F - 1) (!s 0, F - 2 * b - 2) MQ XQ 0 ∧ card MQ = c 0 ∧
      Cut (F + 2 * b) b (fun r => s (r + 1)) (fun r => c (r + 1) + 4) (MS + MQ)
        (XS + XQ + {2 * F + 2 * b - 1}) := by
  obtain ⟨hF, p, M, X, hp, hc, hM, hX⟩ := h
  have hp1 : ∀ r < b, PD (p (r + 1)) (s (r + 1), F - 1 - 1 - r) (!s (r + 1), F - 1 - 2 * b + r)
      (M (r + 1)) (X (r + 1)) 0 := fun r hr =>
    (hp (r + 1) (by omega)).cast (by congr 1; push_cast; ring) (by congr 1; push_cast; ring)
      rfl rfl rfl
  obtain ⟨p', M', X', hp', hc', hM', hX'⟩ := advAll (2 * b + 1) hp1
  rw [Finset.sum_range_succ'] at hM hX
  refine ⟨p 0, M 0, X 0,
    (hp 0 (by omega)).cast (by congr 1; push_cast; ring) (by congr 1; push_cast; ring) rfl rfl rfl,
    hc 0 (by omega), by push_cast at hF; omega, p', M', X',
    fun r hr => (hp' r hr).cast (by congr 1; ring) (by congr 1; ring) rfl rfl rfl,
    fun r hr => by rw [hc', hc (r + 1) (by omega)], ?_, ?_⟩
  · rw [hM']
    calc _ = (∑ r ∈ Finset.range b, M (r + 1) + M 0 + MS) +
          bands (F - 1 + (2 * b + 1) - 2 * b) (F - 1 + (2 * b + 1)) := by abel
      _ = _ := by
        rw [hM, bands_add_gen (by push_cast at hF; omega) (by omega) (by ring)]
        exact bands_congr rfl (by ring)
  · push_cast at hF hX
    rw [hX', Ico_split (show (0 : ℤ) ≤ 2 * F by omega)
      (show 2 * F ≤ 2 * (F + 2 * b) by omega), ← hX]
    count_tac

/-! ### Layers -/

/-- The reserved rungs of a layer: `G, G + l, …, G + (w-1) l`. -/
def lat (G l : ℤ) (w : ℕ) : Multiset BV := ∑ k ∈ Finset.range w, rung (G + l * k)

/-- The reserved sums of a layer: `2(G + lk)` and `2(G + lk) + l`. -/
def latS (G l : ℤ) (w : ℕ) : Multiset ℤ :=
  ∑ k ∈ Finset.range w, ({2 * (G + l * k)} + {2 * (G + l * k) + l})

theorem Cut.layer {F : ℤ} {b : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV}
    {XS : Multiset ℤ} (h : Cut F b s c MS XS) : ∀ w : ℕ,
    Cut (F + (2 * b + 1) * w) b s (fun r => c r + 4 * w) (MS + lat F (2 * b + 1) w)
      (XS + latS F (2 * b + 1) w)
  | 0 => h.congr (by simp) rfl (by funext r; simp) (by simp [lat]) (by simp [latS])
  | w + 1 => (h.layer w).step.congr (by push_cast; ring) rfl
      (by funext r; show c r + 4 * w + 4 = c r + 4 * (w + 1); ring)
      (by simp only [lat, Finset.sum_range_succ]; abel)
      (by simp only [latS, Finset.sum_range_succ]; abel)

/-- The initial cut `b(b+1)` with `b` paths, path `r` of `4(r+1)` vertices, sides as prescribed. -/
theorem cut_init : ∀ (b : ℕ) (side : ℕ → Bool),
    Cut ((b : ℤ) * (b + 1)) b side (fun r => 4 * (r + 1)) 0 0
  | 0, side => (cut_zero side (fun r => 4 * (r + 1))).congr (by simp) rfl rfl rfl rfl
  | b + 1, side => ((cut_init b fun r => side (r + 1)).grow (side 0)).congr (by push_cast; ring)
      (by funext r; cases r <;> rfl)
      (by
        funext r
        cases r with
        | zero => rfl
        | succ r => show 4 * (r + 1) + 4 = 4 * (r + 1 + 1); ring)
      rfl rfl

theorem Cut.final {F : ℤ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV} {XS : Multiset ℤ}
    (h : Cut F 0 s c MS XS) : MS = bands 0 F ∧ XS = (Finset.Ico 0 (2 * F)).val := by
  obtain ⟨_, _, _, _, _, _, hM, hX⟩ := h
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, prog, Multiset.range_zero,
    Multiset.map_zero, add_zero] at hM hX
  exact ⟨hM, hX⟩

/-- Stride of layer `j` (of `0, …, a`). -/
def str (a j : ℕ) : ℤ := 2 * ((a - j : ℕ) : ℤ) + 1

/-- Origin of layer `j`: after the initial cut `a(a+1)`, each layer `j + 1` follows `w j` steps of
layer `j` and the interlayer advance `str (j+1) - 1`. -/
def org (a : ℕ) (w : ℕ → ℕ) : ℕ → ℤ
  | 0 => (a : ℤ) * (a + 1)
  | j + 1 => org a w j + str a j * w j + str a (j + 1) - 1

theorem returns_from (a : ℕ) (w : ℕ → ℕ) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h₀ : Cut (org a w 0 + str a 0 * w 0) a s c₀ (lat (org a w 0) (str a 0) (w 0))
      (latS (org a w 0) (str a 0) (w 0))) :
    ∀ j ≤ a, ∃ (Q : ℕ → List BV) (MQ : ℕ → Multiset BV) (XQ : ℕ → Multiset ℤ),
    (∀ i < j, PD (Q i) (s i, org a w (i + 1) - str a (i + 1))
      (!s i, org a w (i + 1) - 2 * str a (i + 1)) (MQ i) (XQ i) 0 ∧
      card (MQ i) = c₀ i + 4 * i + 4 * ∑ k ∈ Finset.range i, w (k + 1)) ∧
    Cut (org a w j + str a j * w j) (a - j) (fun r => s (r + j))
      (fun r => c₀ (r + j) + 4 * j + 4 * ∑ k ∈ Finset.range j, w (k + 1))
      (∑ i ∈ Finset.range j, MQ i + ∑ i ∈ Finset.range (j + 1), lat (org a w i) (str a i) (w i))
      (∑ i ∈ Finset.range j, (XQ i + {2 * org a w (i + 1) - str a (i + 1)}) +
        ∑ i ∈ Finset.range (j + 1), latS (org a w i) (str a i) (w i))
  | 0, _ => ⟨fun _ => [], fun _ => 0, fun _ => 0, fun i hi => absurd hi (by omega),
      h₀.congr rfl (by funext r; simp) (by funext r; simp) (by simp) (by simp)⟩
  | j + 1, hj => by
    obtain ⟨Q, MQ, XQ, hQ, hC⟩ := returns_from a w h₀ j (by omega)
    rw [show a - j = a - (j + 1) + 1 by omega] at hC
    obtain ⟨q, MQ0, XQ0, hq, hcq, hC'⟩ := hC.dispose
    have hs : str a (j + 1) = 2 * ((a - (j + 1) : ℕ) : ℤ) + 1 := rfl
    have ho : org a w (j + 1) = org a w j + str a j * w j + 2 * ((a - (j + 1) : ℕ) : ℤ) := by
      simp only [org, hs]; ring
    refine ⟨fun i => if i = j then q else Q i,
      fun i => if i = j then MQ0 else MQ i, fun i => if i = j then XQ0 else XQ i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = j
      · subst h
        simp only [if_pos rfl]
        refine ⟨hq.cast (by rw [zero_add]; congr 1; rw [ho, hs]; ring)
          (by rw [zero_add]; congr 1; rw [ho, hs]; ring) rfl rfl rfl, ?_⟩
        simpa using hcq
      · simp only [if_neg h]
        exact hQ i (by omega)
    · have e1 : ∀ i ∈ Finset.range j, (if i = j then MQ0 else MQ i) = MQ i :=
        fun i hi => if_neg (by simp at hi; omega)
      have e2 : ∀ i ∈ Finset.range j, (if i = j then XQ0 else XQ i) +
          {2 * org a w (i + 1) - str a (i + 1)} = XQ i + {2 * org a w (i + 1) - str a (i + 1)} :=
        fun i hi => by rw [if_neg (by simp at hi; omega)]
      refine (hC'.layer (w (j + 1))).congr (by rw [ho, hs])
        (by funext r; show s (r + 1 + j) = s (r + (j + 1)); rw [show r + 1 + j = r + (j + 1) by omega])
        (by
          funext r
          show c₀ (r + 1 + j) + 4 * j + 4 * ∑ k ∈ Finset.range j, w (k + 1) + 4 + 4 * w (j + 1) =
            c₀ (r + (j + 1)) + 4 * (j + 1) + 4 * ∑ k ∈ Finset.range (j + 1), w (k + 1)
          rw [Finset.sum_range_succ, show r + 1 + j = r + (j + 1) by omega]
          ring) ?_ ?_
      · rw [Finset.sum_range_succ (fun i => if i = j then MQ0 else MQ i) j,
          Finset.sum_range_succ (fun i => lat (org a w i) (str a i) (w i)) (j + 1)]
        simp only [eq_self_iff_true, if_true]
        rw [Finset.sum_congr rfl e1, ← ho, ← hs]
        abel
      · rw [Finset.sum_range_succ (fun i => (if i = j then XQ0 else XQ i) +
            {2 * org a w (i + 1) - str a (i + 1)}) j,
          Finset.sum_range_succ (fun i => latS (org a w i) (str a i) (w i)) (j + 1)]
        simp only [eq_self_iff_true, if_true]
        rw [Finset.sum_congr rfl e2, ← ho, ← hs,
          show 2 * (org a w j + str a j * w j) + 2 * ((a - (j + 1) : ℕ) : ℤ) - 1 =
            2 * org a w (j + 1) - str a (j + 1) by rw [ho, hs]; ring]
        abel

/-- **F.6, returning paths.** Layers `j = 0, …, a` of strides `str a j` and widths `w j`, from any
layer-zero cut (with or without switches): the paths set aside before layers `1, …, a` (from side
`s i` at `G - l` to the other side at `G - 2l`, with their vertex counts), the reserved rungs and the
reserved sums (`2G - l` for the paths, `2(G + lk)`, `2(G + lk) + l` for the steps) use both bands on
`[0, W)` and the sums `[0, 2W)` exactly. -/
theorem returns (a : ℕ) (w : ℕ → ℕ) {s : ℕ → Bool} {c₀ : ℕ → ℕ}
    (h₀ : Cut (org a w 0 + str a 0 * w 0) a s c₀ (lat (org a w 0) (str a 0) (w 0))
      (latS (org a w 0) (str a 0) (w 0))) :
    ∃ (Q : ℕ → List BV) (MQ : ℕ → Multiset BV) (XQ : ℕ → Multiset ℤ),
    (∀ i < a, PD (Q i) (s i, org a w (i + 1) - str a (i + 1))
      (!s i, org a w (i + 1) - 2 * str a (i + 1)) (MQ i) (XQ i) 0 ∧
      card (MQ i) = c₀ i + 4 * i + 4 * ∑ k ∈ Finset.range i, w (k + 1)) ∧
    ∑ i ∈ Finset.range a, MQ i + ∑ i ∈ Finset.range (a + 1), lat (org a w i) (str a i) (w i) =
      bands 0 (org a w a + w a) ∧
    ∑ i ∈ Finset.range a, (XQ i + {2 * org a w (i + 1) - str a (i + 1)}) +
      ∑ i ∈ Finset.range (a + 1), latS (org a w i) (str a i) (w i) =
      (Finset.Ico 0 (2 * (org a w a + w a))).val := by
  obtain ⟨Q, MQ, XQ, hQ, hC⟩ := returns_from a w h₀ a le_rfl
  have hs : str a a = 1 := by simp [str]
  rw [Nat.sub_self, hs, one_mul] at hC
  exact ⟨Q, MQ, XQ, hQ, hC.final⟩

end LargeTrees.BoundedSkeleton

import LargeTrees.BoundedSkeleton.AlphaLabellings

/-!
# Paths on two bands (Younso, `fixed.tex`, "A local path operation")

Write `U_i, V_i` for ranks `i, N - i`. A vertex of the two bands is a side (`false` = `U`, `true` = `V`)
and an index. A link between opposite sides spends the index sum `i + j` (its length is `N - i - j`);
a link on one side has length `|i - j|`. A path is a list of vertices; `xs p` is the multiset of the
index sums of its cross links and `ds p` the multiset of the differences of its same-side links.

`band_exists`: both sides of an index interval `[lo, hi)` form one alternating path from any entry
`(s, ent)` to `(!s, lo + hi - 1 - ent)`, using exactly the sums `2 lo, …, 2 hi - 2` (an even endpoint
order, `BoundedSkeleton/EndpointOrders.lean`).
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-- A vertex of the two bands: side (`false` = `U`, `true` = `V`) and index. -/
abbrev BV := Bool × ℤ

/-- Contribution of a link to the cross sums. -/
def lk (a b : BV) : Multiset ℤ := if a.1 = b.1 then 0 else {a.2 + b.2}

/-- Contribution of a link to the same-side differences. -/
def ld (a b : BV) : Multiset ℤ := if a.1 = b.1 then {|a.2 - b.2|} else 0

/-- Index sums of the cross links of a path. -/
def xs : List BV → Multiset ℤ
  | a :: b :: l => lk a b + xs (b :: l)
  | _ => 0

/-- Index differences of the same-side links of a path. -/
def ds : List BV → Multiset ℤ
  | a :: b :: l => ld a b + ds (b :: l)
  | _ => 0

@[simp] theorem xs_nil : xs [] = 0 := rfl
@[simp] theorem xs_single (a : BV) : xs [a] = 0 := rfl
theorem xs_cc (a b : BV) (l : List BV) : xs (a :: b :: l) = lk a b + xs (b :: l) := rfl
@[simp] theorem ds_nil : ds [] = 0 := rfl
@[simp] theorem ds_single (a : BV) : ds [a] = 0 := rfl
theorem ds_cc (a b : BV) (l : List BV) : ds (a :: b :: l) = ld a b + ds (b :: l) := rfl

theorem lk_comm (a b : BV) : lk a b = lk b a := by
  unfold lk
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), add_comm]

theorem ld_comm (a b : BV) : ld a b = ld b a := by
  unfold ld
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem xs_append (p : List BV) (a b : BV) (q : List BV) :
    xs (p ++ a :: b :: q) = xs (p ++ [a]) + lk a b + xs (b :: q) := by
  induction p with
  | nil => simp [xs_cc]
  | cons c p ih =>
    cases p with
    | nil => simp [xs_cc, add_assoc]
    | cons d p =>
      simp only [List.cons_append] at ih ⊢
      rw [xs_cc, ih, xs_cc]
      abel

theorem ds_append (p : List BV) (a b : BV) (q : List BV) :
    ds (p ++ a :: b :: q) = ds (p ++ [a]) + ld a b + ds (b :: q) := by
  induction p with
  | nil => simp [ds_cc]
  | cons c p ih =>
    cases p with
    | nil => simp [ds_cc, add_assoc]
    | cons d p =>
      simp only [List.cons_append] at ih ⊢
      rw [ds_cc, ih, ds_cc]
      abel

theorem xs_reverse : ∀ p : List BV, xs p.reverse = xs p
  | [] => rfl
  | [_] => rfl
  | a :: b :: p => by
    have h1 : (a :: b :: p).reverse = p.reverse ++ b :: a :: [] := by simp
    have h2 : p.reverse ++ [b] = (b :: p).reverse := by simp
    rw [h1, xs_append, h2, xs_reverse (b :: p), xs_single, add_zero, xs_cc, lk_comm, add_comm]

theorem ds_reverse : ∀ p : List BV, ds p.reverse = ds p
  | [] => rfl
  | [_] => rfl
  | a :: b :: p => by
    have h1 : (a :: b :: p).reverse = p.reverse ++ b :: a :: [] := by simp
    have h2 : p.reverse ++ [b] = (b :: p).reverse := by simp
    rw [h1, ds_append, h2, ds_reverse (b :: p), ds_single, add_zero, ds_cc, ld_comm, add_comm]

/-- Cross sums of an alternating path given by a function. -/
theorem xs_map_range (g : ℕ → BV) (hg : ∀ k, (g k).1 ≠ (g (k + 1)).1) :
    ∀ n, xs ((List.range (n + 1)).map g) = (range n).map fun k => (g k).2 + (g (k + 1)).2
  | 0 => by simp [List.range_succ]
  | n + 1 => by
    have h : (List.range (n + 1 + 1)).map g = (List.range n).map g ++ g n :: g (n + 1) :: [] := by
      simp [List.range_succ]
    have h2 : (List.range n).map g ++ [g n] = (List.range (n + 1)).map g := by
      simp [List.range_succ]
    rw [h, xs_append, h2, xs_map_range g hg n, xs_single, add_zero, lk, if_neg (hg n),
      Multiset.range_succ, Multiset.map_cons, ← singleton_add, add_comm]

theorem ds_map_range (g : ℕ → BV) (hg : ∀ k, (g k).1 ≠ (g (k + 1)).1) :
    ∀ n, ds ((List.range (n + 1)).map g) = 0
  | 0 => by simp [List.range_succ]
  | n + 1 => by
    have h : (List.range (n + 1 + 1)).map g = (List.range n).map g ++ g n :: g (n + 1) :: [] := by
      simp [List.range_succ]
    have h2 : (List.range n).map g ++ [g n] = (List.range (n + 1)).map g := by
      simp [List.range_succ]
    rw [h, ds_append, h2, ds_map_range g hg n, ds_single, add_zero, ld, if_neg (hg n), add_zero]

theorem PermOn.map_range {f : ℕ → ℕ} {n : ℕ} (h : PermOn f n) : (range n).map f = range n :=
  map_range_self (fun _ hx => h.1 hx) (fun _ hx _ hy hxy => h.2 hx hy hxy)

/-- An integer interval as a translated range. -/
theorem Ico_val (lo : ℤ) (m : ℕ) :
    (Finset.Ico lo (lo + m)).val = (range m).map fun j : ℕ => lo + (j : ℤ) := by
  refine (Nodup.ext (Finset.nodup _) ((nodup_range m).map (f := fun j : ℕ => lo + (j : ℤ))
    fun a b h => by simpa using h)).2
    fun z => ?_
  simp only [Finset.mem_val, Finset.mem_Ico, mem_map, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have := Int.toNat_of_nonneg (show 0 ≤ z - lo by omega)
    exact ⟨(z - lo).toNat, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

/-- Even and odd positions. -/
theorem range_two_mul (b : ℕ) :
    range (2 * b) = (range b).map (fun j => 2 * j) + (range b).map (fun j => 2 * j + 1) := by
  refine (Nodup.ext (nodup_range _) (nodup_add.2 ⟨(nodup_range b).map fun a c h => by omega,
    (nodup_range b).map fun a c h => by omega, ?_⟩)).2 fun k => ?_
  · refine disjoint_left.2 fun h1 h2 => ?_
    obtain ⟨j, -, rfl⟩ := mem_map.1 h1
    obtain ⟨j', -, h⟩ := mem_map.1 h2
    omega
  · simp only [mem_add, mem_map, mem_range]
    constructor
    · intro hk
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, by omega, rfl⟩
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega

/-- **Band order.** Both sides of `[lo, hi)` as one alternating path from `(s, ent)` to
`(!s, lo + hi - 1 - ent)`, with cross sums exactly `2 lo, …, 2 hi - 2`. -/
theorem band_exists (s : Bool) {lo hi ent : ℤ} (h1 : lo ≤ ent) (h2 : ent < hi) :
    ∃ p : List BV, (∃ p', p = (s, ent) :: p') ∧ (∃ p', p = p' ++ [(!s, lo + hi - 1 - ent)]) ∧
      (p : Multiset BV) = (Finset.Ico lo hi).val.map (fun i => (s, i)) +
        (Finset.Ico lo hi).val.map (fun i => (!s, i)) ∧
      xs p = (Finset.Ico (2 * lo) (2 * hi - 1)).val ∧ ds p = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, hi = lo + b := ⟨(hi - lo).toNat, by
    have := Int.toNat_of_nonneg (show 0 ≤ hi - lo by omega); omega⟩
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, ent = lo + e := ⟨(ent - lo).toNat, by
    have := Int.toNat_of_nonneg (show 0 ≤ ent - lo by omega); omega⟩
  have heb : e < b := by omega
  obtain ⟨v, hv⟩ := exists_isEO b 0 e (by norm_num) (by omega) (by simp)
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hstop : v (2 * c + 1) = c - e := by
    have := hv.stop; simp only [add_zero] at this
    rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega, show c + 1 - 1 - e = c - e by omega] at this
    exact this
  set g : ℕ → BV := fun k => (if k % 2 = 0 then s else !s, lo + (v k : ℤ)) with hgdef
  have hg : ∀ k, (g k).1 ≠ (g (k + 1)).1 := by
    intro k
    by_cases h : k % 2 = 0
    · have h' : ¬ (k + 1) % 2 = 0 := by omega
      simp [g, h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [g, h, h']
  refine ⟨(List.range (2 * c + 1 + 1)).map g, ⟨((List.range (2 * c + 1)).map Nat.succ).map g, ?_⟩,
    ⟨(List.range (2 * c + 1)).map g, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [g, hv.start]
  · rw [List.range_succ, List.map_append, List.map_singleton]
    congr 2
    simp only [g, hstop]
    have h' : ¬ (2 * c + 1) % 2 = 0 := by omega
    rw [if_neg h']
    congr 1
    push_cast [Nat.cast_sub (show e ≤ c by omega)]
    ring
  · rw [show 2 * c + 1 + 1 = 2 * (c + 1) by ring]
    show Multiset.map g (range (2 * (c + 1))) = _
    rw [range_two_mul, Multiset.map_add, map_map, map_map, Ico_val, map_map, map_map]
    have he : (range (c + 1)).map (fun j => v (2 * j)) = range (c + 1) := by
      have := hv.evens; simp only [add_zero] at this; exact this.map_range
    have ho : (range (c + 1)).map (fun j => v (2 * j + 1)) = range (c + 1) := hv.odds.map_range
    congr 1
    · conv_rhs => rw [← he, map_map]
      refine map_congr rfl fun j _ => ?_
      simp [g]
    · conv_rhs => rw [← ho, map_map]
      refine map_congr rfl fun j _ => ?_
      have h' : ¬ (2 * j + 1) % 2 = 0 := by omega
      simp [g, h']
  · rw [xs_map_range g hg]
    have hs : (range (2 * c + 1)).map (fun k => v k + v (k + 1)) = range (2 * c + 1) := by
      have := hv.sums; simp only [add_zero] at this
      rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at this
      exact this.map_range
    rw [show 2 * (lo + ((c + 1 : ℕ) : ℤ)) - 1 = 2 * lo + ((2 * c + 1 : ℕ) : ℤ) by push_cast; ring,
      Ico_val]
    conv_rhs => rw [← hs, map_map]
    refine map_congr rfl fun k _ => ?_
    simp only [g, Function.comp_apply]
    push_cast
    ring
  · exact ds_map_range g hg _

/-! ### Interval arithmetic and path data -/

/-- Both sides of `[lo, hi)`. -/
def bands (lo hi : ℤ) : Multiset BV :=
  (Finset.Ico lo hi).val.map (fun i => (false, i)) + (Finset.Ico lo hi).val.map (fun i => (true, i))

theorem Ico_add_gen {a b b' c : ℤ} (h1 : a ≤ b) (h2 : b' ≤ c) (hb : b = b') :
    (Finset.Ico a b).val + (Finset.Ico b' c).val = (Finset.Ico a c).val := by
  subst hb
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2,
    ← Finset.disjUnion_eq_union _ _ (Finset.Ico_disjoint_Ico_consecutive a b c)]
  rfl

theorem Ico_one (b : ℤ) : (Finset.Ico b (b + 1)).val = {b} := by
  rw [show Finset.Ico b (b + 1) = {b} by
    ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; constructor <;> intro h <;> omega]
  rfl

theorem Ico_snoc_gen {a b c : ℤ} (h : a ≤ b) (hc : c = b) :
    (Finset.Ico a b).val + {c} = (Finset.Ico a (b + 1)).val := by
  subst hc
  rw [← Ico_one, Ico_add_gen h (by omega) rfl]

theorem Ico_congr_gen {a b c : ℤ} (h : b = c) : (Finset.Ico a b).val = (Finset.Ico a c).val := by
  rw [h]

theorem bands_add {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) : bands a b + bands b c = bands a c := by
  unfold bands
  rw [← Ico_add_gen h1 h2 rfl, Multiset.map_add, Multiset.map_add]
  abel

theorem lk_ft (u v : ℤ) : lk (false, u) (true, v) = {u + v} := rfl
theorem lk_tf (u v : ℤ) : lk (true, u) (false, v) = {u + v} := rfl
theorem lk_ff (u v : ℤ) : lk (false, u) (false, v) = 0 := rfl
theorem ld_ft (u v : ℤ) : ld (false, u) (true, v) = 0 := rfl
theorem ld_tf (u v : ℤ) : ld (true, u) (false, v) = 0 := rfl
theorem ld_ff (u v : ℤ) : ld (false, u) (false, v) = {|u - v|} := rfl

/-- A path from `a` to `b` with vertex multiset `M`, cross sums `X`, same-side differences `D`. -/
structure PD (p : List BV) (a b : BV) (M : Multiset BV) (X D : Multiset ℤ) : Prop where
  head : ∃ p', p = a :: p'
  last : ∃ p', p = p' ++ [b]
  verts : (p : Multiset BV) = M
  sums : xs p = X
  diffs : ds p = D

theorem PD.single (a : BV) : PD [a] a a {a} 0 0 := ⟨⟨[], rfl⟩, ⟨[], rfl⟩, rfl, rfl, rfl⟩

theorem PD.join {p q : List BV} {a b c d : BV} {M M' : Multiset BV} {X X' D D' : Multiset ℤ}
    (h : PD p a b M X D) (h' : PD q c d M' X' D') :
    PD (p ++ q) a d (M + M') (X + lk b c + X') (D + ld b c + D') where
  head := by obtain ⟨p', rfl⟩ := h.head; exact ⟨p' ++ q, rfl⟩
  last := by obtain ⟨q', rfl⟩ := h'.last; exact ⟨p ++ q', by simp⟩
  verts := by rw [← Multiset.coe_add, h.verts, h'.verts]
  sums := by
    obtain ⟨p', hp⟩ := h.last
    obtain ⟨q', hq⟩ := h'.head
    rw [← h.sums, ← h'.sums, hp, hq, List.append_assoc, List.singleton_append, xs_append]
  diffs := by
    obtain ⟨p', hp⟩ := h.last
    obtain ⟨q', hq⟩ := h'.head
    rw [← h.diffs, ← h'.diffs, hp, hq, List.append_assoc, List.singleton_append, ds_append]

theorem PD.reverse {p : List BV} {a b : BV} {M : Multiset BV} {X D : Multiset ℤ}
    (h : PD p a b M X D) : PD p.reverse b a M X D where
  head := by obtain ⟨p', rfl⟩ := h.last; exact ⟨p'.reverse, by simp⟩
  last := by obtain ⟨p', rfl⟩ := h.head; exact ⟨p'.reverse, by simp⟩
  verts := by rw [Multiset.coe_reverse, h.verts]
  sums := by rw [xs_reverse, h.sums]
  diffs := by rw [ds_reverse, h.diffs]

/-- `band_exists` as path data. -/
theorem band_PD (s : Bool) {lo hi ent : ℤ} (h1 : lo ≤ ent) (h2 : ent < hi) :
    ∃ p, PD p (s, ent) (!s, lo + hi - 1 - ent) (bands lo hi)
      (Finset.Ico (2 * lo) (2 * hi - 1)).val 0 := by
  obtain ⟨p, hh, hl, hv, hx, hd⟩ := band_exists s h1 h2
  refine ⟨p, hh, hl, ?_, hx, hd⟩
  rw [hv, bands]
  cases s
  · simp
  · simp only [Bool.not_true]
    exact add_comm _ _

end LargeTrees.BoundedSkeleton

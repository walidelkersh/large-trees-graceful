import LargeTrees.BoundedSkeleton.AlphaLabellings

/-!
# Seeds (Younso, `alpha_tail_merge.tex`, "Statement" and "Operations")

A seed for a core `C` (a finite vertex set of a fixed target graph `T`) at a root `r ∈ C` is an alpha
labelling of `T[C]` plus a tail path of `t ≥ 1` new vertices at `r`. The core is labelled by
`f : V → ℕ`, the tail by `ρ : ℕ → ℕ` with `ρ 0 = f r` and tail vertices `ρ 1, …, ρ t` (tip `ρ t`).

Operations (AT.3): complement, inversion, and extension of the tail at a low tip by an alpha path
(block join with the path as outer tree), giving the even and odd appends and the inverted even append.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset
open scoped Classical

section Seeds

variable {V : Type*} (T : SimpleGraph V)

/-- Edges of `T` inside `C`. -/
noncomputable def inner (C : Finset V) : Finset (Sym2 V) := C.sym2.filter (· ∈ T.edgeSet)

/-- Labels of a core with tail. -/
def seedL (C : Finset V) (f : V → ℕ) (t : ℕ) (ρ : ℕ → ℕ) : Multiset ℕ :=
  C.val.map f + (range t).map fun k => ρ (k + 1)

/-- Labelled edges of a core with tail. -/
noncomputable def seedE (C : Finset V) (f : V → ℕ) (t : ℕ) (ρ : ℕ → ℕ) : Multiset (Sym2 ℕ) :=
  (inner T C).val.map (Sym2.map f) + pathE (t + 1) ρ

/-- A seed of order `n` and cut `a`. -/
structure Seed (C : Finset V) (r : V) (f : V → ℕ) (t : ℕ) (ρ : ℕ → ℕ) (n a : ℕ) : Prop where
  root : r ∈ C
  base : ρ 0 = f r
  tail_pos : 1 ≤ t
  alpha : IsAlpha (seedL C f t ρ) (seedE T C f t ρ) n a

variable {T}

theorem seedL_comp (C : Finset V) (f : V → ℕ) (t : ℕ) (ρ g : ℕ → ℕ) :
    seedL C (g ∘ f) t (g ∘ ρ) = (seedL C f t ρ).map g := by
  simp only [seedL, Multiset.map_add, map_map]; rfl

theorem pathE_comp (N : ℕ) (ρ g : ℕ → ℕ) : pathE N (g ∘ ρ) = (pathE N ρ).map (Sym2.map g) := by
  simp only [pathE, map_map]
  exact map_congr rfl fun k _ => (Sym2.map_pair_eq g _ _).symm

theorem seedE_comp (C : Finset V) (f : V → ℕ) (t : ℕ) (ρ g : ℕ → ℕ) :
    seedE T C (g ∘ f) t (g ∘ ρ) = (seedE T C f t ρ).map (Sym2.map g) := by
  rw [seedE, seedE, Multiset.map_add, map_map, pathE_comp]
  congr 1
  exact map_congr rfl fun e _ => by simp [Sym2.map_map]

theorem mem_inner {C : Finset V} {x y : V} : s(x, y) ∈ inner T C ↔ x ∈ C ∧ y ∈ C ∧ T.Adj x y := by
  simp [inner, Finset.mk_mem_sym2_iff, and_assoc]

/-- A seed depends on `f` only on the core. -/
theorem Seed.congr_f {C : Finset V} {r : V} {f f' : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (h : ∀ v ∈ C, f' v = f v) : Seed T C r f' t ρ n a where
  root := S.root
  base := by rw [S.base, h r S.root]
  tail_pos := S.tail_pos
  alpha := by
    have hL : seedL C f' t ρ = seedL C f t ρ := by
      rw [seedL, seedL, map_congr rfl fun v hv => h v hv]
    have hE : seedE T C f' t ρ = seedE T C f t ρ := by
      rw [seedE, seedE]
      congr 1
      refine map_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hx, hy, -⟩ := mem_inner.1 (by simpa using he)
        rw [Sym2.map_pair_eq, Sym2.map_pair_eq, h x hx, h y hy]
    rw [hL, hE]; exact S.alpha

theorem Seed.f_lt {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) {v : V} (hv : v ∈ C) : f v < n := by
  have : f v ∈ seedL C f t ρ := mem_add.2 (Or.inl (mem_map_of_mem f hv))
  rw [S.alpha.labels] at this; exact mem_range.1 this

theorem Seed.ρ_lt {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) {k : ℕ} (hk : k ≤ t) : ρ k < n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [S.base]; exact S.f_lt S.root
  · have : ρ (k - 1 + 1) ∈ seedL C f t ρ :=
      mem_add.2 (Or.inr (mem_map.2 ⟨k - 1, mem_range.2 (by omega), rfl⟩))
    rw [S.alpha.labels, show k - 1 + 1 = k by omega] at this
    exact mem_range.1 this

/-! ### Complement and inversion -/

theorem Seed.complement {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) : Seed T C r (compl n ∘ f) t (compl n ∘ ρ) n (n - a) where
  root := S.root
  base := by simp only [Function.comp, S.base]
  tail_pos := S.tail_pos
  alpha := by rw [seedL_comp, seedE_comp]; exact S.alpha.complement

theorem Seed.invert {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) : Seed T C r (inv n a ∘ f) t (inv n a ∘ ρ) n a where
  root := S.root
  base := by simp only [Function.comp, S.base]
  tail_pos := S.tail_pos
  alpha := by rw [seedL_comp, seedE_comp]; exact S.alpha.invert

/-! ### Extending the tail by an alpha path -/

/-- Tail `ρ` (positions `0..t`) followed by the path `P` relabelled by `g`. -/
def tcat (t : ℕ) (ρ g P : ℕ → ℕ) (k : ℕ) : ℕ := if k ≤ t then ρ k else g (P (k - t - 1))

theorem tcat_le {t : ℕ} {ρ g P : ℕ → ℕ} {k : ℕ} (hk : k ≤ t) : tcat t ρ g P k = ρ k := if_pos hk

theorem tcat_gt {t : ℕ} {ρ g P : ℕ → ℕ} (j : ℕ) : tcat t ρ g P (t + 1 + j) = g (P j) := by
  rw [tcat, if_neg (by omega), show t + 1 + j - t - 1 = j by omega]

theorem tcat_succ {t : ℕ} {ρ g P : ℕ → ℕ} : tcat t ρ g P (t + 1) = g (P 0) := by
  rw [tcat, if_neg (by omega), show t + 1 - t - 1 = 0 by omega]

theorem seedL_tcat (C : Finset V) (f : V → ℕ) (t N : ℕ) (ρ g P : ℕ → ℕ) :
    seedL C f (t + N) (tcat t ρ g P) = seedL C f t ρ + (pathV N P).map g := by
  simp only [seedL, pathV, range_add, Multiset.map_add, map_map, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · exact map_congr rfl fun k hk => tcat_le (by rw [mem_range] at hk; omega)
  · refine map_congr rfl fun j _ => ?_
    show tcat t ρ g P (t + j + 1) = g (P j)
    rw [show t + j + 1 = t + 1 + j by omega, tcat_gt]

theorem pathE_tcat (t N : ℕ) (ρ g P : ℕ → ℕ) (hN : 1 ≤ N) :
    pathE (t + N + 1) (tcat t ρ g P) =
      pathE (t + 1) ρ + (s(ρ t, g (P 0)) ::ₘ (pathE N P).map (Sym2.map g)) := by
  have h1 : t + N + 1 - 1 = t + (1 + (N - 1)) := by omega
  unfold pathE
  rw [h1, Nat.add_sub_cancel, range_add, range_add]
  simp only [Multiset.map_add, map_map]
  rw [show range 1 = {0} from rfl, map_singleton, singleton_add]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· ::ₘ ·) ?_ ?_)
  · refine map_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    show s(tcat t ρ g P k, tcat t ρ g P (k + 1)) = s(ρ k, ρ (k + 1))
    rw [tcat_le (by omega), tcat_le (by omega)]
  · show s(tcat t ρ g P (t + 0), tcat t ρ g P (t + 0 + 1)) = s(ρ t, g (P 0))
    rw [Nat.add_zero, tcat_le le_rfl, tcat_succ]
  · refine map_congr rfl fun j _ => ?_
    show s(tcat t ρ g P (t + (1 + j)), tcat t ρ g P (t + (1 + j) + 1)) =
      Sym2.map g s(P j, P (j + 1))
    rw [show t + (1 + j) = t + 1 + j by omega, show t + 1 + j + 1 = t + 1 + (j + 1) by omega,
      tcat_gt, tcat_gt, Sym2.map_pair_eq]
/-- **Extension.** Block join of a seed (inner, low tip of rank `ρ t`) into an alpha path `P`
(outer, order `N`, cut `c`, first rank `c + ρ t`): the path becomes part of the tail. -/
theorem Seed.extend {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) {N c : ℕ} {P : ℕ → ℕ}
    (hP : IsAlpha (pathV N P) (pathE N P) N c) (hN : 1 ≤ N) (hy : ρ t < a)
    (hP0 : P 0 = c + ρ t) (hc : c + ρ t < N) :
    Seed T C r ((· + c) ∘ f) (t + N) (tcat t ((· + c) ∘ ρ) (raise c n) P) (n + N) (c + a) where
  root := S.root
  base := by rw [tcat_le (Nat.zero_le _)]; simp only [Function.comp, S.base]
  tail_pos := by have := S.tail_pos; omega
  alpha := by
    have h := S.alpha.blockJoin hP hy hc
    have hr : raise c n (P 0) = c + ρ t + n := by rw [hP0, raise, if_neg (by omega)]
    have hE : seedE T C ((· + c) ∘ f) (t + N) (tcat t ((· + c) ∘ ρ) (raise c n) P) =
        s(ρ t + c, c + ρ t + n) ::ₘ ((seedE T C f t ρ).map (Sym2.map (· + c)) +
          (pathE N P).map (Sym2.map (raise c n))) := by
      rw [← seedE_comp]
      simp only [seedE]
      rw [pathE_tcat _ _ _ _ _ hN, hr]
      simp only [Function.comp, Multiset.add_cons, add_assoc]
    rw [seedL_tcat, seedL_comp, hE]
    exact h
/-- **Even append** (AT.3): at a low tip of rank `y < v`, append `2v` path vertices.
Old ranks shift by `v`; the new tip is low at rank `y`. -/
theorem Seed.appendEven {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) {v : ℕ} (hv : ρ t < v) :
    ∃ ρ', Seed T C r ((· + v) ∘ f) (t + 2 * v) ρ' (n + 2 * v) (v + a) ∧
      ρ' (t + 2 * v) = ρ t ∧ ∀ k ≤ t, ρ' k = ρ k + v := by
  obtain ⟨w, hw⟩ := exists_isEO v 0 (ρ t) (by norm_num) (by omega) (by omega)
  have hA := hw.isAlpha (by norm_num)
  simp only [add_zero] at hA
  refine ⟨_, S.extend hA (by omega) hy ?_ (by omega), ?_, fun k hk => tcat_le hk⟩
  · rw [hw.rank_first]
  · rw [show t + 2 * v = t + 1 + (2 * v - 1) by omega, tcat_gt]
    have := hw.rank_last (by norm_num) (by omega)
    rw [if_pos rfl] at this
    simp only [add_zero] at this
    rw [this, raise, if_pos hv]

/-- **Odd append** (AT.3): at a low tip of rank `y` with `2y < v`, append `2v + 1` path vertices.
The new tip is high, at rank `2v - y + n` (offset `v + n - a - y` from the new cut `v + a`). -/
theorem Seed.appendOdd {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) {v : ℕ} (hv : 2 * ρ t < v) :
    ∃ ρ', Seed T C r ((· + v) ∘ f) (t + (2 * v + 1)) ρ' (n + (2 * v + 1)) (v + a) ∧
      ρ' (t + (2 * v + 1)) = 2 * v - ρ t + n ∧ ∀ k ≤ t, ρ' k = ρ k + v := by
  obtain ⟨w, hw⟩ := exists_isEO v 1 (ρ t) le_rfl (by omega) (by omega)
  have hA := hw.isAlpha le_rfl
  refine ⟨_, S.extend hA (by omega) hy ?_ (by omega), ?_, fun k hk => tcat_le hk⟩
  · rw [hw.rank_first]
  · rw [show t + (2 * v + 1) = t + 1 + (2 * v + 1 - 1) by omega, tcat_gt]
    have := hw.rank_last le_rfl (by omega)
    rw [if_neg one_ne_zero] at this
    rw [this, raise, if_neg (by omega)]

/-- **Inverted even append** (AT.3): for `v ≥ n`, invert, append `2v` at the inverted tip, invert.
Old low ranks are unchanged, old high ranks rise by `2v` (offsets from the cut by `v`), and the low
tip moves from `y` to `y + v`. -/
theorem Seed.invertAppendEven {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ}
    (S : Seed T C r f t ρ n a) (hy : ρ t < a) {v : ℕ} (hv : n ≤ v) :
    ∃ ρ', Seed T C r (fun z => if f z < a then f z else f z + 2 * v) (t + 2 * v) ρ'
        (n + 2 * v) (v + a) ∧
      ρ' (t + 2 * v) = ρ t + v ∧
      ∀ k ≤ t, ρ' k = if ρ k < a then ρ k else ρ k + 2 * v := by
  have ha := S.alpha.cut_le
  have S1 := S.invert
  have hy1 : (inv n a ∘ ρ) t < a := by simp only [Function.comp, inv, if_pos hy]; omega
  obtain ⟨ρ₂, S2, h2t, h2k⟩ := S1.appendEven hy1 (v := v) (lt_of_lt_of_le hy1 (ha.trans hv))
  have S3 := S2.invert
  refine ⟨_, S3.congr_f fun z hz => ?_, ?_, fun k hk => ?_⟩
  · have := S.f_lt hz
    simp only [Function.comp, inv]
    split_ifs <;> omega
  · simp only [Function.comp, h2t, inv]
    split_ifs <;> omega
  · have := S.ρ_lt hk
    simp only [Function.comp, h2k k hk, inv]
    split_ifs <;> omega

end Seeds

end LargeTrees.BoundedSkeleton

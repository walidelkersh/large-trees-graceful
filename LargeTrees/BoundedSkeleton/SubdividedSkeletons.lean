import LargeTrees.BoundedSkeleton.MergeSeeds

/-!
# Subdivided skeletons and piece seeds (Younso, `fixed.tex`, "Starting tree", first part)

A skeleton is a parent array: edge `i` joins skeleton vertex `i + 1` to `π i ≤ i`.
Chain `i` has `ℓ i ≥ 1` edges. Vertices are pairs: `(i, j)`, `1 ≤ j ≤ ℓ i`, is position `j` on chain
`i`, and `(i, ℓ i)` is skeleton vertex `i + 1`; skeleton vertex `0` is `(0, 0)`.
`subG π ℓ X` is the subdivision restricted to the chains in `X`.
The piece of chain `i` (its interior and far endpoint) is a path; with a one-vertex tail it gets an
alpha labelling from the zigzag endpoint order.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset
open scoped Classical

/-- Skeleton vertex `v` as a pair. -/
def skel (ℓ : ℕ → ℕ) (v : ℕ) : ℕ × ℕ := if v = 0 then (0, 0) else (v - 1, ℓ (v - 1))

/-- One direction of the chain edges: inside chain `i`, and the link from `π i` to `(i, 1)`. -/
def chainRel (π ℓ : ℕ → ℕ) (X : ℕ → Prop) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 ∧ X x.1 ∧ 1 ≤ x.2 ∧ x.2 + 1 = y.2 ∧ y.2 ≤ ℓ x.1) ∨
    (X y.1 ∧ y.2 = 1 ∧ 1 ≤ ℓ y.1 ∧ x = skel ℓ (π y.1))

/-- The subdivided skeleton on the chains in `X`. -/
def subG (π ℓ : ℕ → ℕ) (X : ℕ → Prop) : SimpleGraph (ℕ × ℕ) := SimpleGraph.fromRel (chainRel π ℓ X)

/-- The piece of chain `i`: positions `1, …, ℓ i`. -/
def piece (ℓ : ℕ → ℕ) (i : ℕ) : Finset (ℕ × ℕ) := (Finset.range (ℓ i)).image fun j => (i, j + 1)

theorem mem_piece {ℓ : ℕ → ℕ} {i : ℕ} {x : ℕ × ℕ} : x ∈ piece ℓ i ↔ x.1 = i ∧ 1 ≤ x.2 ∧ x.2 ≤ ℓ i := by
  simp only [piece, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨x.2 - 1, by omega, by ext <;> simp [h1]; omega⟩

theorem skel_ne_of_pos {ℓ π : ℕ → ℕ} (hπ : ∀ i, π i ≤ i) {i j : ℕ} (hj : 1 ≤ j)
    (h : skel ℓ (π i) = (i, j)) : False := by
  unfold skel at h
  split_ifs at h with h0
  · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h; have := hπ i; omega

/-! ### Cutting the inner edges between two cores -/

section Cut

variable {V : Type*} {T : SimpleGraph V}

/-- If `uw` is the only target edge between disjoint cores `C` and `P`, the inner edges of the union
are those of `C`, those of `P`, and `uw`. -/
theorem inner_disjUnion {C P : Finset V} (hd : Disjoint C P) {u w : V} (hu : u ∈ C) (hw : w ∈ P)
    (hadj : T.Adj u w) (honly : ∀ x ∈ C, ∀ y ∈ P, T.Adj x y → x = u ∧ y = w) :
    (inner T (C.disjUnion P hd)).val = s(u, w) ::ₘ ((inner T C).val + (inner T P).val) := by
  have hwC : w ∉ C := Finset.disjoint_right.1 hd hw
  have huP : u ∉ P := Finset.disjoint_left.1 hd hu
  refine (Nodup.ext (Finset.nodup _) ?_).2 fun e => ?_
  · refine nodup_cons.2 ⟨?_, nodup_add.2 ⟨Finset.nodup _, Finset.nodup _, ?_⟩⟩
    · simp only [mem_add, Finset.mem_val, mem_inner, not_or]
      exact ⟨fun h => hwC h.2.1, fun h => huP h.1⟩
    · refine disjoint_left.2 fun h1 h2 => ?_
      induction ‹Sym2 V› using Sym2.ind with
      | _ x y =>
        obtain ⟨hx, -, -⟩ := mem_inner.1 (by simpa using h1)
        obtain ⟨hx', -, -⟩ := mem_inner.1 (by simpa using h2)
        exact Finset.disjoint_left.1 hd hx hx'
  · induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_val, mem_cons, mem_add, mem_inner, Finset.mem_disjUnion]
      constructor
      · rintro ⟨hx | hx, hy | hy, hxy⟩
        · exact Or.inr (Or.inl ⟨hx, hy, hxy⟩)
        · obtain ⟨rfl, rfl⟩ := honly x hx y hy hxy; exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := honly y hy x hx hxy.symm; exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr ⟨hx, hy, hxy⟩)
      · rintro (h | ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩)
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl hu, Or.inr hw, hadj⟩
          · exact ⟨Or.inr hw, Or.inl hu, hadj.symm⟩
        · exact ⟨Or.inl hx, Or.inl hy, hxy⟩
        · exact ⟨Or.inr hx, Or.inr hy, hxy⟩

end Cut

/-! ### The seed of one piece -/

variable {π ℓ : ℕ → ℕ} {X : ℕ → Prop}

/-- Inner edges of a piece: consecutive positions. -/
theorem inner_piece (hπ : ∀ i, π i ≤ i) {i : ℕ} (hX : X i) :
    (inner (subG π ℓ X) (piece ℓ i)).val =
      (range (ℓ i - 1)).map fun j => s((i, j + 1), (i, j + 2)) := by
  refine (Nodup.ext (Finset.nodup _) ((nodup_range _).map_on fun a _ b _ h => ?_)).2 fun e => ?_
  · simp only [Sym2.eq_iff, Prod.mk.injEq] at h; omega
  · induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_val, mem_inner, mem_piece, mem_map, mem_range, subG,
        SimpleGraph.fromRel_adj, chainRel]
      constructor
      · rintro ⟨⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩, hne, h⟩
        rcases h with (⟨-, -, -, h4, -⟩ | ⟨-, -, -, h4⟩) | (⟨-, -, -, h4, -⟩ | ⟨-, -, -, h4⟩)
        · refine ⟨x.2 - 1, by omega, ?_⟩
          rw [Sym2.eq_iff]; left; constructor <;> ext <;> simp <;> omega
        · exact (skel_ne_of_pos (ℓ := ℓ) hπ (i := i) (j := x.2) hx2 (by rw [← hy1, ← h4]; exact Prod.ext (by rw [hx1, hy1]) rfl)).elim
        · refine ⟨y.2 - 1, by omega, ?_⟩
          rw [Sym2.eq_iff]; right; constructor <;> ext <;> simp <;> omega
        · exact (skel_ne_of_pos (ℓ := ℓ) hπ (i := i) (j := y.2) hy2 (by rw [← hx1, ← h4]; exact Prod.ext (by rw [hy1, hx1]) rfl)).elim
      · rintro ⟨j, hj, h⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨rfl, by omega, by omega⟩, ⟨rfl, by omega, by omega⟩, by simp, ?_⟩
          exact Or.inl (Or.inl ⟨rfl, hX, by simp, by simp, by simp; omega⟩)
        · refine ⟨⟨rfl, by omega, by omega⟩, ⟨rfl, by omega, by omega⟩, by simp, ?_⟩
          exact Or.inr (Or.inl ⟨rfl, hX, by simp, by simp, by simp; omega⟩)

theorem piece_val {i : ℕ} : (piece ℓ i).val = (range (ℓ i)).map fun j => (i, j + 1) :=
  Finset.image_val_of_injOn fun a _ b _ h => by simpa using h

/-- **Piece seed.** The piece of chain `i` with a one-vertex tail at `(i, 1)` is an alpha path. -/
theorem piece_seed (hπ : ∀ i, π i ≤ i) {i : ℕ} (hX : X i) (hℓ : 1 ≤ ℓ i) :
    ∃ f ρ a, Seed (subG π ℓ X) (piece ℓ i) (i, 1) f 1 ρ (ℓ i + 1) a := by
  obtain ⟨b, δ, hbδ, hδ⟩ : ∃ b δ, 2 * b + δ = ℓ i + 1 ∧ δ ≤ 1 :=
    ⟨(ℓ i + 1) / 2, (ℓ i + 1) % 2, by omega, by omega⟩
  have hA := (isEO_zigzag b δ hδ (by omega)).isAlpha hδ
  rw [hbδ] at hA
  set R := rank b fun k => k / 2
  refine ⟨fun x => R x.2, fun k => if k = 0 then R 1 else R 0, b, ⟨?_, by simp, le_rfl, ?_⟩⟩
  · rw [mem_piece]; exact ⟨rfl, le_rfl, hℓ⟩
  · have hL : seedL (piece ℓ i) (fun x => R x.2) 1 (fun k => if k = 0 then R 1 else R 0) =
        pathV (ℓ i + 1) R := by
      rw [seedL, piece_val, map_map, pathV, add_comm (ℓ i) 1, range_add,
        show range 1 = {0} from rfl, Multiset.map_add, map_singleton, map_map]
      simp only [Function.comp, map_singleton, range_succ, range_zero, map_cons, map_zero]
      rw [add_comm]
      congr 1
      exact map_congr rfl fun j _ => by rw [add_comm]
    have hE : seedE (subG π ℓ X) (piece ℓ i) (fun x => R x.2) 1
        (fun k => if k = 0 then R 1 else R 0) = pathE (ℓ i + 1) R := by
      rw [seedE, inner_piece hπ hX, pathE_succ _ _ hℓ, map_map]
      simp only [pathE, Nat.add_sub_cancel, range_succ, range_zero, map_cons, map_zero,
        Function.comp, Sym2.map_pair_eq, if_pos, one_ne_zero, if_false]
      rw [add_comm, cons_add, zero_add, Sym2.eq_swap]
      simp
    rw [hL, hE]; exact hA

/-! ### Building one side by merging pieces in index order -/

/-- Side of skeleton vertex `v` once chain `i₀` is deleted: `true` on the side of `i₀ + 1`. -/
def onB (π : ℕ → ℕ) (i₀ : ℕ) : ℕ → Bool
  | 0 => false
  | v + 1 => if v = i₀ then true else if _ : π v ≤ v then onB π i₀ (π v) else false
termination_by v => v
decreasing_by omega

/-- Root of a side: `0` for `false`, `i₀ + 1` for `true`. -/
def sroot (ℓ : ℕ → ℕ) (i₀ : ℕ) (b : Bool) : ℕ × ℕ := if b then skel ℓ (i₀ + 1) else (0, 0)

/-- The core of side `b` after the chains `0, …, k-1`. -/
def core (π ℓ : ℕ → ℕ) (i₀ : ℕ) (b : Bool) : ℕ → Finset (ℕ × ℕ)
  | 0 => {sroot ℓ i₀ b}
  | k + 1 => if k ≠ i₀ ∧ onB π i₀ (k + 1) = b then core π ℓ i₀ b k ∪ piece ℓ k
      else core π ℓ i₀ b k

theorem core_mono {i₀ : ℕ} {b : Bool} (k : ℕ) : core π ℓ i₀ b k ⊆ core π ℓ i₀ b (k + 1) := by
  intro x hx
  simp only [core]
  split_ifs
  · exact Finset.mem_union_left _ hx
  · exact hx

theorem sroot_mem {i₀ : ℕ} {b : Bool} : ∀ k, sroot ℓ i₀ b ∈ core π ℓ i₀ b k
  | 0 => Finset.mem_singleton_self _
  | k + 1 => core_mono k (sroot_mem k)

theorem mem_core {i₀ : ℕ} {b : Bool} {x : ℕ × ℕ} : ∀ {k}, x ∈ core π ℓ i₀ b k →
    x = sroot ℓ i₀ b ∨ ∃ i < k, i ≠ i₀ ∧ x ∈ piece ℓ i
  | 0, h => Or.inl (Finset.mem_singleton.1 h)
  | k + 1, h => by
    simp only [core] at h
    split_ifs at h with hk
    · rcases Finset.mem_union.1 h with h | h
      · rcases mem_core h with h | ⟨i, hi, hi0, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, hi0, hx⟩
      · exact Or.inr ⟨k, by omega, hk.1, h⟩
    · rcases mem_core h with h | ⟨i, hi, hi0, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hi0, hx⟩

theorem onB_succ (hπ : ∀ i, π i ≤ i) {i₀ k : ℕ} (hk : k ≠ i₀) : onB π i₀ (k + 1) = onB π i₀ (π k) := by
  rw [onB, if_neg hk, dif_pos (hπ k)]

theorem skel_mem_core (hℓ : ∀ i, 1 ≤ ℓ i) {i₀ : ℕ} {b : Bool} :
    ∀ k v, v ≤ k → onB π i₀ v = b → skel ℓ v ∈ core π ℓ i₀ b k
  | 0, v, hv, hb => by
    obtain rfl : v = 0 := by omega
    simp only [onB] at hb; subst hb
    simp [core, sroot, skel]
  | k + 1, v, hv, hb => by
    rcases Nat.lt_or_ge v (k + 1) with h | h
    · exact core_mono k (skel_mem_core hℓ k v (by omega) hb)
    obtain rfl : v = k + 1 := by omega
    by_cases hk : k = i₀
    · subst hk
      rw [onB, if_pos rfl] at hb; subst hb
      exact sroot_mem (k + 1)
    · simp only [core]
      rw [if_pos ⟨hk, hb⟩]
      refine Finset.mem_union_right _ (mem_piece.2 ?_)
      have : skel ℓ (k + 1) = (k, ℓ k) := by simp [skel]
      rw [this]; exact ⟨rfl, hℓ k, le_rfl⟩

/-- Inner edges of a single vertex: none. -/
theorem inner_singleton {V : Type*} {T : SimpleGraph V} (x : V) : (inner T {x}).val = 0 := by
  rw [Finset.val_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro e he
  induction e using Sym2.ind with
  | _ y z =>
    obtain ⟨hy, hz, h⟩ := mem_inner.1 he
    rw [Finset.mem_singleton] at hy hz
    subst hy hz
    exact h.ne rfl

/-- A single vertex with a one-vertex tail. -/
theorem single_seed {V : Type*} (T : SimpleGraph V) (x : V) :
    Seed T {x} x (fun _ => 0) 1 (fun k => k) 2 1 := by
  refine ⟨Finset.mem_singleton_self _, rfl, le_rfl, ?_, ?_, ?_, le_refl _ |>.trans (by norm_num)⟩
  · simp [seedL]; exact Multiset.cons_swap 0 1 0
  · simp [seedE, inner_singleton, pathE, lens]
  · intro e he
    simp [seedE, inner_singleton, pathE] at he
    exact ⟨0, 1, he, by norm_num, le_rfl, by norm_num⟩

/-- The facts needed to merge piece `k` into the core of its side. -/
theorem step_facts (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) {i₀ k : ℕ} {b : Bool}
    (hk : k ≠ i₀ ∧ onB π i₀ (k + 1) = b) :
    skel ℓ (π k) ∈ core π ℓ i₀ b k ∧ ((k, 1) : ℕ × ℕ) ∈ piece ℓ k ∧
      Disjoint (core π ℓ i₀ b k) (piece ℓ k) ∧ (subG π ℓ (· ≠ i₀)).Adj (skel ℓ (π k)) (k, 1) ∧
      ∀ x ∈ core π ℓ i₀ b k, ∀ y ∈ piece ℓ k, (subG π ℓ (· ≠ i₀)).Adj x y →
        x = skel ℓ (π k) ∧ y = (k, 1) := by
    have hu : skel ℓ (π k) ∈ core π ℓ i₀ b k :=
      skel_mem_core hℓ k (π k) (hπ k) (by rw [← onB_succ hπ hk.1]; exact hk.2)
    have hd : Disjoint (core π ℓ i₀ b k) (piece ℓ k) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      rw [mem_piece] at hx'
      rcases mem_core hx with rfl | ⟨i, hi, -, hxi⟩
      · simp only [sroot, skel] at hx'
        split_ifs at hx' <;> simp at hx'; omega
      · rw [mem_piece] at hxi; omega
    have hw : ((k, 1) : ℕ × ℕ) ∈ piece ℓ k := mem_piece.2 ⟨rfl, le_rfl, hℓ k⟩
    have hadj : (subG π ℓ (· ≠ i₀)).Adj (skel ℓ (π k)) (k, 1) := by
      refine ⟨fun h => skel_ne_of_pos hπ le_rfl h, Or.inl (Or.inr ⟨hk.1, rfl, hℓ k, rfl⟩)⟩
    have honly : ∀ x ∈ core π ℓ i₀ b k, ∀ y ∈ piece ℓ k, (subG π ℓ (· ≠ i₀)).Adj x y →
        x = skel ℓ (π k) ∧ y = (k, 1) := by
      intro x hx y hy hxy
      rw [mem_piece] at hy
      obtain ⟨-, hr⟩ := hxy
      have hx' : (x.1 = 0 ∧ x.2 = 0) ∨ x.1 = i₀ ∨ x.1 < k := by
        rcases mem_core hx with rfl | ⟨i, hi, -, hxi⟩
        · unfold sroot skel; split_ifs <;> simp_all
        · rw [mem_piece] at hxi; omega
      simp only [chainRel] at hr
      rcases hr with (⟨h1, h2, h3, -, -⟩ | ⟨-, h1, -, h2⟩) | (⟨h1, h2, -, h3, -⟩ | ⟨h0, h1, -, h2⟩)
      · omega
      · exact ⟨by rw [h2, hy.1], Prod.ext hy.1 h1⟩
      · omega
      · exfalso
        have hpx := hπ x.1
        have e1 := congrArg Prod.fst h2
        have e2 := congrArg Prod.snd h2
        unfold skel at e1 e2
        split_ifs at e1 e2 with hz
        · simp only at e2; omega
        · simp only at e1 h0; omega
    exact ⟨hu, hw, hd, hadj, honly⟩
/-- **One side.** The core of side `b` after `k` chains has a seed at its root of order at most
`2048 ^ k (2 + ∑_{i<k} (ℓ i + 1))`. -/
theorem side_seed (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) (i₀ : ℕ) (b : Bool) :
    ∀ k, ∃ f t ρ n a, Seed (subG π ℓ (· ≠ i₀)) (core π ℓ i₀ b k) (sroot ℓ i₀ b) f t ρ n a ∧
      n ≤ 2048 ^ k * (2 + ∑ i ∈ Finset.range k, (ℓ i + 1))
  | 0 => ⟨_, _, _, _, _, single_seed _ _, by simp⟩
  | k + 1 => by
    obtain ⟨f, t, ρ, n, a, S, hn⟩ := side_seed hπ hℓ i₀ b k
    have hP : 1 ≤ 2048 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hbound : ∀ n', n' ≤ 2048 * (n + (ℓ k + 1)) →
        n' ≤ 2048 ^ (k + 1) * (2 + ∑ i ∈ Finset.range (k + 1), (ℓ i + 1)) := by
      intro n' hn'
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : ℓ k + 1 ≤ 2048 ^ k * (ℓ k + 1) := Nat.le_mul_of_pos_left _ (by omega)
      calc n' ≤ 2048 * (n + (ℓ k + 1)) := hn'
        _ ≤ 2048 * (2048 ^ k * (2 + ∑ i ∈ Finset.range k, (ℓ i + 1)) + 2048 ^ k * (ℓ k + 1)) := by
          gcongr
        _ = 2048 ^ k * 2048 * (2 + (∑ i ∈ Finset.range k, (ℓ i + 1) + (ℓ k + 1))) := by ring
    by_cases hk : k ≠ i₀ ∧ onB π i₀ (k + 1) = b
    · have hcore : core π ℓ i₀ b (k + 1) = core π ℓ i₀ b k ∪ piece ℓ k := by
        simp only [core]; rw [if_pos hk]
      obtain ⟨g, σ, c, B⟩ := piece_seed (X := (· ≠ i₀)) hπ hk.1 (hℓ k)
      obtain ⟨hu, hw, hd, hadj, honly⟩ := step_facts hπ hℓ hk
      obtain ⟨f', t', ρ', n', a', S', hn'⟩ := S.merge B hu hw hd
        (inner_disjUnion hd hu hw hadj honly)
      rw [Finset.disjUnion_eq_union, ← hcore] at S'
      exact ⟨f', t', ρ', n', a', S', hbound n' hn'⟩
    · have hcore : core π ℓ i₀ b (k + 1) = core π ℓ i₀ b k := by
        simp only [core]; rw [if_neg hk]
      rw [hcore]
      exact ⟨f, t, ρ, n, a, S, hbound n (by omega)⟩

/-! ### The edges and vertices of a side -/

/-- Position `j` on chain `i`: the skeleton vertex `π i` for `j = 0`, else `(i, j)`. -/
def cv (π ℓ : ℕ → ℕ) (i j : ℕ) : ℕ × ℕ := if j = 0 then skel ℓ (π i) else (i, j)

/-- Edges of chain `i`. -/
def chainEdges (π ℓ : ℕ → ℕ) (i : ℕ) : Multiset (Sym2 (ℕ × ℕ)) :=
  (range (ℓ i)).map fun j => s(cv π ℓ i j, cv π ℓ i (j + 1))

/-- Chains merged into side `b` after `k` steps. -/
def done (π : ℕ → ℕ) (i₀ : ℕ) (b : Bool) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i => i ≠ i₀ ∧ onB π i₀ (i + 1) = b

theorem done_succ {i₀ k : ℕ} {b : Bool} : done π i₀ b (k + 1) =
    if k ≠ i₀ ∧ onB π i₀ (k + 1) = b then insert k (done π i₀ b k) else done π i₀ b k := by
  simp only [done, Finset.range_succ, Finset.filter_insert]

theorem not_mem_done {i₀ k : ℕ} {b : Bool} : k ∉ done π i₀ b k := by simp [done]

theorem chainEdges_eq (hℓ : ∀ i, 1 ≤ ℓ i) (k : ℕ) : chainEdges π ℓ k =
    s(skel ℓ (π k), (k, 1)) ::ₘ (range (ℓ k - 1)).map fun j => s((k, j + 1), (k, j + 2)) := by
  obtain ⟨r, hr⟩ : ∃ r, ℓ k = r + 1 := ⟨ℓ k - 1, by have := hℓ k; omega⟩
  rw [chainEdges, hr, Nat.add_sub_cancel, add_comm r 1, range_add, Multiset.map_add, map_map,
    show range 1 = {0} from rfl, map_singleton, singleton_add]
  congr 1
  simp [cv]
  refine map_congr rfl fun j _ => ?_
  rw [show 1 + j = j + 1 by omega]

theorem inner_core_val (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) (i₀ : ℕ) (b : Bool) : ∀ k,
    (inner (subG π ℓ (· ≠ i₀)) (core π ℓ i₀ b k)).val = ∑ i ∈ done π i₀ b k, chainEdges π ℓ i
  | 0 => by simp [core, inner_singleton, done]
  | k + 1 => by
    rw [done_succ]
    by_cases hk : k ≠ i₀ ∧ onB π i₀ (k + 1) = b
    · obtain ⟨hu, hw, hd, hadj, honly⟩ := step_facts hπ hℓ hk
      have hcore : core π ℓ i₀ b (k + 1) = (core π ℓ i₀ b k).disjUnion (piece ℓ k) hd := by
        rw [Finset.disjUnion_eq_union]; simp only [core]; rw [if_pos hk]
      rw [if_pos hk, Finset.sum_insert not_mem_done, hcore, inner_disjUnion hd hu hw hadj honly,
        inner_core_val hπ hℓ i₀ b k, inner_piece (X := (· ≠ i₀)) hπ hk.1, chainEdges_eq hℓ]
      simp only [← singleton_add]
      abel
    · have hcore : core π ℓ i₀ b (k + 1) = core π ℓ i₀ b k := by
        simp only [core]; rw [if_neg hk]
      rw [if_neg hk, hcore, inner_core_val hπ hℓ i₀ b k]

theorem core_val (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) (i₀ : ℕ) (b : Bool) : ∀ k,
    (core π ℓ i₀ b k).val = {sroot ℓ i₀ b} + ∑ i ∈ done π i₀ b k, (piece ℓ i).val
  | 0 => by simp [core, done]
  | k + 1 => by
    rw [done_succ]
    by_cases hk : k ≠ i₀ ∧ onB π i₀ (k + 1) = b
    · obtain ⟨-, -, hd, -, -⟩ := step_facts hπ hℓ hk
      have hcore : core π ℓ i₀ b (k + 1) = (core π ℓ i₀ b k).disjUnion (piece ℓ k) hd := by
        rw [Finset.disjUnion_eq_union]; simp only [core]; rw [if_pos hk]
      rw [if_pos hk, Finset.sum_insert not_mem_done, hcore,
        show ((core π ℓ i₀ b k).disjUnion (piece ℓ k) hd).val =
          (core π ℓ i₀ b k).val + (piece ℓ k).val from rfl, core_val hπ hℓ i₀ b k]
      abel
    · have hcore : core π ℓ i₀ b (k + 1) = core π ℓ i₀ b k := by
        simp only [core]; rw [if_neg hk]
      rw [if_neg hk, hcore, core_val hπ hℓ i₀ b k]

end LargeTrees.BoundedSkeleton

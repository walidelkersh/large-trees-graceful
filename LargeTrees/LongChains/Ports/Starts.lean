import LargeTrees.BoundedSkeleton.ReturningPaths

/-!
# Classes 3/4: explicit starts (Younso, `automatic_midpoint_ports.tex` §§4–5)

`Pth a b M X`: an alternating path on two bands from `a` to `b` with vertex multiset `M` and index sums `X`
(Class 1's `PD` without same-side links). `o_start`, `h_start`: the two starts for an even state `s`.
`donate_core`: the two explicit lists (`p = 0, 1`) in the donation of `2f` edges.
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

def Pth (a b : BV) (M : Multiset BV) (X : Multiset ℤ) : Prop := ∃ p, PD p a b M X 0

/-- One side of a band. -/
def sd (s : Bool) (lo hi : ℤ) : Multiset BV := (Finset.Ico lo hi).val.map fun i => (s, i)

theorem bands_eq (lo hi : ℤ) : bands lo hi = sd false lo hi + sd true lo hi := rfl

theorem count_sd (s : Bool) (lo hi x : ℤ) : count (s, x) (sd s lo hi) = if lo ≤ x ∧ x < hi then 1 else 0 := by
  rw [sd, count_map_eq_count' (fun i => (s, i)) _ (fun _ _ h => (Prod.mk.inj h).2), count_Ico]

theorem count_sd_ft (lo hi x : ℤ) : count (true, x) (sd false lo hi) = 0 := count_eq_zero.2 fun h => by
  obtain ⟨_, _, h⟩ := mem_map.1 h; cases h

theorem count_sd_tf (lo hi x : ℤ) : count (false, x) (sd true lo hi) = 0 := count_eq_zero.2 fun h => by
  obtain ⟨_, _, h⟩ := mem_map.1 h; cases h

theorem count_pt (s : Bool) (x y : ℤ) : count (s, x) {(s, y)} = if x = y then 1 else 0 := by
  rw [count_singleton]; simp

theorem count_pt_ft (x y : ℤ) : count (true, x) {(false, y)} = 0 := by rw [count_singleton]; simp
theorem count_pt_tf (x y : ℤ) : count (false, x) {(true, y)} = 0 := by rw [count_singleton]; simp

/-- Equality of multisets of integers given by intervals and points. -/
macro "sum_tac" : tactic => `(tactic| (refine Multiset.ext.2 fun x => ?_; rw [← Nat.cast_inj (R := ℤ)]; simp only [count_add, count_Ico, count_singleton, count_zero, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; omega))

/-- Equality of multisets of band vertices given by sides and points. -/
macro "bv_tac" : tactic => `(tactic| (refine Multiset.ext.2 ?_; rintro ⟨_ | _, x⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;>
  simp only [bands_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, count_add, count_sd, count_sd_ft, count_sd_tf, count_pt, count_pt_ft, count_pt_tf, count_zero] <;> omega))

namespace Pth
variable {a b c d : BV} {M M' : Multiset BV} {X X' : Multiset ℤ}

theorem cast (h : Pth a b M X) {a' b' : BV} {M' : Multiset BV} {X' : Multiset ℤ} (ha : a = a') (hb : b = b') (hM : M = M') (hX : X = X') : Pth a' b' M' X' := by
  subst ha hb hM hX; exact h

theorem single (a : BV) : Pth a a {a} 0 := ⟨_, PD.single a⟩

theorem rev (h : Pth a b M X) : Pth b a M X := let ⟨_, h⟩ := h; ⟨_, h.reverse⟩

theorem join {s : Bool} {u v : ℤ} (h : Pth a (s, u) M X) (h' : Pth (!s, v) d M' X') : Pth a d (M + M') (X + {u + v} + X') := by
  obtain ⟨p, h⟩ := h; obtain ⟨q, h'⟩ := h'
  exact ⟨_, (h.join h').cast rfl rfl rfl (by rw [lk_ns]) (by rw [ld_ns]; rfl)⟩

theorem snoc {s : Bool} {u : ℤ} (h : Pth a (s, u) M X) (y : ℤ) : Pth a (!s, y) (M + {(!s, y)}) (X + {u + y}) :=
  (h.join (single (!s, y))).cast rfl rfl rfl (add_zero _)

theorem cons {s : Bool} {u : ℤ} (h : Pth (s, u) b M X) (y : ℤ) : Pth (!s, y) b ({(!s, y)} + M) ({y + u} + X) :=
  (h.rev.snoc y).rev.cast rfl rfl (add_comm _ _) (by rw [add_comm, add_comm u y])

theorem band (s : Bool) {lo hi ent : ℤ} (h1 : lo ≤ ent) (h2 : ent < hi) : Pth (s, ent) (!s, lo + hi - 1 - ent) (bands lo hi) (Finset.Ico (2 * lo) (2 * hi - 1)).val :=
  band_PD s h1 h2

/-- Two paths glued at a common end. -/
theorem glue {v : BV} (h : Pth a v M X) (h' : Pth v b ({v} + M') X') : Pth a b (M + M') (X + X') := by
  obtain ⟨p, h⟩ := h; obtain ⟨q, h'⟩ := h'
  obtain ⟨p', rfl⟩ := h.last
  obtain ⟨q', rfl⟩ := h'.head
  have hv : (q' : Multiset BV) = M' := by
    have := h'.verts; rw [← cons_coe, ← singleton_add] at this; exact add_left_cancel this
  refine ⟨p' ++ v :: q', ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := h.head
    cases p' with
    | nil => simp only [List.nil_append, List.cons.injEq] at hl ⊢; exact ⟨q', hl.1, rfl⟩
    | cons x p' => simp only [List.cons_append, List.cons.injEq] at hl ⊢; exact ⟨p' ++ v :: q', hl.1, rfl⟩
  · obtain ⟨l, hl⟩ := h'.last
    exact ⟨p' ++ l, by rw [hl, List.append_assoc]⟩
  · rw [← hv, ← h.verts, coe_add, List.append_assoc]; rfl
  · cases q' with
    | nil => rw [h.sums, ← h'.sums, xs_single, add_zero]
    | cons y q' => rw [xs_append, h.sums, ← h'.sums, xs_cc, add_assoc]
  · cases q' with
    | nil => exact h.diffs
    | cons y q' =>
      have h1 := h'.diffs; rw [ds_cc] at h1
      rw [ds_append, h.diffs, add_assoc, h1, add_zero]

end Pth

/-! ### The `O` start -/

theorem o_tail : ∀ j : ℕ, Pth (true, 2*j) (true, 0) ({(true, 0)} + sd true 2 (2*j+2) + sd false 1 (2*j+1)) (Finset.Ico 2 (4*(j:ℤ)+2)).val
  | 0 => (Pth.single (true, 0)).cast (by simp) rfl (by push_cast; bv_tac) (by push_cast; sum_tac)
  | j + 1 => ((((o_tail j).cons (2*j+2)).cons (2*j+3)).cons (2*j+1)).cons (2*j+2) |>.cast (by simp; ring) rfl
      (by simp only [Bool.not_true, Bool.not_false]; push_cast; bv_tac) (by push_cast; sum_tac)

/-- `O` start, even state `s = 2k`: arms `U_0 – V_1` and `U_s – V_0`. -/
theorem o_start {k : ℕ} (hk : 2 ≤ k) {s : ℤ} (hs : s = 2*k) : ∃ M₁ X₁ M₂ X₂, Pth (false, 0) (true, 1) M₁ X₁ ∧ Pth (false, s) (true, 0) M₂ X₂ ∧
    M₁ + M₂ = bands 0 (s+2) ∧ X₁ + X₂ = (Finset.Ico 1 (2*s+3)).val := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := (((((((((o_tail j).cons (s-2)).cons s).cons (s-1)).cons (s-2)).cons (s-3)).cons (s-1)).cons (s+1)).cons (s+1)).cons s
  simp only [Bool.not_true, Bool.not_false] at h
  refine ⟨_, _, _, _, (Pth.single (false, 0)).snoc 1, h, ?_, ?_⟩
  · push_cast at hs; simp only [Bool.not_false]; bv_tac
  · push_cast at hs; sum_tac

/-! ### The `H` start -/

theorem h_tail : ∀ j : ℕ, Pth (true, 2*j) (true, 0) ({(true, 0)} + sd true 2 (2*j+2) + sd false 3 (2*j+3)) (Finset.Ico 4 (4*(j:ℤ)+4)).val
  | 0 => (Pth.single (true, 0)).cast (by simp) rfl (by push_cast; bv_tac) (by push_cast; sum_tac)
  | j + 1 => ((((h_tail j).cons (2*j+4)).cons (2*j+3)).cons (2*j+3)).cons (2*j+2) |>.cast (by simp; ring) rfl
      (by simp only [Bool.not_true, Bool.not_false]; push_cast; bv_tac) (by push_cast; sum_tac)

/-- `H` start with `d = s + 2`, `z = 2`: paths `U_{1-s} – V_0` and `U_1 – U_2`. -/
theorem h_start {k : ℕ} (hk : 1 ≤ k) {s : ℤ} (hs : s = 2*k) : ∃ M₁ X₁ M₂ X₂, Pth (false, 1-s) (true, 0) M₁ X₁ ∧ Pth (false, 1) (false, 2) M₂ X₂ ∧
    M₁ + M₂ = {(false, 1-s)} + sd false 1 (s+3) + sd true 0 (s+2) ∧ X₁ + X₂ = (Finset.Ico 1 (2*s+4)).val := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := (((((h_tail j).cons (s+2)).cons (s+1)).cons (s+1)).cons s).cons (1-s)
  have h' := ((Pth.single (false, 1)).snoc 1).snoc 2
  simp only [Bool.not_true, Bool.not_false] at h h'
  refine ⟨_, _, _, _, h, h', ?_, ?_⟩
  · push_cast at hs; bv_tac
  · push_cast at hs; sum_tac

/-! ### Donation -/

theorem d0_blocks {m : ℤ} (hm : 1 ≤ m) : ∀ j : ℕ, Pth (true, -2*m-1) (true, m+2*j+3)
    ({(true, -2*m-1)} + {(true, 2*m-1)} + sd true 0 m + sd true (m+1) (m+2*j+2) + {(true, m+2*j+3)} + {(false, 2*m)} + sd false 0 m + sd false (m+1) (m+2*j+3))
    ({-1} + {4*m-1} + {2*m-1} + (Finset.Ico 0 (2*m-1)).val + (Finset.Ico (2*m+1) (2*m+4*j+5)).val)
  | 0 => by
    have h := ((Pth.single (true, -2*m-1)).snoc (2*m)).snoc (2*m-1)
    have h' := (h.join (Pth.band false (le_refl 0) (show (0:ℤ) < m by omega)))
    have h'' := (((h'.snoc (m+2)).snoc (m+1)).snoc (m+1)).snoc (m+3)
    simp only [Bool.not_true, Bool.not_false] at h''
    refine h''.cast rfl (by simp) ?_ ?_
    · push_cast; bv_tac
    · push_cast; sum_tac
  | j + 1 => by
    have h := ((((d0_blocks hm j).snoc (m+2*j+4)).snoc (m+2*j+2)).snoc (m+2*j+3)).snoc (m+2*j+5)
    simp only [Bool.not_true, Bool.not_false] at h
    refine h.cast rfl (by push_cast; ring_nf) ?_ ?_
    · push_cast; bv_tac
    · push_cast; sum_tac

theorem d1_blocks {m : ℤ} (hm : 1 ≤ m) : ∀ j : ℕ, Pth (true, -2*m-1) (false, m+2*j)
    ({(true, -2*m-1)} + {(true, 2*m-2)} + {(true, 2*m)} + sd true 0 m + sd true (m+1) (m+2*j+1) + {(false, 2*m)} + {(false, 2*m-1)} + sd false 0 (m+1) + sd false (m+2) (m+2*j+2))
    ({-1} + {4*m-2} + {4*m-3} + {4*m-1} + (Finset.Ico 0 (2*m+1)).val + (Finset.Ico (2*m+2) (2*m+4*j+2)).val)
  | 0 => by
    have h := ((((Pth.single (true, -2*m-1)).snoc (2*m)).snoc (2*m-2)).snoc (2*m-1)).snoc (2*m)
    have h' := (h.join (Pth.band false (le_refl 0) (show (0:ℤ) < m by omega))).snoc m
    simp only [Bool.not_true, Bool.not_false] at h'
    refine h'.cast rfl (by simp) ?_ ?_
    · push_cast; bv_tac
    · push_cast; sum_tac
  | j + 1 => by
    have h := ((((d1_blocks hm j).snoc (m+2*j+2)).snoc (m+2*j+3)).snoc (m+2*j+1)).snoc (m+2*j+2)
    simp only [Bool.not_true, Bool.not_false] at h
    refine h.cast rfl (by push_cast; ring_nf) ?_ ?_
    · push_cast; bv_tac
    · push_cast; sum_tac

/-- Vertices of the donation core: `V` on `{-s-1} ∪ [0,s]` without `m`, `U` on `[0,s+1]` without `m+p`. -/
def coreM (m p : ℤ) : Multiset BV := {(true, -2*m-1)} + sd true 0 m + sd true (m+1) (2*m+1) + sd false 0 (m+p) + sd false (m+p+1) (2*m+2)

/-- **Donation core** (`s = 2m`, `m` odd, `p ∈ {0,1}`): `V_{-s-1} – U_{s+1}` with sums `[-1, 2s+1]` without `2s+p` and `s+p`. -/
theorem donate_core {r : ℕ} (hr : 1 ≤ r) {m p : ℤ} (hm : m = 2*r+1) (hp : p = 0 ∨ p = 1) :
    ∃ X, Pth (true, -2*m-1) (false, 2*m+1) (coreM m p) X ∧ X + {4*m+p} + {2*m+p} = (Finset.Ico (-1) (4*m+2)).val := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  push_cast at hm
  rcases hp with rfl | rfl
  · have h := (d0_blocks (show 1 ≤ m by omega) j).snoc (2*m+1)
    simp only [Bool.not_true, Bool.not_false] at h
    refine ⟨_, h.cast rfl rfl ?_ rfl, ?_⟩
    · unfold coreM; bv_tac
    · sum_tac
  · have h := ((d1_blocks (show 1 ≤ m by omega) j).snoc (2*m-1)).snoc (2*m+1)
    simp only [Bool.not_true, Bool.not_false] at h
    refine ⟨_, h.cast rfl rfl ?_ rfl, ?_⟩
    · unfold coreM; bv_tac
    · sum_tac

end LargeTrees.LongChains

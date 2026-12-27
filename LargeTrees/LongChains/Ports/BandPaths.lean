import LargeTrees.LongChains.Ports.Starts

/-!
# Classes 3/4: moving, growing and closing paths on two bands

`Pth.shift`, `Pth.refl`: translations and reflections of the two index lines. `Pth.even`, `Pth.odd`: endpoint orders on
two bands with separate offsets. `Pth.grow`: the growth step of `isolated.tex` ("Growing the H start").
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- Translation: `U_i ↦ U_{i+u}`, `V_j ↦ V_{j+v}`. -/
def sh (u v : ℤ) (x : BV) : BV := (x.1, x.2 + if x.1 = true then v else u)
/-- Reflection: `U_i ↦ U_{u-i}`, `V_j ↦ V_{v-j}`. -/
def rf (u v : ℤ) (x : BV) : BV := (x.1, (if x.1 = true then v else u) - x.2)

theorem xs_sh (u v : ℤ) : ∀ p : List BV, xs (p.map (sh u v)) = (xs p).map fun x => x + (u + v)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, xs_cc, ← List.map_cons, xs_sh u v (b :: l), xs_cc, Multiset.map_add]
    congr 1
    obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
    cases s <;> cases t <;> simp [lk, sh] <;> ring

theorem xs_rf (u v : ℤ) : ∀ p : List BV, xs (p.map (rf u v)) = (xs p).map fun x => (u + v) - x
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, xs_cc, ← List.map_cons, xs_rf u v (b :: l), xs_cc, Multiset.map_add]
    congr 1
    obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
    cases s <;> cases t <;> simp [lk, rf] <;> ring

theorem ds_keep {f : BV → BV} (hf : ∀ x, (f x).1 = x.1) : ∀ p : List BV, ds p = 0 → ds (p.map f) = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    replace h : ld a b = 0 ∧ ds (b :: l) = 0 := by rw [ds_cc] at h; simpa using h
    rw [List.map_cons, List.map_cons, ds_cc, ← List.map_cons, ds_keep hf (b :: l) h.2, add_zero]
    have h1 : a.1 ≠ b.1 := fun e => by
      have := h.1; rw [ld, if_pos e] at this; exact absurd this (singleton_ne_zero _)
    rw [ld, hf, hf, if_neg h1]

theorem count_sh_f (u v x : ℤ) (M : Multiset BV) : count (false, x) (M.map (sh u v)) = count (false, x - u) M := by
  have : (false, x) = sh u v (false, x - u) := by simp [sh]
  rw [this, count_map_eq_count' _ _ fun a b h => ?_]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  simp only [sh, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by omega⟩

theorem count_sh_t (u v x : ℤ) (M : Multiset BV) : count (true, x) (M.map (sh u v)) = count (true, x - v) M := by
  have : (true, x) = sh u v (true, x - v) := by simp [sh]
  rw [this, count_map_eq_count' _ _ fun a b h => ?_]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  simp only [sh, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by omega⟩

theorem count_rf_f (u v x : ℤ) (M : Multiset BV) : count (false, x) (M.map (rf u v)) = count (false, u - x) M := by
  have : (false, x) = rf u v (false, u - x) := by simp [rf]
  rw [this, count_map_eq_count' _ _ fun a b h => ?_]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  simp only [rf, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by omega⟩

theorem count_rf_t (u v x : ℤ) (M : Multiset BV) : count (true, x) (M.map (rf u v)) = count (true, v - x) M := by
  have : (true, x) = rf u v (true, v - x) := by simp [rf]
  rw [this, count_map_eq_count' _ _ fun a b h => ?_]
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  simp only [rf, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, h⟩ := h; exact ⟨rfl, by omega⟩

theorem count_addR (w x : ℤ) (X : Multiset ℤ) : count x (X.map fun y => y + w) = count (x - w) X := by
  have := count_map_eq_count' (fun y : ℤ => y + w) X (fun a b h => by simpa using h) (x - w)
  simpa using this

theorem count_subL (w x : ℤ) (X : Multiset ℤ) : count x (X.map fun y => w - y) = count (w - x) X := by
  have := count_map_eq_count' (fun y : ℤ => w - y) X (fun a b h => by simpa using h) (w - x)
  simpa using this

/-- `sum_tac`, also through translations and reflections. -/
macro "sum_tac'" : tactic => `(tactic| (refine Multiset.ext.2 fun x => ?_; rw [← Nat.cast_inj (R := ℤ)]; simp only [count_add, count_addR, count_subL, count_Ico, count_singleton, count_zero, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; omega))

/-- `bv_tac`, also through translations and reflections. -/
macro "bv_tac'" : tactic => `(tactic| (refine Multiset.ext.2 ?_; rintro ⟨_ | _, x⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;>
  simp only [bands_eq, count_add, count_sh_f, count_sh_t, count_rf_f, count_rf_t, count_sd, count_sd_ft, count_sd_tf, count_pt, count_pt_ft, count_pt_tf, count_zero,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] <;> omega))

namespace Pth
variable {a b c d : BV} {M M' : Multiset BV} {X X' : Multiset ℤ}

theorem shift (h : Pth a b M X) (u v : ℤ) : Pth (sh u v a) (sh u v b) (M.map (sh u v)) (X.map fun x => x + (u + v)) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨p₁, h₁⟩ := h.head; obtain ⟨p₂, h₂⟩ := h.last
  exact ⟨p.map (sh u v), ⟨p₁.map (sh u v), by rw [h₁]; rfl⟩, ⟨p₂.map (sh u v), by rw [h₂, List.map_append]; rfl⟩, by rw [← h.verts, map_coe],
    by rw [xs_sh, h.sums], ds_keep (f := sh u v) (fun _ => rfl) _ h.diffs⟩

theorem refl (h : Pth a b M X) (u v : ℤ) : Pth (rf u v a) (rf u v b) (M.map (rf u v)) (X.map fun x => (u + v) - x) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨p₁, h₁⟩ := h.head; obtain ⟨p₂, h₂⟩ := h.last
  exact ⟨p.map (rf u v), ⟨p₁.map (rf u v), by rw [h₁]; rfl⟩, ⟨p₂.map (rf u v), by rw [h₂, List.map_append]; rfl⟩, by rw [← h.verts, map_coe],
    by rw [xs_rf, h.sums], ds_keep (f := rf u v) (fun _ => rfl) _ h.diffs⟩

/-- Odd order on `[0, h]` and `[0, h)`. -/
theorem odd0 (s : Bool) (h e : ℕ) (h1 : e ≤ h) (h2 : h = 0 ∨ 2*e ≠ h) : Pth (s, e) (s, h - e) (sd s 0 (h+1) + sd (!s) 0 h) (Finset.Ico 0 (2*(h:ℤ))).val := by
  obtain ⟨v, hv⟩ := exists_isEO h 1 e le_rfl (by omega) (by omega)
  have hstop : v (2 * h) = h - e := by have := hv.stop; simpa using this
  set g : ℕ → BV := fun k => (if k % 2 = 0 then s else !s, (v k : ℤ)) with hgdef
  have hg : ∀ k, (g k).1 ≠ (g (k + 1)).1 := by
    intro k
    by_cases h : k % 2 = 0
    · have h' : ¬ (k + 1) % 2 = 0 := by omega
      simp [g, h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [g, h, h']
  have hI (m : ℕ) : (Finset.Ico (0:ℤ) m).val = (range m).map fun j : ℕ => (j : ℤ) := by
    have := Ico_val 0 m; simpa using this
  refine ⟨(List.range (2 * h + 1)).map g, ⟨((List.range (2 * h)).map Nat.succ).map g, ?_⟩, ⟨(List.range (2 * h)).map g, ?_⟩, ?_, ?_, ds_map_range g hg _⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [g, hv.start]
  · rw [List.range_succ, List.map_append, List.map_singleton]
    congr 2
    simp only [g, hstop, Nat.mul_mod_right, if_true]
    congr 1
    push_cast [Nat.cast_sub h1]; ring
  · show Multiset.map g (range (2 * h + 1)) = _
    have he : (range (h + 1)).map (fun j => v (2 * j)) = range (h + 1) := hv.evens.map_range
    have ho : (range h).map (fun j => v (2 * j + 1)) = range h := hv.odds.map_range
    have e1 : (sd s 0 (h+1) : Multiset BV) = (range (h+1)).map fun j => g (2*j) := by
      rw [sd, show ((h:ℤ)+1) = ((h+1 : ℕ) : ℤ) by push_cast; ring, hI, map_map]
      conv_lhs => rw [← he, map_map]
      refine map_congr rfl fun j _ => ?_
      simp [g]
    have e2 : (sd (!s) 0 h : Multiset BV) = (range h).map fun j => g (2*j+1) := by
      rw [sd, hI, map_map]
      conv_lhs => rw [← ho, map_map]
      refine map_congr rfl fun j _ => ?_
      have h' : ¬ (2 * j + 1) % 2 = 0 := by omega
      simp [g, h']
    rw [e1, e2, range_succ, map_cons, BoundedSkeleton.range_two_mul, Multiset.map_add, map_map, map_map, range_succ, map_cons, cons_add]
    rfl
  · rw [xs_map_range g hg]
    have hs : (range (2 * h)).map (fun k => v k + v (k + 1)) = range (2 * h) := by
      have := hv.sums; simp only [Nat.add_sub_cancel] at this; exact this.map_range
    rw [show 2 * (h:ℤ) = ((2 * h : ℕ) : ℤ) by push_cast; ring, hI]
    conv_rhs => rw [← hs, map_map]
    refine map_congr rfl fun k _ => ?_
    simp [g]

/-- Even order on bands starting at `A` (side `U`) and `B` (side `V`), entered from `U`. -/
theorem evenU {A B h x : ℤ} (h1 : A ≤ x) (h2 : x < A + h) : Pth (false, x) (true, B + A + h - 1 - x) (sd false A (A+h) + sd true B (B+h)) (Finset.Ico (A+B) (A+B+2*h-1)).val :=
  ((band false (show 0 ≤ x - A by omega) (show x - A < h by omega)).shift A B).cast (by simp [sh]) (by simp [sh]; ring) (by bv_tac') (by sum_tac')

theorem evenV {A B h x : ℤ} (h1 : B ≤ x) (h2 : x < B + h) : Pth (true, x) (false, A + B + h - 1 - x) (sd false A (A+h) + sd true B (B+h)) (Finset.Ico (A+B) (A+B+2*h-1)).val :=
  ((band true (show 0 ≤ x - B by omega) (show x - B < h by omega)).shift A B).cast (by simp [sh]) (by simp [sh]; ring) (by bv_tac') (by sum_tac')

/-- Odd order: `U` on `[A, A+h]`, `V` on `[B, B+h)`, ends `x`, `2A+h-x` on `U`. -/
theorem oddU {A B h x : ℤ} (h1 : A ≤ x) (h2 : x ≤ A + h) (h3 : h = 0 ∨ 2*x ≠ 2*A+h) : Pth (false, x) (false, 2*A+h-x) (sd false A (A+h+1) + sd true B (B+h)) (Finset.Ico (A+B) (A+B+2*h)).val := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h by omega)
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - A by omega)
  obtain rfl : x = A + e := by omega
  exact ((odd0 false k e (by omega) (by omega)).shift A B).cast (by simp [sh, add_comm]) (by simp [sh]; ring) (by simp only [Bool.not_false]; bv_tac') (by sum_tac')

/-- Odd order: `V` on `[B, B+h]`, `U` on `[A, A+h)`, ends `x`, `2B+h-x` on `V`. -/
theorem oddV {A B h x : ℤ} (h1 : B ≤ x) (h2 : x ≤ B + h) (h3 : h = 0 ∨ 2*x ≠ 2*B+h) : Pth (true, x) (true, 2*B+h-x) (sd false A (A+h) + sd true B (B+h+1)) (Finset.Ico (A+B) (A+B+2*h)).val := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h by omega)
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - B by omega)
  obtain rfl : x = B + e := by omega
  exact ((odd0 true k e (by omega) (by omega)).shift A B).cast (by simp [sh, add_comm]) (by simp [sh]; ring) (by simp only [Bool.not_true]; bv_tac') (by sum_tac')

/-- Growing a `U` end: next free indices `A` on `U`, `B` on `V`. -/
theorem growU {A B h x : ℤ} (p : Pth a (false, x) M X) (h1 : 0 ≤ A - 1 - x) (h2 : A - 1 - x < h) :
    Pth a (false, x + h) (M + (sd false A (A+h) + sd true B (B+h))) (X + (Finset.Ico (A+B-1) (A+B+2*h-1)).val) :=
  (p.join (evenV (A := A) (B := B) (h := h) (x := B+A-1-x) (by omega) (by omega))).cast rfl (by congr 1; ring) rfl (by rw [add_assoc]; congr 1; sum_tac')

theorem growV {A B h x : ℤ} (p : Pth a (true, x) M X) (h1 : 0 ≤ B - 1 - x) (h2 : B - 1 - x < h) :
    Pth a (true, x + h) (M + (sd false A (A+h) + sd true B (B+h))) (X + (Finset.Ico (A+B-1) (A+B+2*h-1)).val) :=
  (p.join (evenU (A := A) (B := B) (h := h) (x := A+B-1-x) (by omega) (by omega))).cast rfl (by congr 1; ring) rfl (by rw [add_assoc]; congr 1; sum_tac')

end Pth

/-- `bv_tac'` using further equalities of vertex multisets. -/
syntax "bv_use" "[" term,* "]" : tactic
macro_rules
  | `(tactic| bv_use [$hs,*]) => do
    let hs := hs.getElems
    `(tactic| (refine Multiset.ext.2 ?_; rintro ⟨_ | _, x⟩ <;> rw [← Nat.cast_inj (R := ℤ)]
               · $[have := congrArg (fun M => ((count (false, x) M : ℕ) : ℤ)) $hs]*
                 simp only [bands_eq, count_add, count_sh_f, count_sh_t, count_rf_f, count_rf_t, count_sd, count_sd_ft, count_sd_tf, count_pt, count_pt_ft, count_pt_tf, count_zero,
                   Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at *
                 omega
               · $[have := congrArg (fun M => ((count (true, x) M : ℕ) : ℤ)) $hs]*
                 simp only [bands_eq, count_add, count_sh_f, count_sh_t, count_rf_f, count_rf_t, count_sd, count_sd_ft, count_sd_tf, count_pt, count_pt_ft, count_pt_tf, count_zero,
                   Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at *
                 omega))

theorem card_sd (s : Bool) {lo hi : ℤ} (h : lo ≤ hi) : ((card (sd s lo hi) : ℕ) : ℤ) = hi - lo := by
  rw [sd, card_map, Finset.card_val, Int.card_Ico, Int.toNat_of_nonneg (by omega)]

/-- Gluing at a common end; `M'` is the second vertex set without that end. -/
theorem Pth.glueE {a b v : BV} {M N : Multiset BV} {X X' : Multiset ℤ} (h : Pth a v M X) (h' : Pth v b N X') : ∃ M', N = {v} + M' ∧ Pth a b (M + M') (X + X') := by
  obtain ⟨q, hq⟩ := h'
  obtain ⟨q', rfl⟩ := hq.head
  have e : N = {v} + (q' : Multiset BV) := by rw [← hq.verts, ← cons_coe, ← singleton_add]
  exact ⟨q', e, h.glue ⟨_, hq.cast rfl rfl e rfl rfl⟩⟩

/-! ### The reflected `H` paths -/

/-- `H` start grown to `U_z`, `V_{d-s-z}` and reflected: `U_{d-1+s} – V_{s+z-1}`, `U_{d-1} – U_{d-z}`. -/
theorem h_refl {k : ℕ} (hk : 1 ≤ k) {s d z : ℤ} (hs : s = 2*k) (h : (s+3 ≤ z ∧ s+z ≤ d-s-z) ∨ (s+2 ≤ d-s-z ∧ s+2+(d-s-z) < z)) :
    ∃ M₁ X₁ M₂ X₂, Pth (false, d-1+s) (true, s+z-1) M₁ X₁ ∧ Pth (false, d-1) (false, d-z) M₂ X₂ ∧
      M₁ + M₂ = {(false, d-1+s)} + bands 0 d ∧ X₁ + X₂ = (Finset.Ico 0 (2*d-1)).val := by
  obtain ⟨M₁, X₁, M₂, X₂, p, q, hM, hX⟩ := h_start hk hs
  obtain ⟨M₁', X₁', M₂', X₂', p', q', hM', hX'⟩ : ∃ M₁' X₁' M₂' X₂', Pth (false, 1-s) (true, d-s-z) M₁' X₁' ∧ Pth (false, 1) (false, z) M₂' X₂' ∧
      M₁' + M₂' = {(false, 1-s)} + sd false 1 (d+1) + sd true 0 d ∧ X₁' + X₂' = (Finset.Ico 1 (2*d)).val := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have q' := q.growU (A := s+3) (B := s+2) (h := z-2) (by omega) (by omega)
      have p' := p.growV (A := s+3+(z-2)) (B := s+2+(z-2)) (h := d-s-z) (by omega) (by omega)
      refine ⟨_, _, _, _, p'.cast rfl (by congr 1; ring) rfl rfl, q'.cast rfl (by congr 1; ring) rfl rfl, ?_, ?_⟩
      · rw [add_add_add_comm, hM]; bv_tac'
      · rw [add_add_add_comm, hX]; sum_tac'
    · have p' := p.growV (A := s+3) (B := s+2) (h := d-s-z) (by omega) (by omega)
      have q' := q.growU (A := s+3+(d-s-z)) (B := s+2+(d-s-z)) (h := z-2) (by omega) (by omega)
      refine ⟨_, _, _, _, p'.cast rfl (by congr 1; ring) rfl rfl, q'.cast rfl (by congr 1; ring) rfl rfl, ?_, ?_⟩
      · rw [add_add_add_comm, hM]; bv_tac'
      · rw [add_add_add_comm, hX]; sum_tac'
  refine ⟨_, _, _, _, (p'.refl d (d-1)).cast (by simp [rf]; ring) (by simp [rf]; ring) rfl rfl, (q'.refl d (d-1)).cast (by simp [rf]) (by simp [rf]) rfl rfl, ?_, ?_⟩
  · rw [← Multiset.map_add, hM']; bv_tac'
  · rw [← Multiset.map_add, hX']; sum_tac'

end LargeTrees.LongChains

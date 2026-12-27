import LargeTrees.BoundedSkeleton.ReturningPaths
import LargeTrees.BoundedSkeleton.StartingTree

/-!
# Splicing paths into chains

`IsChainsOn`: chain labellings with prescribed label and length multisets (`IsChains` is the case
`range (N + 1)`, `lens (N + 1)`). `IsChainsOn.insert` replaces the edge between positions `h, h + 1`
of chain `i₀` by a path through the labels `Q`. `lensL_PD`: under the labelling `U_i = i`,
`V_i = N - i`, the edge lengths of a band path are `N - s` for its cross sums `s` and its same-side
differences.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

/-- Chain labellings with prescribed label and length multisets. -/
structure IsChainsOn (m : ℕ) (π L : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (R : ℕ) (Lab Len : Multiset ℕ) :
    Prop where
  start : ∀ i < m, c i 0 = skl L c R (π i)
  labels : {R} + ∑ i ∈ Finset.range m, (range (L i)).map (fun j => c i (j + 1)) = Lab
  lengths : (∑ i ∈ Finset.range m, pathE (L i + 1) (c i)).map len = Len

variable {m : ℕ} {π : ℕ → ℕ}

theorem IsChains.on {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ} (h : IsChains m π L c R N) :
    IsChainsOn m π L c R (range (N + 1)) (lens (N + 1)) := ⟨h.start, h.labels, h.lengths⟩

theorem IsChainsOn.chains {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R N : ℕ}
    (h : IsChainsOn m π L c R (range (N + 1)) (lens (N + 1))) : IsChains m π L c R N :=
  ⟨h.start, h.labels, h.lengths⟩

theorem pathE_split (f : ℕ → ℕ) (a b : ℕ) :
    pathE (a + 1 + b) f = pathE (a + 1) f + pathE (b + 1) (fun k => f (a + k)) := by
  simp only [pathE, Nat.add_sub_cancel, show a + 1 + b - 1 = a + b by omega, range_add,
    Multiset.map_add, map_map]
  rfl

theorem pathE_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, f k = g k) : pathE n f = pathE n g := by
  refine map_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [h k (by omega), h (k + 1) (by omega)]

theorem pathE_two (f : ℕ → ℕ) : pathE 2 f = {s(f 0, f 1)} := rfl

theorem map_range_add {α : Type*} (φ : ℕ → α) (a b : ℕ) :
    (range (a + b)).map φ = (range a).map φ + (range b).map (fun k => φ (a + k)) := by
  rw [range_add, Multiset.map_add, map_map]
  rfl

theorem coe_getD : ∀ Q : List ℕ, (Q : Multiset ℕ) = (range Q.length).map (fun k => Q.getD k 0)
  | [] => rfl
  | a :: Q => by
    rw [List.length_cons, map_range_succ', ← Multiset.cons_coe, coe_getD Q]
    simp only [List.getD_cons_zero, List.getD_cons_succ]

/-- Chain `f` with the labels `Q` inserted after position `h`. -/
def ins (f : ℕ → ℕ) (h : ℕ) (Q : List ℕ) (j : ℕ) : ℕ :=
  if j ≤ h then f j else if j ≤ h + Q.length then Q.getD (j - h - 1) 0 else f (j - Q.length)

/-- The inserted segment `u, Q, v` as a function. -/
def seg (u : ℕ) (Q : List ℕ) (v : ℕ) (k : ℕ) : ℕ := (u :: (Q ++ [v])).getD k 0

/-- New position of the edge at position `h'` after inserting `Q` at position `h` of chain `i₀`. -/
def shiftPos (i₀ h n i h' : ℕ) : ℕ := if i = i₀ ∧ h < h' then h' + n else h'

theorem sum_upd {M : Type*} [AddCommMonoid M] {m i₀ : ℕ} (hi : i₀ < m) (F G : ℕ → M)
    (hFG : ∀ i, i ≠ i₀ → F i = G i) :
    ∑ i ∈ Finset.range m, F i + G i₀ = ∑ i ∈ Finset.range m, G i + F i₀ := by
  have hm : i₀ ∈ Finset.range m := Finset.mem_range.2 hi
  rw [← Finset.add_sum_erase _ F hm, ← Finset.add_sum_erase _ G hm,
    Finset.sum_congr rfl fun i hi' => hFG i (Finset.ne_of_mem_erase hi')]
  abel

/-- **Insertion.** -/
theorem IsChainsOn.insert {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R : ℕ} {Lab Len : Multiset ℕ}
    (hC : IsChainsOn m π L c R Lab Len) {i₀ h : ℕ} (hi : i₀ < m) (hh : h < L i₀) (Q : List ℕ) :
    ∃ Len', IsChainsOn m π (Function.update L i₀ (L i₀ + Q.length))
      (Function.update c i₀ (ins (c i₀) h Q)) R (Lab + Q) Len' ∧
      Len' + {len s(c i₀ h, c i₀ (h + 1))} =
        Len + (pathE (Q.length + 2) (seg (c i₀ h) Q (c i₀ (h + 1)))).map len := by
  set L' := Function.update L i₀ (L i₀ + Q.length) with hL'
  set c' := Function.update c i₀ (ins (c i₀) h Q) with hc'
  have hLo : ∀ i, i ≠ i₀ → L' i = L i := fun i hi' => Function.update_of_ne hi' _ _
  have hco : ∀ i, i ≠ i₀ → c' i = c i := fun i hi' => Function.update_of_ne hi' _ _
  have hL0 : L' i₀ = L i₀ + Q.length := Function.update_self _ _ _
  have hc0 : c' i₀ = ins (c i₀) h Q := Function.update_self _ _ _
  -- values of the new chain
  have v1 : ∀ j ≤ h, c' i₀ j = c i₀ j := fun j hj => by rw [hc0, ins, if_pos hj]
  have v2 : ∀ k < Q.length, c' i₀ (h + 1 + k) = Q.getD k 0 := fun k hk => by
    rw [hc0, ins, if_neg (by omega), if_pos (by omega), show h + 1 + k - h - 1 = k by omega]
  have v3 : ∀ k, c' i₀ (h + Q.length + 1 + k) = c i₀ (h + 1 + k) := fun k => by
    rw [hc0, ins, if_neg (by omega), if_neg (by omega), show h + Q.length + 1 + k - Q.length =
      h + 1 + k by omega]
  have hend : ∀ i, c' i (L' i) = c i (L i) := by
    intro i
    by_cases hii : i = i₀
    · subst hii
      rw [hL0, show L i + Q.length = h + Q.length + 1 + (L i - h - 1) by omega, v3]
      congr 1; omega
    · rw [hco i hii, hLo i hii]
  have hzero : ∀ i, c' i 0 = c i 0 := by
    intro i
    by_cases hii : i = i₀
    · subst hii; exact v1 0 (Nat.zero_le _)
    · rw [hco i hii]
  have hskl : ∀ v, skl L' c' R v = skl L c R v := by
    intro v
    unfold skl
    split_ifs
    · rfl
    · exact hend _
  -- the chain lengths
  have hE : pathE (L' i₀ + 1) (c' i₀) + {s(c i₀ h, c i₀ (h + 1))} =
      pathE (L i₀ + 1) (c i₀) + pathE (Q.length + 2) (seg (c i₀ h) Q (c i₀ (h + 1))) := by
    have s1 : pathE (L' i₀ + 1) (c' i₀) = pathE (h + 1) (c' i₀) +
        pathE (Q.length + 1 + 1 + (L i₀ - h - 1)) (fun k => c' i₀ (h + k)) := by
      rw [hL0, show L i₀ + Q.length + 1 = h + 1 + (Q.length + 1 + (L i₀ - h - 1)) by omega,
        pathE_split, show Q.length + 1 + (L i₀ - h - 1) + 1 = Q.length + 1 + 1 + (L i₀ - h - 1) by
        omega]
    have s2 : pathE (Q.length + 1 + 1 + (L i₀ - h - 1)) (fun k => c' i₀ (h + k)) =
        pathE (Q.length + 1 + 1) (fun k => c' i₀ (h + k)) +
          pathE (L i₀ - h - 1 + 1) (fun k => c' i₀ (h + (Q.length + 1 + k))) := pathE_split _ _ _
    have o1 : pathE (L i₀ + 1) (c i₀) = pathE (h + 1) (c i₀) +
        pathE (1 + 1 + (L i₀ - h - 1)) (fun k => c i₀ (h + k)) := by
      rw [show L i₀ + 1 = h + 1 + (1 + (L i₀ - h - 1)) by omega, pathE_split,
        show 1 + (L i₀ - h - 1) + 1 = 1 + 1 + (L i₀ - h - 1) by omega]
    have o2 : pathE (1 + 1 + (L i₀ - h - 1)) (fun k => c i₀ (h + k)) =
        {s(c i₀ h, c i₀ (h + 1))} + pathE (L i₀ - h - 1 + 1) (fun k => c i₀ (h + (1 + k))) :=
      pathE_split _ _ _
    have e1 : pathE (h + 1) (c' i₀) = pathE (h + 1) (c i₀) :=
      pathE_congr fun k hk => v1 k (by omega)
    have e2 : pathE (Q.length + 1 + 1) (fun k => c' i₀ (h + k)) =
        pathE (Q.length + 2) (seg (c i₀ h) Q (c i₀ (h + 1))) := by
      refine pathE_congr fun k hk => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [add_zero, v1 h le_rfl]; rfl
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [seg, List.getD_cons_succ]
        rcases Nat.lt_or_ge k' Q.length with hk' | hk'
        · rw [← Nat.add_assoc, Nat.add_right_comm, v2 k' hk', List.getD_append _ _ _ _ hk']
        · have : k' = Q.length := by omega
          subst this
          rw [show h + (Q.length + 1) = h + Q.length + 1 + 0 by ring, v3, List.getD_append_right
            _ _ _ _ le_rfl, Nat.sub_self]
          rfl
    have e3 : pathE (L i₀ - h - 1 + 1) (fun k => c' i₀ (h + (Q.length + 1 + k))) =
        pathE (L i₀ - h - 1 + 1) (fun k => c i₀ (h + (1 + k))) := by
      refine pathE_congr fun k _ => ?_
      rw [show h + (Q.length + 1 + k) = h + Q.length + 1 + k by ring, v3, Nat.add_assoc]
    rw [s1, s2, o1, o2, e1, e2, e3]
    abel
  refine ⟨_, ⟨fun i hi' => by rw [hzero, hC.start i hi', hskl], ?_, rfl⟩, ?_⟩
  · -- labels
    rw [← hC.labels, add_assoc]
    congr 1
    have key : (range (L' i₀)).map (fun j => c' i₀ (j + 1)) =
        (range (L i₀)).map (fun j => c i₀ (j + 1)) + ↑Q := by
      have a1 : (range h).map (fun j => c' i₀ (j + 1)) = (range h).map (fun j => c i₀ (j + 1)) :=
        map_congr rfl fun j hj => v1 _ (by rw [mem_range] at hj; omega)
      have a2 : (range Q.length).map (fun k => c' i₀ (h + k + 1)) =
          (range Q.length).map (fun k => Q.getD k 0) :=
        map_congr rfl fun k hk => by
          rw [mem_range] at hk; rw [Nat.add_right_comm, v2 k hk]
      have a3 : (range (L i₀ - h)).map (fun k => c' i₀ (h + (Q.length + k) + 1)) =
          (range (L i₀ - h)).map (fun k => c i₀ (h + k + 1)) :=
        map_congr rfl fun k _ => by
          rw [show h + (Q.length + k) + 1 = h + Q.length + 1 + k by ring, v3]
          congr 1; ring
      rw [hL0, show L i₀ + Q.length = h + (Q.length + (L i₀ - h)) by omega, map_range_add,
        map_range_add, coe_getD Q]
      conv_rhs => rw [show L i₀ = h + (L i₀ - h) by omega, map_range_add]
      rw [a1, a2, a3]
      abel
    have hs := sum_upd hi (fun i => (range (L' i)).map (fun j => c' i (j + 1)))
      (fun i => (range (L i)).map (fun j => c i (j + 1))) (fun i hii => by
        simp only [hLo i hii, hco i hii])
    simp only at hs
    rw [key] at hs
    refine add_right_cancel (b := (range (L i₀)).map (fun j => c i₀ (j + 1))) ?_
    rw [hs]
    abel
  · -- lengths
    rw [← hC.lengths, ← map_singleton len, ← Multiset.map_add, ← Multiset.map_add]
    congr 1
    have hs := sum_upd hi (fun i => pathE (L' i + 1) (c' i))
      (fun i => pathE (L i + 1) (c i)) (fun i hii => by simp only [hLo i hii, hco i hii])
    simp only at hs
    refine add_right_cancel (b := pathE (L i₀ + 1) (c i₀)) ?_
    rw [add_right_comm, hs, add_assoc, hE]
    abel

/-! ### Lengths of band paths under `U_i = i`, `V_i = N - i` -/

/-- Label of an index on side `U` (`false`) or `V` (`true`). -/
def lab (N : ℕ) (v : BV) : ℕ := if v.1 then ((N : ℤ) - v.2).toNat else v.2.toNat

/-- Edge lengths of a labelled path. -/
def lensL : List ℕ → Multiset ℕ
  | a :: b :: l => len s(a, b) ::ₘ lensL (b :: l)
  | _ => 0

theorem pathE_getD : ∀ l : List ℕ, (pathE l.length (fun k => l.getD k 0)).map len = lensL l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [List.length_cons, List.length_cons, show l.length + 1 + 1 = 1 + 1 + l.length by ring,
      pathE_split, pathE_two, Multiset.map_add, map_singleton]
    have := pathE_getD (b :: l)
    rw [List.length_cons] at this
    simp only [List.getD_cons_zero, List.getD_cons_succ, show ∀ k, 1 + k = k + 1 from
      fun k => by ring] at this ⊢
    rw [this, lensL]
    rfl

theorem link_len (N : ℕ) (a b : BV) (ha : 0 ≤ a.2 ∧ a.2 ≤ N) (hb : 0 ≤ b.2 ∧ b.2 ≤ N)
    (hs : ∀ s ∈ lk a b, s ≤ N) :
    ({len s(lab N a, lab N b)} : Multiset ℕ) =
      (lk a b).map (fun s => ((N : ℤ) - s).toNat) + (ld a b).map Int.toNat := by
  obtain ⟨σ, x⟩ := a
  obtain ⟨τ, y⟩ := b
  simp only at ha hb
  cases σ <;> cases τ <;> simp [lk, ld, lab] at hs ⊢
  · rw [abs_eq_max_neg, max_def]; split_ifs <;> omega
  · omega
  · omega
  · rw [abs_eq_max_neg, max_def]; split_ifs <;> omega

theorem lensL_PD (N : ℕ) : ∀ p : List BV, (∀ v ∈ p, 0 ≤ v.2 ∧ v.2 ≤ N) → (∀ s ∈ xs p, s ≤ N) →
    lensL (p.map (lab N)) = (xs p).map (fun s => ((N : ℤ) - s).toNat) + (ds p).map Int.toNat
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: l, hv, hs => by
    rw [List.map_cons, List.map_cons, lensL, ← List.map_cons, xs_cc, ds_cc, Multiset.map_add,
      Multiset.map_add]
    rw [xs_cc] at hs
    rw [lensL_PD N (b :: l) (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
      (fun s hs' => hs s (mem_add.2 (Or.inr hs'))), ← singleton_add,
      link_len N a b (hv a (by simp)) (hv b (by simp)) (fun s hs' => hs s (mem_add.2 (Or.inl hs')))]
    abel

/-! ### Translation and path insertion -/

theorem len_shift (W : ℕ) (e : Sym2 ℕ) : len (Sym2.map (· + W) e) = len e := by
  induction e using Sym2.ind with
  | h x y => simp only [Sym2.map_pair_eq, len_mk]; omega

/-- Translating all labels by `W`. -/
theorem IsChainsOn.shift {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R : ℕ} {Lab Len : Multiset ℕ}
    (hC : IsChainsOn m π L c R Lab Len) (W : ℕ) :
    IsChainsOn m π L (fun i j => c i j + W) (R + W) (Lab.map (· + W)) Len where
  start i hi := by
    rw [hC.start i hi]
    unfold skl
    split_ifs <;> rfl
  labels := by
    rw [← hC.labels, Multiset.map_add, map_singleton, map_fsum]
    simp only [map_map]
    rfl
  lengths := by
    rw [← hC.lengths, map_fsum, map_fsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun j => c i j + W) = (· + W) ∘ c i from rfl, pathE_comp, map_map]
    exact map_congr rfl fun e _ => len_shift W e

theorem PD.split {p : List BV} {a b : BV} {M : Multiset BV} {X D : Multiset ℤ}
    (h : PD p a b M X D) (hab : a ≠ b) : ∃ mid, p = a :: (mid ++ [b]) := by
  obtain ⟨p', rfl⟩ := h.head
  obtain ⟨p'', hp''⟩ := h.last
  rcases List.eq_nil_or_concat p' with rfl | ⟨L, b', rfl⟩
  · have := congrArg List.getLast? hp''
    simp at this
    exact absurd this hab
  · have := congrArg List.getLast? hp''
    simp only [List.concat_eq_append, ← List.cons_append, List.getLast?_append,
      List.getLast?_singleton, Option.some_or] at this
    exact ⟨L, by rw [List.concat_eq_append, Option.some_inj.1 this]⟩

theorem ins_seg (f : ℕ → ℕ) (h : ℕ) (Q : List ℕ) {k : ℕ} (hk : k < Q.length + 2) :
    ins f h Q (h + k) = seg (f h) Q (f (h + 1)) k := by
  unfold ins seg
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [if_neg (by omega), List.getD_cons_succ]
    rcases Nat.lt_or_ge k' Q.length with hk' | hk'
    · rw [if_pos (by omega), List.getD_append _ _ _ _ hk', show h + (k' + 1) - h - 1 = k' by omega]
    · have : k' = Q.length := by omega
      subst this
      rw [if_neg (by omega), List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        show h + (Q.length + 1) - Q.length = h + 1 by omega]
      rfl

theorem ins_shift (f : ℕ → ℕ) (h : ℕ) (Q : List ℕ) {h' : ℕ} (hne : h' ≠ h) :
    ins f h Q (if h < h' then h' + Q.length else h') = f h' ∧
      ins f h Q ((if h < h' then h' + Q.length else h') + 1) = f (h' + 1) := by
  unfold ins
  split_ifs <;> constructor <;> first | rfl | (congr 1; omega)

/-- **Path insertion.** The edge `u = lab a`, `v = lab b` at position `h` of chain `i₀` is replaced
by a band path from `a` to `b`. -/
theorem IsChainsOn.insertPD {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R : ℕ} {Lab Len : Multiset ℕ}
    (hC : IsChainsOn m π L c R Lab Len) {i₀ h : ℕ} (hi : i₀ < m) (hh : h < L i₀) (N : ℕ)
    {p : List BV} {a b : BV} {M : Multiset BV} {X D : Multiset ℤ} (hp : PD p a b M X D)
    (hu : c i₀ h = lab N a) (hv : c i₀ (h + 1) = lab N b) (huv : lab N a ≠ lab N b)
    (hM : ∀ w ∈ M, 0 ≤ w.2 ∧ w.2 ≤ N) (hX : ∀ s ∈ X, s ≤ N) :
    ∃ (Q : List ℕ) (Len' : Multiset ℕ), IsChainsOn m π (Function.update L i₀ (L i₀ + Q.length))
      (Function.update c i₀ (ins (c i₀) h Q)) R (Lab + Q) Len' ∧
      ↑Q + {lab N a} + {lab N b} = M.map (lab N) ∧
      Len' + {len s(lab N a, lab N b)} =
        Len + (X.map (fun s => ((N : ℤ) - s).toNat) + D.map Int.toNat) ∧
      p.map (lab N) = lab N a :: (Q ++ [lab N b]) := by
  obtain ⟨mid, rfl⟩ := hp.split (fun h' => huv (by rw [h']))
  obtain ⟨Len', hC', hL⟩ := hC.insert hi hh (mid.map (lab N))
  refine ⟨_, Len', hC', ?_, ?_, by simp⟩
  · rw [← hp.verts, Multiset.map_coe]
    simp only [List.map_cons, List.map_append, List.map_singleton, ← Multiset.cons_coe,
      ← Multiset.coe_add, Multiset.coe_singleton, ← Multiset.singleton_add]
    abel
  · rw [← hu, ← hv, hL, ← hp.sums, ← hp.diffs]
    congr 1
    rw [← lensL_PD N _ (fun w hw => hM w (by rw [← hp.verts]; exact Multiset.mem_coe.2 hw))
      (fun s hs => hX s (by rw [← hp.sums]; exact hs)), ← pathE_getD]
    have hseg : seg (lab N a) (mid.map (lab N)) (lab N b) =
        fun k => ((a :: (mid ++ [b])).map (lab N)).getD k 0 := by
      funext k
      simp only [seg, List.map_cons, List.map_append, List.map_singleton, List.map_nil]
    rw [hu, hv, hseg]
    congr 1
    simp

theorem IsChainsOn.cast {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ} {R : ℕ} {Lab Len Lab' Len' : Multiset ℕ}
    (h : IsChainsOn m π L c R Lab Len) (h1 : Lab = Lab') (h2 : Len = Len') :
    IsChainsOn m π L c R Lab' Len' := by
  subst h1 h2; exact h

/-- **Insertion of a family of band paths** at distinct chain edges. -/
theorem IsChainsOn.insertAll {R : ℕ} (N : ℕ) : ∀ (J : ℕ) {L : ℕ → ℕ} {c : ℕ → ℕ → ℕ}
    {Lab Len : Multiset ℕ} (i pos : ℕ → ℕ) (P : ℕ → List BV) (a b : ℕ → BV)
    (M : ℕ → Multiset BV) (X D : ℕ → Multiset ℤ), IsChainsOn m π L c R Lab Len →
    (∀ j < J, i j < m) → (∀ j < J, PD (P j) (a j) (b j) (M j) (X j) (D j)) →
    (∀ j < J, lab N (a j) ≠ lab N (b j)) → (∀ j < J, ∀ w ∈ M j, 0 ≤ w.2 ∧ w.2 ≤ N) →
    (∀ j < J, ∀ s ∈ X j, s ≤ N) →
    (∀ j < J, pos j < L (i j) ∧ c (i j) (pos j) = lab N (a j) ∧
      c (i j) (pos j + 1) = lab N (b j)) →
    (∀ j < J, ∀ j' < J, i j = i j' → pos j = pos j' → j = j') →
    ∃ (L' : ℕ → ℕ) (c' : ℕ → ℕ → ℕ) (Q : ℕ → List ℕ) (Len' : Multiset ℕ),
      IsChainsOn m π L' c' R (Lab + ∑ j ∈ Finset.range J, (Q j : Multiset ℕ)) Len' ∧
      (∀ j < J, ↑(Q j) + {lab N (a j)} + {lab N (b j)} = (M j).map (lab N)) ∧
      Len' + ∑ j ∈ Finset.range J, ({len s(lab N (a j), lab N (b j))} : Multiset ℕ) =
        Len + ∑ j ∈ Finset.range J,
          ((X j).map (fun s => ((N : ℤ) - s).toNat) + (D j).map Int.toNat) ∧
      ∀ i', L' i' = L i' + ∑ j ∈ Finset.range J, if i j = i' then (Q j).length else 0
  | 0, L, c, _, Len, _, _, _, _, _, _, _, _, hC, _, _, _, _, _, _, _ =>
    ⟨L, c, fun _ => [], Len, hC.cast (by simp) rfl, fun j hj => absurd hj (by omega),
      by simp, fun i' => by simp⟩
  | J + 1, L, c, Lab, Len, i, pos, P, a, b, M, X, D, hC, hi, hP, hne, hM, hX, hpos, hinj => by
    obtain ⟨hp0, hu0, hv0⟩ := hpos 0 (by omega)
    obtain ⟨Q₀, Len₁, hC₁, hQ₀, hL₁, -⟩ := hC.insertPD (hi 0 (by omega)) hp0 N (hP 0 (by omega))
      hu0 hv0 (hne 0 (by omega)) (hM 0 (by omega)) (hX 0 (by omega))
    let pos₁ : ℕ → ℕ := fun j =>
      if i (j + 1) = i 0 ∧ pos 0 < pos (j + 1) then pos (j + 1) + Q₀.length else pos (j + 1)
    have hne0 : ∀ j < J, i (j + 1) = i 0 → pos (j + 1) ≠ pos 0 := fun j hj hii hpp =>
      absurd (hinj (j + 1) (by omega) 0 (by omega) hii hpp) (by omega)
    have hpos₁ : ∀ j < J, pos₁ j < Function.update L (i 0) (L (i 0) + Q₀.length) (i (j + 1)) ∧
        Function.update c (i 0) (ins (c (i 0)) (pos 0) Q₀) (i (j + 1)) (pos₁ j) =
          lab N (a (j + 1)) ∧
        Function.update c (i 0) (ins (c (i 0)) (pos 0) Q₀) (i (j + 1)) (pos₁ j + 1) =
          lab N (b (j + 1)) := by
      intro j hj
      obtain ⟨hpj, huj, hvj⟩ := hpos (j + 1) (by omega)
      by_cases hii : i (j + 1) = i 0
      · have hsh := ins_shift (c (i 0)) (pos 0) Q₀ (hne0 j hj hii)
        have hp1 : pos₁ j = if pos 0 < pos (j + 1) then pos (j + 1) + Q₀.length else pos (j + 1) :=
          by simp only [pos₁, hii, true_and]
        rw [hii] at huj hvj hpj
        rw [hii, Function.update_self, Function.update_self, hp1, hsh.1, hsh.2, huj, hvj]
        refine ⟨?_, rfl, rfl⟩
        split_ifs <;> omega
      · have hp1 : pos₁ j = pos (j + 1) := by simp only [pos₁, hii, false_and, if_false]
        rw [Function.update_of_ne hii, Function.update_of_ne hii, hp1]
        exact ⟨hpj, huj, hvj⟩
    have hinj₁ : ∀ j < J, ∀ j' < J, i (j + 1) = i (j' + 1) → pos₁ j = pos₁ j' → j = j' := by
      intro j hj j' hj' hii hpp
      have key : pos (j + 1) = pos (j' + 1) := by
        by_cases h0 : i (j + 1) = i 0
        · have h0' : i (j' + 1) = i 0 := hii ▸ h0
          have n1 := hne0 j hj h0
          have n2 := hne0 j' hj' h0'
          simp only [pos₁, h0, h0', true_and] at hpp
          split_ifs at hpp <;> omega
        · have h0' : ¬ i (j' + 1) = i 0 := hii ▸ h0
          simpa only [pos₁, h0, h0', false_and, if_false] using hpp
      have := hinj (j + 1) (by omega) (j' + 1) (by omega) hii key
      omega
    obtain ⟨L', c', Q', Len', hC', hQ', hLen', hL'⟩ := IsChainsOn.insertAll N J
      (fun j => i (j + 1)) pos₁ (fun j => P (j + 1)) (fun j => a (j + 1)) (fun j => b (j + 1))
      (fun j => M (j + 1)) (fun j => X (j + 1)) (fun j => D (j + 1)) hC₁
      (fun j hj => hi _ (by omega)) (fun j hj => hP _ (by omega)) (fun j hj => hne _ (by omega))
      (fun j hj => hM _ (by omega)) (fun j hj => hX _ (by omega)) hpos₁ hinj₁
    refine ⟨L', c', cons0 Q₀ Q', Len', hC'.cast ?_ rfl, fun j hj => ?_, ?_, fun i' => ?_⟩
    · rw [Finset.sum_range_succ' _ J]
      simp only [cons0_succ, cons0_zero]
      abel
    · rcases j with _ | j
      · exact hQ₀
      · exact hQ' j (by omega)
    · rw [Finset.sum_range_succ' _ J, Finset.sum_range_succ' _ J]
      rw [show Len' + (∑ j ∈ Finset.range J, ({len s(lab N (a (j + 1)), lab N (b (j + 1)))} :
          Multiset ℕ) + {len s(lab N (a 0), lab N (b 0))}) =
          (Len' + ∑ j ∈ Finset.range J, ({len s(lab N (a (j + 1)), lab N (b (j + 1)))} :
            Multiset ℕ)) + {len s(lab N (a 0), lab N (b 0))} by abel, hLen']
      rw [show Len₁ + ∑ j ∈ Finset.range J, ((X (j + 1)).map (fun s => ((N : ℤ) - s).toNat) +
          (D (j + 1)).map Int.toNat) + {len s(lab N (a 0), lab N (b 0))} =
          (Len₁ + {len s(lab N (a 0), lab N (b 0))}) + ∑ j ∈ Finset.range J,
            ((X (j + 1)).map (fun s => ((N : ℤ) - s).toNat) + (D (j + 1)).map Int.toNat) by abel,
        hL₁]
      abel
    · rw [hL', Finset.sum_range_succ' _ J, Function.update_apply]
      simp only [cons0_succ, cons0_zero]
      split_ifs with h1 h2 h2
      · subst h1; omega
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring

end LargeTrees.BoundedSkeleton

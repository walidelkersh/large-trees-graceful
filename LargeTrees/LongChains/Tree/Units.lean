import LargeTrees.LongChains.Rows.GroupQuotas
import LargeTrees.LongChains.Tree.ShortChains
import LargeTrees.LongChains.Tree.UnitRuns
import LargeTrees.Reduction

/-!
# Classes 3/4: units of a tree

Root the tree at a vertex of the start `A` (closed under parents). `USplit G A X`: the vertices outside `A` split into paths `C x`, every path hangs with its first vertex on a vertex of `A` or on the last vertex of another path.
**`exists_units`**: with `D = 2W+1` and a constant `T` every path has one vertex, or `2(2d+1)` vertices (short, two packets), or between `T D` and `3 T D` vertices (long). Every branch vertex, every leaf and every vertex of a given set `Φ` is a path of its own, a path with more than one vertex carries exactly one other path, and there are few short paths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Paths outside the start. `e x false`, `e x true`: first and last vertex of `C x`. -/
structure USplit (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (X : Type) [Fintype X] where
  C : X → List (Fin n)
  e : X → Bool → Fin n
  up : X → Fin n ⊕ X
  rk : X → ℕ
  xf : ∀ x, ∃ l, C x = e x false :: l
  xl : ∀ x, ∃ l, C x = l ++ [e x true]
  path : ∀ x, (C x).Chain' G.Adj
  dec : ∀ x y, up x = .inr y → rk y < rk x
  lkA : ∀ x v, up x = .inl v → v ∈ A ∧ G.Adj v (e x false)
  lkX : ∀ x y, up x = .inr y → G.Adj (e y true) (e x false)
  verts : ∑ x, (C x : Multiset (Fin n)) + A.val = univ.val

/-! ### Lists of consecutive numbers -/

theorem pieces {V : Type} : ∀ (L : List ℕ) (c : ℕ → V), ∑ k : Fin L.length, (((List.range' (L.take k).sum (L.get k)).map c : List V) : Multiset V) = ((List.range L.sum).map c : List V)
  | [], c => by simp
  | a :: L, c => by
    have h1 := pieces L fun k => c (a + k)
    have h2 : ∑ k : Fin (a :: L).length, (((List.range' ((a :: L).take k).sum ((a :: L).get k)).map c : List V) : Multiset V) =
        (((List.range' 0 a).map c : List V) : Multiset V) + ∑ k : Fin L.length, (((List.range' (a + (L.take k).sum) (L.get k)).map c : List V) : Multiset V) :=
      (Fin.sum_univ_succ (n := L.length) fun k : Fin (L.length+1) => (((List.range' ((a :: L).take k).sum ((a :: L).get k)).map c : List V) : Multiset V)).trans
        (congrArg₂ _ rfl (sum_congr rfl fun k _ => by rw [Fin.val_succ, List.take_succ_cons, List.sum_cons]; rfl))
    have h3 : ∀ o s, (List.range' (a + o) s).map c = (List.range' o s).map fun k => c (a + k) := fun o s => by
      rw [← List.map_add_range', List.map_map]; rfl
    rw [h2, sum_congr rfl fun k _ => by rw [h3], h1, List.sum_cons, List.range_add, List.map_append, List.map_map, ← List.range_eq_range']
    rfl

theorem chain_rg {V : Type} {R : V → V → Prop} (c : ℕ → V) : ∀ s o, (∀ a, o ≤ a → a + 1 < o + s → R (c a) (c (a+1))) → ((List.range' o s).map c).Chain' R
  | 0, _, _ => List.chain'_nil
  | 1, _, _ => List.chain'_singleton _
  | s+2, o, h => List.chain'_cons.2 ⟨h o le_rfl (by omega), chain_rg c (s+1) (o+1) fun a h1 h2 => h a (by omega) (by omega)⟩

/-! ### Sizes of the paths -/

/-- **Sizes along one run.** The last path has one vertex; at most `C` paths are not long; a run with enough vertices begins with a long path. -/
theorem run_split {T : ℕ} (hT : 1 ≤ T) : ∃ C W₀ : ℕ, ∀ W ≥ W₀, ∀ ℓ, 1 ≤ ℓ → ∃ L : List ℕ, L.sum = ℓ ∧ (∃ L', L = L' ++ [1]) ∧ (∀ s ∈ L, s = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ s = 2*(2*d+1)) ∨ (T*(2*W+1) ≤ s ∧ s ≤ 3*(T*(2*W+1)))) ∧
    (univ.filter fun k : Fin L.length => L.get k < T*(2*W+1)).card ≤ C ∧ (T*(2*W+1) + 2 ≤ ℓ → ∃ a L', L = a :: L' ∧ T*(2*W+1) ≤ a) := by
  obtain ⟨C, W₀, h⟩ := short_split T
  refine ⟨C+1, W₀, fun W hW ℓ hℓ => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = T*(2*W+1) := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; exact Nat.mul_pos hT (by omega)
  rw [← hS]
  by_cases hl : S + 2 ≤ ℓ
  · have hq : 0 + 1 ≤ (ℓ-1)/(S+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    obtain ⟨a, h1, h2⟩ := split_sizes (T := S) (S := ℓ-1) (j := 0) S1 hq
    refine ⟨List.ofFn a ++ [1], by rw [List.sum_append, List.sum_ofFn, h1, List.sum_singleton]; omega, ⟨_, rfl⟩, fun s hs => ?_, ?_, fun _ => ?_⟩
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs; exact .inr (.inr (h2 i))
      · exact .inl (List.mem_singleton.1 hs)
    · refine le_trans (card_le_one.2 fun k hk k' hk' => ?_) (Nat.le_add_left 1 C)
      have key : ∀ k : Fin (List.ofFn a ++ [1]).length, (List.ofFn a ++ [1]).get k < S → k.1 = (ℓ-1)/(S+1) := fun k hk => by
        have hk2 : k.1 < (ℓ-1)/(S+1) + 1 := lt_of_lt_of_eq k.2 (by rw [List.length_append, List.length_ofFn]; rfl)
        refine by_contra fun hne => ?_
        have h3 : k.1 < (List.ofFn a).length := by
          rw [List.length_ofFn]; omega
        rw [List.get_eq_getElem, List.getElem_append_left h3, List.getElem_ofFn] at hk
        exact absurd hk (not_lt.2 (h2 _).1)
      exact Fin.ext ((key k (mem_filter.1 hk).2).trans (key k' (mem_filter.1 hk').2).symm)
    · obtain ⟨m, hm⟩ : ∃ m, (ℓ-1)/(S+1) = m+1 := ⟨_, (Nat.succ_pred_eq_of_pos hq).symm⟩
      revert a; rw [hm]; intro a _ h2
      exact ⟨a 0, List.ofFn (fun i => a i.succ) ++ [1], by rw [List.ofFn_succ]; rfl, (h2 0).1⟩
  · obtain ⟨L, h1, h2, h3⟩ := h W hW (ℓ-1) (by rw [← hS]; omega)
    refine ⟨L ++ [1], by rw [List.sum_append, h2, List.sum_singleton]; omega, ⟨_, rfl⟩, fun s hs => ?_, ?_, fun h4 => absurd h4 hl⟩
    · rcases List.mem_append.1 hs with hs | hs
      · exact (h3 s hs).imp_right .inl
      · exact .inl (List.mem_singleton.1 hs)
    · refine (card_filter_le _ _).trans ?_
      rw [card_univ, Fintype.card_fin, List.length_append, List.length_singleton]; omega

/-! ### Units of a tree -/

/-- First vertices of the runs: children of the start, children of branch vertices, the vertices of `Φ` and their children. -/
def brk {z : Fin n} (R : Prune.Rooted G z) (A Φ : Finset (Fin n)) : Finset (Fin n) := univ.filter fun v => v ∉ A ∧ (R.p v ∈ A ∨ (∃ w, w ∉ A ∧ w ≠ v ∧ R.p w = R.p v) ∨ v ∈ Φ ∨ R.p v ∈ Φ)

theorem last_one (L' : List ℕ) (k : Fin (L' ++ [1]).length) (h : k.1 + 1 = (L' ++ [1]).length) : (L' ++ [1]).get k = 1 := by
  have h1 : k.1 = L'.length := by have h2 : (L' ++ [1]).length = L'.length + 1 := by simp
                                  omega
  rw [List.get_eq_getElem]; simp [h1]

theorem take_sum (L : List ℕ) (k : Fin L.length) : (L.take (k.1+1)).sum = (L.take k).sum + L.get k := List.sum_take_succ L k k.2
theorem take_le (L : List ℕ) (m : ℕ) : (L.take m).sum ≤ L.sum := by
  have h := congrArg List.sum (List.take_append_drop m L)
  rw [List.sum_append] at h; omega

/-- **Units.** -/
theorem exists_units {T : ℕ} (hT : 1 ≤ T) : ∃ C₀ W₀ : ℕ, ∀ W ≥ W₀, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} (R : Prune.Rooted G z) {A : Finset (Fin n)} (Φ : Finset (Fin n)), z ∈ A →
    ∃ (X : Type) (_ : Fintype X) (U : USplit G A X),
      (∀ x, (U.C x).length = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ (U.C x).length = 2*(2*d+1)) ∨ (T*(2*W+1) ≤ (U.C x).length ∧ (U.C x).length ≤ 3*(T*(2*W+1)))) ∧
      (∀ x, (U.C x).length ≠ 1 → ∃ y, U.up y = .inr x ∧ ∀ y', U.up y' = .inr x → y' = y) ∧
      (∀ v ∈ Φ, v ∉ A → ∃ x, U.C x = [v]) ∧
      (univ.filter fun x => (U.C x).length < T*(2*W+1)).card ≤ C₀ * (brk R A Φ).card ∧
      (∀ x u, u ∈ U.C x → u ≠ U.e x false → u ≠ U.e x true → ∀ w ∉ A, G.Adj u w → w ∈ U.C x) ∧
      ∀ w : ℕ → Fin n, w 0 ∉ A → R.p (w 0) ∈ A → (∀ k ≤ T*(2*W+1), w (k+1) ∉ A ∧ w (k+1) ∉ brk R A Φ ∧ R.p (w (k+1)) = w k) → ∃ x, U.up x = .inl (R.p (w 0)) ∧ U.e x false = w 0 ∧ T*(2*W+1) ≤ (U.C x).length := by
  obtain ⟨C₀, W₀, h⟩ := run_split hT
  refine ⟨C₀, W₀, fun W hW {n G z} R {A} Φ hz => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = T*(2*W+1) := ⟨_, rfl⟩
  have S1 : 1 ≤ S := by rw [hS]; exact Nat.mul_pos hT (by omega)
  have h := h W hW
  rw [← hS] at h ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = brk R A Φ := ⟨_, rfl⟩
  have mF : ∀ v, v ∈ F ↔ v ∉ A ∧ (R.p v ∈ A ∨ (∃ w, w ∉ A ∧ w ≠ v ∧ R.p w = R.p v) ∨ v ∈ Φ ∨ R.p v ∈ Φ) := fun v => by rw [hF]; exact mem_filter.trans (and_iff_right (mem_univ _))
  rw [← hF]
  obtain ⟨ℓ, c, r1, r2, r3, r4, r5, r6⟩ := exists_runs R (F := F) hz (disjoint_left.2 fun v hv => ((mF v).1 hv).1) fun v hv hv' => by
    have h1 : ¬ (R.p v ∈ A ∨ (∃ w, w ∉ A ∧ w ≠ v ∧ R.p w = R.p v) ∨ v ∈ Φ ∨ R.p v ∈ Φ) := fun h => hv' ((mF v).2 ⟨hv, h⟩)
    refine ⟨fun h => h1 (.inl h), fun w hw e => by_contra fun hne => h1 (.inr (.inl ⟨w, hw, hne, e⟩))⟩
  have h' : ∀ i, ∃ L : List ℕ, i ∈ F → L.sum = ℓ i ∧ (∃ L', L = L' ++ [1]) ∧ (∀ s ∈ L, s = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ s = 2*(2*d+1)) ∨ (S ≤ s ∧ s ≤ 3*S)) ∧
      (univ.filter fun k : Fin L.length => L.get k < S).card ≤ C₀ ∧ (S + 2 ≤ ℓ i → ∃ a L', L = a :: L' ∧ S ≤ a) := fun i => by
    by_cases hi : i ∈ F
    · obtain ⟨L, hL⟩ := h (ℓ i) (r1 i hi).1; exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose L hL using h'
  have hg : ∀ w, ∃ i, w ∈ F → R.p w ∉ A → i ∈ F ∧ R.p w = c i (ℓ i - 1) := fun w => by
    by_cases hw : w ∈ F ∧ R.p w ∉ A
    · obtain ⟨i, h1, h2⟩ := r5 w hw.1 hw.2; exact ⟨i, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨w, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose pr hpr using hg
  -- places
  have Lp : ∀ i ∈ F, 0 < (L i).length := fun i hi => by obtain ⟨L', h1⟩ := (hL i hi).2.1; rw [h1, List.length_append, List.length_singleton]; omega
  have sp : ∀ i ∈ F, ∀ k : Fin (L i).length, 1 ≤ (L i).get k := fun i hi k => by
    rcases (hL i hi).2.2.1 _ (List.get_mem _ k) with h1 | ⟨d, -, -, -, h1⟩ | ⟨h1, -⟩ <;> omega
  have nx : ∀ i (k : Fin (L i).length), ((L i).take (k.1+1)).sum = ((L i).take k).sum + (L i).get k := fun i k => take_sum _ k
  have le : ∀ i ∈ F, ∀ m, ((L i).take m).sum ≤ ℓ i := fun i hi m => (take_le _ m).trans_eq (hL i hi).1
  have lst : ∀ i ∈ F, ∀ k : Fin (L i).length, k.1 + 1 = (L i).length → (L i).get k = 1 ∧ ((L i).take k).sum + 1 = ℓ i := fun i hi k hk => by
    have h1 : (L i).get k = 1 := by
      obtain ⟨L', e⟩ := (hL i hi).2.1
      revert k; rw [e]; exact fun k hk => last_one L' k hk
    refine ⟨h1, ?_⟩
    have h2 := nx i k
    rw [hk, List.take_length, (hL i hi).1, h1] at h2; exact h2.symm
  have nA : ∀ i ∈ F, ∀ k < ℓ i, c i k ∉ A := r2
  have adj : ∀ v, v ∉ A → G.Adj (R.p v) v := fun v hv => (R.step v fun e => hv (e ▸ hz)).symm
  have rkp : ∀ v, v ∉ A → Prune.rank G z (R.p v) < Prune.rank G z v := fun v hv => R.decrease v fun e => hv (e ▸ hz)
  have rkm : ∀ i ∈ F, ∀ b < ℓ i, ∀ a ≤ b, Prune.rank G z (c i a) ≤ Prune.rank G z (c i b) := fun i hi b => by
    induction b with
    | zero => intro _ a ha; rw [Nat.le_zero.1 ha]
    | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b+1) with h1 | h1
      · refine (ih (by omega) a (by omega)).trans ?_
        have h2 := rkp (c i (b+1)) (nA i hi _ hb)
        rw [((r1 i hi).2.2 b hb).1] at h2; exact h2.le
      · rw [show a = b+1 by omega]
  let X : Type := (i : {i // i ∈ F}) × Fin (L i.1).length
  let o : X → ℕ := fun x => ((L x.1.1).take x.2).sum
  let s : X → ℕ := fun x => (L x.1.1).get x.2
  have s1 : ∀ x : X, 1 ≤ s x := fun x => sp _ x.1.2 _
  have os : ∀ x : X, o x + s x ≤ ℓ x.1.1 := fun x => by
    have h1 := le _ x.1.2 (x.2.1+1); rw [nx] at h1; exact h1
  let up : X → Fin n ⊕ X := fun x => if x.2.1 = 0 then (if hA : R.p x.1.1 ∈ A then .inl (R.p x.1.1) else .inr ⟨⟨pr x.1.1, (hpr _ x.1.2 hA).1⟩, ⟨(L (pr x.1.1)).length - 1, Nat.sub_lt (Lp _ (hpr _ x.1.2 hA).1) one_pos⟩⟩) else .inr ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
  -- the unit above
  have upA : ∀ x v, up x = .inl v → x.2.1 = 0 ∧ v = R.p x.1.1 ∧ v ∈ A := fun x v h => by
    simp only [up] at h
    split_ifs at h with h1 h2
    exact ⟨h1, (Sum.inl.inj h).symm, Sum.inl.inj h ▸ h2⟩
  have upX : ∀ x y, up x = .inr y → (x.2.1 = 0 ∧ R.p x.1.1 ∉ A ∧ R.p x.1.1 = c y.1.1 (ℓ y.1.1 - 1) ∧ y.2.1 + 1 = (L y.1.1).length) ∨ (x.1 = y.1 ∧ x.2.1 = y.2.1 + 1) := fun x y h => by
    simp only [up] at h
    split_ifs at h with h1 h2
    · have h3 := Sum.inr.inj h; subst h3
      exact .inl ⟨h1, h2, (hpr _ x.1.2 h2).2, Nat.sub_add_cancel (Lp _ (hpr _ x.1.2 h2).1)⟩
    · have h3 := Sum.inr.inj h; subst h3
      exact .inr ⟨rfl, by show x.2.1 = x.2.1 - 1 + 1; omega⟩
  have o0 : ∀ x : X, x.2.1 = 0 → o x = 0 := fun x h => by show ((L x.1.1).take x.2.1).sum = 0; rw [h]; rfl
  have oS : ∀ x y : X, x.1 = y.1 → x.2.1 = y.2.1 + 1 → o x = o y + s y := fun ⟨i, k⟩ ⟨j, l⟩ e h => by
    obtain rfl : i = j := e
    show ((L i.1).take k.1).sum = _; rw [show k.1 = l.1 + 1 from h]; exact nx _ l
  have oL : ∀ x : X, x.2.1 + 1 = (L x.1.1).length → s x = 1 ∧ o x + 1 = ℓ x.1.1 := fun x h => lst _ x.1.2 _ h
  -- link to the unit above
  have lk : ∀ x y, up x = .inr y → c x.1.1 (o x) ∉ A ∧ R.p (c x.1.1 (o x)) = c y.1.1 (o y + s y - 1) := fun x y h => by
    have p2 := s1 x; have p3 := os x; have p4 := s1 y; have p5 := os y
    refine ⟨nA _ x.1.2 _ (by omega), ?_⟩
    rcases upX x y h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · obtain ⟨h5, h6⟩ := oL y h4
      rw [o0 x h1, (r1 _ x.1.2).2.1, h3]; congr 1; omega
    · have h3 := oS x y h1 h2
      have h4 := ((r1 _ x.1.2).2.2 (o x - 1) (by omega)).1
      rw [show o x - 1 + 1 = o x by omega] at h4
      rw [h4, ← h1]; congr 1; omega
  let U : USplit G A X :=
    { C := fun x => (List.range' (o x) (s x)).map (c x.1.1)
      e := fun x σ => c x.1.1 (if σ then o x + s x - 1 else o x)
      up := up
      rk := fun x => Prune.rank G z (c x.1.1 (o x))
      xf := fun x => by
        obtain ⟨t, ht⟩ : ∃ t, s x = t+1 := ⟨s x - 1, by have := s1 x; omega⟩
        rw [ht]; exact ⟨_, rfl⟩
      xl := fun x => by
        obtain ⟨t, ht⟩ : ∃ t, s x = t+1 := ⟨s x - 1, by have := s1 x; omega⟩
        refine ⟨(List.range' (o x) t).map (c x.1.1), ?_⟩
        rw [ht, List.range'_concat, List.map_append, List.map_singleton]
        show _ ++ [c x.1.1 (o x + 1*t)] = _ ++ [c x.1.1 (o x + (t+1) - 1)]
        rw [show o x + 1*t = o x + (t+1) - 1 by omega]
      path := fun x => chain_rg _ _ _ fun a h1 h2 => by
        have h3 := os x
        have h4 := (r1 _ x.1.2).2.2 a (by omega)
        have h5 := adj _ (nA _ x.1.2 (a+1) (by omega))
        rw [h4.1] at h5; exact h5
      dec := fun x y h => by
        obtain ⟨h1, h2⟩ := lk x y h
        have h3 := rkp _ h1
        rw [h2] at h3
        exact (rkm _ y.1.2 _ (by have := os y; have := s1 y; omega) (o y) (by have := s1 y; omega)).trans_lt h3
      lkA := fun x v h => by
        obtain ⟨h1, h2, h3⟩ := upA x v h
        refine ⟨h3, ?_⟩
        show G.Adj v (c x.1.1 (o x))
        rw [o0 x h1, (r1 _ x.1.2).2.1, h2]; exact adj _ ((mF _).1 x.1.2).1
      lkX := fun x y h => by
        obtain ⟨h1, h2⟩ := lk x y h
        have h3 := adj _ h1; rw [h2] at h3; exact h3
      verts := by
        have e1 : ∑ x : X, (((List.range' (o x) (s x)).map (c x.1.1) : List (Fin n)) : Multiset (Fin n)) = ∑ i : {i // i ∈ F}, (((List.range (ℓ i.1)).map (c i.1) : List (Fin n)) : Multiset (Fin n)) := by
          rw [Fintype.sum_sigma]
          exact sum_congr rfl fun i _ => (pieces (L i.1) (c i.1)).trans (by rw [(hL _ i.2).1])
        have e2 : ∀ i, (((List.range (ℓ i)).map (c i) : List (Fin n)) : Multiset (Fin n)) = ∑ k ∈ range (ℓ i), {c i k} := fun i => by
          have h1 : (((List.range (ℓ i)).map (c i) : List (Fin n)) : Multiset (Fin n)) = (range (ℓ i)).val.map (c i) := rfl
          rw [h1, ← sum_multiset_singleton (range (ℓ i))]
          exact (map_sum (Multiset.mapAddMonoidHom (c i)) _ _).trans (sum_congr rfl fun k _ => Multiset.map_singleton _ _)
        have e3 : (∑ i ∈ F, ∑ k ∈ range (ℓ i), ({c i k} : Multiset (Fin n))) = (univ \ A).val := by
          rw [sum_sigma', ← sum_multiset_singleton (univ \ A)]
          refine sum_bij (fun p _ => c p.1 p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_) (fun v hv => ?_) fun _ _ => rfl
          · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
            exact mem_sdiff.2 ⟨mem_univ _, nA _ h1 _ (mem_range.1 h2)⟩
          · obtain ⟨h1, h2⟩ := mem_sigma.1 hp; obtain ⟨h1', h2'⟩ := mem_sigma.1 hp'
            obtain ⟨h3, h4⟩ := r4 _ h1 _ h1' _ (mem_range.1 h2) _ (mem_range.1 h2') e
            exact Sigma.ext h3 (heq_of_eq h4)
          · obtain ⟨i, h1, k, h2, h3⟩ := r3 v (mem_sdiff.1 hv).2
            exact ⟨⟨i, k⟩, mem_sigma.2 ⟨h1, mem_range.2 h2⟩, h3⟩
        rw [e1, sum_congr rfl fun i _ => e2 i.1, sum_coe_sort F fun i => ∑ k ∈ range (ℓ i), ({c i k} : Multiset (Fin n)), e3, ← sum_multiset_singleton (univ \ A), ← sum_multiset_singleton A, sum_sdiff (subset_univ A), sum_multiset_singleton] }
  have lenC : ∀ x, (U.C x).length = s x := fun x => by show ((List.range' (o x) (s x)).map (c x.1.1)).length = _; rw [List.length_map, List.length_range']
  refine ⟨X, inferInstance, U, fun x => ?_, fun x hx => ?_, fun v hv hvA => ?_, ?_, ?_, fun w w0 w1 hw => ?_⟩
  · rw [lenC]; exact (hL _ x.1.2).2.2.1 _ (List.get_mem _ x.2)
  · rw [lenC] at hx
    have h1 : x.2.1 + 1 < (L x.1.1).length := by
      have := x.2.2
      refine lt_of_le_of_ne this fun h1 => hx (oL x h1).1
    refine ⟨⟨x.1, ⟨x.2.1+1, h1⟩⟩, ?_, fun y' hy' => ?_⟩
    · show up (⟨x.1, ⟨x.2.1+1, h1⟩⟩ : X) = _
      simp only [up]; rw [if_neg (Nat.succ_ne_zero _)]; rfl
    · rcases upX y' x hy' with ⟨-, -, -, h2⟩ | ⟨h2, h3⟩
      · omega
      · obtain ⟨i, k⟩ := y'
        obtain rfl : i = x.1 := h2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h3))
  · have hvF : v ∈ F := (mF v).2 ⟨hvA, .inr (.inr (.inl hv))⟩
    have h1 : ℓ v = 1 := by
      refine by_contra fun hne => ?_
      have h2 : 0 + 1 < ℓ v := lt_of_le_of_ne (r1 v hvF).1 (Ne.symm hne)
      obtain ⟨h3, h4⟩ := (r1 v hvF).2.2 0 h2
      rw [(r1 v hvF).2.1] at h3
      exact h4 ((mF _).2 ⟨nA _ hvF _ h2, .inr (.inr (.inr (by rw [h3]; exact hv)))⟩)
    let x : X := ⟨⟨v, hvF⟩, ⟨0, Lp v hvF⟩⟩
    have h2 := os x; have h3 := s1 x
    have h4 : o x = 0 := o0 x rfl
    have h5 : s x = 1 := by have h2 : o x + s x ≤ ℓ v := h2; omega
    refine ⟨x, ?_⟩
    show (List.range' (o x) (s x)).map (c v) = [v]
    rw [h4, h5]; show [c v 0] = [v]; rw [(r1 v hvF).2.1]
  · refine (card_le_mul_card_image_of_maps_to (t := (univ : Finset {i // i ∈ F})) (f := fun x : X => x.1) (fun _ _ => mem_univ _) C₀ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_coe])
    refine le_trans (card_le_card (t := (univ.filter fun k : Fin (L i.1).length => (L i.1).get k < S).image fun k => (⟨i, k⟩ : X)) fun x hx => ?_) (card_image_le.trans (hL _ i.2).2.2.2.1)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    subst h2
    have h3 := (mem_filter.1 h1).2
    rw [lenC] at h3
    exact mem_image.2 ⟨x.2, mem_filter.2 ⟨mem_univ _, h3⟩, rfl⟩
  · intro x u hu huf hut w hwA hadj
    change u ∈ (List.range' (o x) (s x)).map (c x.1.1) at hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_range'_1] at ht
    have hto : o x < t := lt_of_le_of_ne ht.1 fun e => huf (show c x.1.1 t = c x.1.1 (o x) by rw [e])
    have hts : t + 1 < o x + s x := lt_of_le_of_ne (by omega) fun e => hut (show c x.1.1 t = c x.1.1 (o x + s x - 1) by congr 1; omega)
    have hℓ := os x
    have h1 := ((r1 _ x.1.2).2.2 (t - 1) (by omega)).1
    rw [show t - 1 + 1 = t by omega] at h1
    have h2 := (r1 _ x.1.2).2.2 t (by omega)
    change w ∈ (List.range' (o x) (s x)).map (c x.1.1)
    rcases R.all hadj with hpw | hpw
    · refine List.mem_map.2 ⟨t - 1, (List.mem_range'_1).2 ⟨by omega, by omega⟩, by rw [← hpw, h1]⟩
    · refine List.mem_map.2 ⟨t + 1, (List.mem_range'_1).2 ⟨by omega, by omega⟩, ?_⟩
      by_contra hne
      exact h2.2 ((mF _).2 ⟨nA _ x.1.2 (t + 1) (by omega), .inr (.inl ⟨w, hwA, Ne.symm hne, hpw.trans h2.1.symm⟩)⟩)
  · have hF0 : w 0 ∈ F := (mF _).2 ⟨w0, .inl w1⟩
    have h1 : ∀ k ≤ S+1, k < ℓ (w 0) ∧ c (w 0) k = w k := fun k => by
      induction k with
      | zero => exact fun _ => ⟨(r1 _ hF0).1, (r1 _ hF0).2.1⟩
      | succ k ih =>
        intro hk
        obtain ⟨h2, h3⟩ := ih (by omega)
        obtain ⟨h4, h5, h6⟩ := hw k (by omega)
        obtain ⟨i, hi, k', hk', h7⟩ := r3 _ h4
        obtain ⟨k'', rfl⟩ : ∃ k'', k' = k''+1 := by
          rcases k' with _ | k'
          · rw [(r1 i hi).2.1] at h7; exact absurd (h7 ▸ hi) h5
          · exact ⟨_, rfl⟩
        have h8 := ((r1 i hi).2.2 k'' hk').1
        rw [h7, h6, ← h3] at h8
        obtain ⟨h9, h10⟩ := r4 _ hF0 _ hi _ h2 _ (by omega) h8
        subst h9; subst h10; exact ⟨hk', h7⟩
    obtain ⟨a, L', h2, h3⟩ := (hL _ hF0).2.2.2.2 (h1 (S+1) le_rfl).1
    let x : X := ⟨⟨w 0, hF0⟩, ⟨0, Lp _ hF0⟩⟩
    have h4 : o x = 0 := o0 x rfl
    refine ⟨x, ?_, ?_, ?_⟩
    · show up x = _
      simp only [up]; rw [if_pos (show x.2.1 = 0 from rfl), dif_pos (show R.p x.1.1 ∈ A from w1)]
    · show c (w 0) (o x) = w 0; rw [h4]; exact (r1 _ hF0).2.1
    · rw [lenC]
      have h5 : ∀ (M : List ℕ) (hM : 0 < M.length), M = a :: L' → M.get ⟨0, hM⟩ = a := fun M hM e => by subst e; rfl
      show S ≤ (L (w 0)).get ⟨0, _⟩
      rw [h5 _ _ h2]; exact h3

/-- **Few runs.** `K`: vertices of `A` with a neighbour outside. -/
theorem brk_card {z : Fin n} (hG : G.IsTree) (R : Prune.Rooted G z) {A K : Finset (Fin n)} (Φ : Finset (Fin n)) (hz : z ∈ A) (hK : ∀ v ∉ A, R.p v ∈ A → R.p v ∈ K) : (brk R A Φ).card ≤ 2*m G + 2*K.card + 3*Φ.card := by
  have ad : ∀ v ∉ A, G.Adj (R.p v) v := fun v hv => (R.step v fun h => hv (h ▸ hz)).symm
  have h1 : brk R A Φ ⊆ Φ ∪ (skel G ∪ (K ∪ Φ)).biUnion fun w => G.neighborFinset w := fun v hv => by
    obtain ⟨-, hA, h⟩ := mem_filter.1 hv
    have key : R.p v ∈ skel G ∪ (K ∪ Φ) → v ∈ Φ ∪ (skel G ∪ (K ∪ Φ)).biUnion fun w => G.neighborFinset w := fun h =>
      mem_union_right _ (mem_biUnion.2 ⟨_, h, (G.mem_neighborFinset _ _).2 (ad v hA)⟩)
    rcases h with h | ⟨w, hw, hne, e⟩ | h | h
    · exact key (mem_union_right _ (mem_union_left _ (hK v hA h)))
    · by_cases hp : R.p v ∈ A
      · exact key (mem_union_right _ (mem_union_left _ (hK v hA hp)))
      · refine key (mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun h2 => ?_⟩))
        have h3 : ({v, w, R.p (R.p v)} : Finset (Fin n)) ⊆ G.neighborFinset (R.p v) := fun x hx => by
          rw [G.mem_neighborFinset]
          rcases mem_insert.1 hx with rfl | hx
          · exact ad _ hA
          rcases mem_insert.1 hx with rfl | hx
          · rw [← e]; exact ad _ hw
          · rw [mem_singleton.1 hx]; exact (ad _ hp).symm
        have h4 := card_le_card h3
        have up : ∀ y ∉ A, R.p y = R.p v → y ≠ R.p (R.p v) := fun y hy e1 e2 => by
          have := R.decrease (R.p v) fun h => hp (by rw [h]; exact hz)
          have h5 := R.decrease y fun h => hy (by rw [h]; exact hz)
          rw [e1] at h5; rw [e2] at h5; omega
        rw [G.card_neighborFinset_eq_degree, h2, card_insert_of_not_mem, card_insert_of_not_mem, card_singleton] at h4
        · omega
        · rw [mem_singleton]; exact up w hw e
        · rw [mem_insert, mem_singleton]; exact not_or.2 ⟨hne.symm, up v hA rfl⟩
    · exact mem_union_left _ h
    · exact key (mem_union_right _ (mem_union_right _ h))
  have h2 : ∑ w ∈ skel G ∪ (K ∪ Φ), G.degree w ≤ 2*m G + 2*(K.card + Φ.card) := by
    rw [← skel_degree_sum hG, ← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
    refine add_le_add_left ?_ _
    have h5 : ∀ w ∈ (K ∪ Φ) \ skel G, G.degree w = 2 := fun w hw => by_contra fun h => (mem_sdiff.1 hw).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [sum_const_nat h5, mul_comm]
    exact Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans (card_union_le _ _))
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 : ((skel G ∪ (K ∪ Φ)).biUnion fun w => G.neighborFinset w).card ≤ ∑ w ∈ skel G ∪ (K ∪ Φ), G.degree w := card_biUnion_le.trans (sum_le_sum fun w _ => (G.card_neighborFinset_eq_degree w).le)
  omega

end LargeTrees.LongChains

import Mathlib

/-!
# Anchor: greedy selection of `ℓ`-paths, and sorting by weight

Rooted tree on `0..s-1` given by a parent array `par` with `par v < v` for `1 ≤ v < s`.
Nothing is assumed about `par 0`.

* `greedy_select`: from a parent-closed covered set `I ∋ 0`, pick pairwise disjoint downward
  paths `σ k 0, …, σ k (ℓ-1)` outside `I`, each hanging from `I` or an earlier path, until every
  uncovered vertex is fewer than `ℓ` steps below the covered set `cov I R ℓ σ`.
* `top par C v`: the first member of `C` on the ancestor chain of `v` (`top_spec`, `top_eq`).
* `weight_le`: the paths together with the uncovered vertices hanging from them (`Tf`) fit in `s`.
* `sort_weight`: a permutation of `range R` putting weights in nondecreasing order, whose prefix
  averages are at most the total average (`prefix_avg_le`).
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

/-- The covered set after selecting the paths `σ 0, …, σ (R-1)` of length `ℓ`. -/
def cov (I : Finset ℕ) (R ℓ : ℕ) (σ : ℕ → ℕ → ℕ) : Finset ℕ :=
  I ∪ (range R ×ˢ range ℓ).image fun x => σ x.1 x.2

theorem mem_cov {I : Finset ℕ} {R ℓ : ℕ} {σ : ℕ → ℕ → ℕ} {v : ℕ} :
    v ∈ cov I R ℓ σ ↔ v ∈ I ∨ ∃ k < R, ∃ i < ℓ, σ k i = v := by
  simp [cov, and_assoc]

theorem par_iter (par : ℕ → ℕ) (n x : ℕ) : par (par^[n] x) = par^[n + 1] x :=
  (Function.iterate_succ_apply' par n x).symm

section Tree

variable {par : ℕ → ℕ} {s : ℕ}

theorem reach_zero (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {v : ℕ} (hv : v < s) :
    ∃ m, par^[m] v = 0 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact ⟨0, rfl⟩
    · obtain ⟨m, hm⟩ := ih (par v) (hpar v hpos hv) ((hpar v hpos hv).trans hv)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

/-- First hit of a set containing `0` on the ancestor chain. -/
theorem first_hit (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {C : Finset ℕ} (h0 : 0 ∈ C)
    {v : ℕ} (hv : v < s) : ∃ m, par^[m] v ∈ C ∧ ∀ e < m, par^[e] v ∉ C := by
  classical
  have hex : ∃ m, par^[m] v ∈ C := by
    obtain ⟨m, hm⟩ := reach_zero hpar hv
    exact ⟨m, hm ▸ h0⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun e he => Nat.find_min hex he⟩

theorem iter_lt (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {C : Finset ℕ} (h0 : 0 ∈ C)
    {v : ℕ} (hv : v < s) {e : ℕ} (h : ∀ e' < e, par^[e'] v ∉ C) : par^[e] v < s := by
  induction e with
  | zero => exact hv
  | succ e ih =>
    have h1 := ih fun e' he' => h e' (by omega)
    have h2 : par^[e] v ≠ 0 := fun h' => h e (by omega) (h' ▸ h0)
    rw [← par_iter]
    exact (hpar _ (Nat.pos_of_ne_zero h2) h1).trans h1

theorem iter_step (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {C : Finset ℕ} (h0 : 0 ∈ C)
    {v : ℕ} (hv : v < s) {e : ℕ} (h : ∀ e' ≤ e, par^[e'] v ∉ C) :
    par^[e + 1] v < par^[e] v := by
  have h1 := iter_lt hpar h0 hv fun e' he' => h e' he'.le
  have h2 : par^[e] v ≠ 0 := fun h' => h e le_rfl (h' ▸ h0)
  rw [← par_iter]
  exact hpar _ (Nat.pos_of_ne_zero h2) h1

theorem iter_inj (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {C : Finset ℕ} (h0 : 0 ∈ C)
    {v ℓ a b : ℕ} (hv : v < s) (hl : ∀ e < ℓ, par^[e] v ∉ C) (ha : a < ℓ) (hb : b < ℓ)
    (hab : par^[a] v = par^[b] v) : a = b := by
  have key : ∀ a c, a + c + 1 < ℓ + 1 → par^[a + c + 1] v < par^[a] v := by
    intro a c
    induction c with
    | zero => intro h; exact iter_step hpar h0 hv fun e' he' => hl e' (by omega)
    | succ c ih =>
      intro h
      exact (iter_step hpar h0 hv fun e' he' => hl e' (by omega)).trans (ih (by omega))
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hab (key a c (by omega)).ne'
  · exact h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hab (key b c (by omega)).ne

/-- **Greedy selection of `ℓ`-paths.** Path `k` is `σ k 0, …, σ k (ℓ-1)`, top-down. -/
theorem greedy_select (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (I : Finset ℕ) (h0 : 0 ∈ I) (hIs : I ⊆ range s) (hcl : ∀ v ∈ I, v ≠ 0 → par v ∈ I) :
    ∃ (R : ℕ) (σ : ℕ → ℕ → ℕ),
      (∀ k < R, ∀ i < ℓ, σ k i < s ∧ σ k i ∉ I) ∧
      (∀ k < R, ∀ i < ℓ, ∀ k' < R, ∀ i' < ℓ, σ k i = σ k' i' → k = k' ∧ i = i') ∧
      (∀ k < R, ∀ i, i + 1 < ℓ → par (σ k (i + 1)) = σ k i) ∧
      (∀ k < R, par (σ k 0) ∈ I ∨ ∃ k' < k, ∃ i < ℓ, par (σ k 0) = σ k' i) ∧
      (∀ v < s, v ∉ cov I R ℓ σ →
        ∃ d < ℓ, par^[d + 1] v ∈ cov I R ℓ σ ∧ ∀ e ≤ d, par^[e] v ∉ cov I R ℓ σ) ∧
      ((∃ v < s, ∀ e < ℓ, par^[e] v ∉ I) → 1 ≤ R) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (range s \ I).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  by_cases hex : ∃ v < s, ∀ e < ℓ, par^[e] v ∉ I
  swap
  · -- nothing long is left: stop with `R = 0`
    have hc : cov I 0 ℓ (fun _ _ => 0) = I := by simp [cov]
    refine ⟨0, fun _ _ => 0, by simp, by simp, by simp, by simp, ?_, fun h => absurd h hex⟩
    rw [hc]
    intro v hv hvI
    obtain ⟨m, hm, hmin⟩ := first_hit hpar h0 hv
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by
      have : m ≠ 0 := by rintro rfl; exact hvI hm
      omega⟩
    refine ⟨d, ?_, hm, fun e he => hmin e (by omega)⟩
    by_contra hd
    exact hex ⟨v, hv, fun e he => hmin e (by omega)⟩
  -- the bottom `u` of the topmost `ℓ` uncovered vertices above some long chain
  obtain ⟨v, hv, hvI⟩ := hex
  obtain ⟨m, hm, hmin⟩ := first_hit hpar h0 hv
  have hlm : ℓ ≤ m := by
    by_contra h
    exact hvI m (by omega) hm
  obtain ⟨u, hu1, hu2, hus⟩ :
      ∃ u, par^[ℓ] u ∈ I ∧ (∀ e < ℓ, par^[e] u ∉ I) ∧ u < s := by
    have hiter : ∀ e, par^[e] (par^[m - ℓ] v) = par^[e + (m - ℓ)] v := fun e =>
      (Function.iterate_add_apply par e (m - ℓ) v).symm
    refine ⟨par^[m - ℓ] v, ?_, fun e he => ?_, iter_lt hpar h0 hv fun e he => hmin e (by omega)⟩
    · rw [hiter, show ℓ + (m - ℓ) = m by omega]
      exact hm
    · rw [hiter]
      exact hmin _ (by omega)
  have hps : ∀ e < ℓ, par^[e] u < s := fun e he =>
    iter_lt hpar h0 hus fun e' he' => hu2 e' (by omega)
  obtain ⟨I', hmemI'⟩ : ∃ I' : Finset ℕ, ∀ x, x ∈ I' ↔ x ∈ I ∨ ∃ e < ℓ, par^[e] u = x :=
    ⟨I ∪ (range ℓ).image fun e => par^[e] u, fun x => by simp⟩
  have h0' : 0 ∈ I' := (hmemI' 0).2 (Or.inl h0)
  have hI's : I' ⊆ range s := by
    intro x hx
    rcases (hmemI' x).1 hx with hx | ⟨e, he, rfl⟩
    · exact hIs hx
    · exact mem_range.2 (hps e he)
  have hcl' : ∀ x ∈ I', x ≠ 0 → par x ∈ I' := by
    intro x hx hx0
    rw [hmemI'] at hx ⊢
    rcases hx with hx | ⟨e, he, rfl⟩
    · exact Or.inl (hcl x hx hx0)
    · rw [par_iter par]
      by_cases he' : e + 1 < ℓ
      · exact Or.inr ⟨e + 1, he', rfl⟩
      · left
        rw [show e + 1 = ℓ by omega]
        exact hu1
  have hII' : I ⊆ I' := fun x hx => (hmemI' x).2 (Or.inl hx)
  have hlt : (range s \ I').card < n := by
    rw [← hn]
    apply card_lt_card
    rw [ssubset_iff_of_subset (sdiff_subset_sdiff subset_rfl hII')]
    exact ⟨u, mem_sdiff.2 ⟨mem_range.2 hus, hu2 0 hℓ⟩,
      fun h => (mem_sdiff.1 h).2 ((hmemI' u).2 (Or.inr ⟨0, hℓ, rfl⟩))⟩
  obtain ⟨R', σ', h1, h2, h3, h4, h5, -⟩ := ih _ hlt I' h0' hI's hcl' rfl
  -- new path first, then the paths for `I'`
  obtain ⟨σ, hσ0, hσS⟩ : ∃ σ : ℕ → ℕ → ℕ,
      (∀ i, σ 0 i = par^[ℓ - 1 - i] u) ∧ ∀ k i, σ (k + 1) i = σ' k i :=
    ⟨fun k i => if k = 0 then par^[ℓ - 1 - i] u else σ' (k - 1) i, fun i => if_pos rfl,
      fun k i => by simp⟩
  have hu0 : ∀ i < ℓ, par^[ℓ - 1 - i] u ∈ I' := fun i hi =>
    (hmemI' _).2 (Or.inr ⟨ℓ - 1 - i, by omega, rfl⟩)
  have hcov : cov I (R' + 1) ℓ σ = cov I' R' ℓ σ' := by
    ext x
    rw [mem_cov, mem_cov, hmemI']
    constructor
    · rintro (hx | ⟨k, hk, i, hi, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · rcases k with _ | k
        · exact Or.inl (Or.inr ⟨ℓ - 1 - i, by omega, (hσ0 i).symm⟩)
        · exact Or.inr ⟨k, by omega, i, hi, (hσS k i).symm⟩
    · rintro ((hx | ⟨e, he, rfl⟩) | ⟨k, hk, i, hi, rfl⟩)
      · exact Or.inl hx
      · refine Or.inr ⟨0, by omega, ℓ - 1 - e, by omega, ?_⟩
        rw [hσ0, show ℓ - 1 - (ℓ - 1 - e) = e by omega]
      · exact Or.inr ⟨k + 1, by omega, i, hi, hσS k i⟩
  refine ⟨R' + 1, σ, ?_, ?_, ?_, ?_, by rw [hcov]; exact h5, fun _ => by omega⟩
  · intro k hk i hi
    rcases k with _ | k
    · rw [hσ0]
      exact ⟨hps _ (by omega), hu2 _ (by omega)⟩
    · rw [hσS]
      obtain ⟨a, b⟩ := h1 k (by omega) i hi
      exact ⟨a, fun h => b (hII' h)⟩
  · intro k hk i hi k' hk' i' hi' heq
    rcases k with _ | k <;> rcases k' with _ | k'
    · rw [hσ0, hσ0] at heq
      have := iter_inj hpar h0 hus hu2 (by omega) (by omega) heq
      exact ⟨rfl, by omega⟩
    · rw [hσ0, hσS] at heq
      exact ((h1 k' (by omega) i' hi').2 (heq ▸ hu0 i hi)).elim
    · rw [hσ0, hσS] at heq
      exact ((h1 k (by omega) i hi).2 (heq ▸ hu0 i' hi')).elim
    · rw [hσS, hσS] at heq
      obtain ⟨a, b⟩ := h2 k (by omega) i hi k' (by omega) i' hi' heq
      exact ⟨by omega, b⟩
  · intro k hk i hi
    rcases k with _ | k
    · rw [hσ0, hσ0, par_iter par, show ℓ - 1 - (i + 1) + 1 = ℓ - 1 - i by omega]
    · rw [hσS, hσS]
      exact h3 k (by omega) i hi
  · intro k hk
    rcases k with _ | k
    · left
      rw [hσ0, par_iter par, show ℓ - 1 - 0 + 1 = ℓ by omega]
      exact hu1
    · rw [hσS]
      rcases h4 k (by omega) with h | ⟨k', hk', i, hi, h⟩
      · rcases (hmemI' _).1 h with h | ⟨e, he, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨0, by omega, ℓ - 1 - e, by omega, ?_⟩
          rw [hσ0, ← h, show ℓ - 1 - (ℓ - 1 - e) = e by omega]
      · exact Or.inr ⟨k' + 1, by omega, i, hi, by rw [hσS]; exact h⟩

open Classical in
/-- The first member of `C` on the ancestor chain of `v` (`v` itself when `v ∈ C`). -/
noncomputable def top (par : ℕ → ℕ) (C : Finset ℕ) (v : ℕ) : ℕ :=
  if h : ∃ m, par^[m] v ∈ C then par^[Nat.find h] v else v

theorem top_eq {C : Finset ℕ} {v m : ℕ} (hm : par^[m] v ∈ C)
    (hmin : ∀ e < m, par^[e] v ∉ C) : top par C v = par^[m] v := by
  have h : ∃ m, par^[m] v ∈ C := ⟨m, hm⟩
  rw [top, dif_pos h, (Nat.find_eq_iff h).2 ⟨hm, hmin⟩]

/-- Spec of `top`: for `v < s` and `0 ∈ C`, `top` is the first hit of `C` going up from `v`. -/
theorem top_spec (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {C : Finset ℕ} (h0 : 0 ∈ C)
    {v : ℕ} (hv : v < s) :
    ∃ m, top par C v = par^[m] v ∧ par^[m] v ∈ C ∧ ∀ e < m, par^[e] v ∉ C := by
  obtain ⟨m, hm, hmin⟩ := first_hit hpar h0 hv
  exact ⟨m, top_eq hm hmin, hm, hmin⟩

end Tree

open Classical in
/-- Uncovered vertices `v < s` whose first covered ancestor lies on path `k`. -/
noncomputable def Tf (par : ℕ → ℕ) (s ℓ R : ℕ) (I : Finset ℕ) (σ : ℕ → ℕ → ℕ) (k : ℕ) :
    Finset ℕ :=
  (range s).filter fun v => v ∉ cov I R ℓ σ ∧ ∃ i < ℓ, top par (cov I R ℓ σ) v = σ k i

/-- **Weights.** Paths and the uncovered vertices hanging from them are disjoint in `range s`.
Needs only items 1–2 of `greedy_select`. -/
theorem weight_le {par : ℕ → ℕ} {s ℓ R : ℕ} {I : Finset ℕ} {σ : ℕ → ℕ → ℕ}
    (h1 : ∀ k < R, ∀ i < ℓ, σ k i < s)
    (h2 : ∀ k < R, ∀ i < ℓ, ∀ k' < R, ∀ i' < ℓ, σ k i = σ k' i' → k = k' ∧ i = i') :
    ∑ k ∈ range R, (ℓ + (Tf par s ℓ R I σ k).card) ≤ s := by
  classical
  have hTf : ∀ k v, v ∈ Tf par s ℓ R I σ k ↔
      v < s ∧ v ∉ cov I R ℓ σ ∧ ∃ i < ℓ, top par (cov I R ℓ σ) v = σ k i := by
    intro k v
    simp only [Tf, mem_filter, mem_range]
  have hP : ∀ k < R, ∀ i < ℓ, σ k i ∈ cov I R ℓ σ := fun k hk i hi =>
    mem_cov.2 (Or.inr ⟨k, hk, i, hi, rfl⟩)
  let U : ℕ → Finset ℕ := fun k => (range ℓ).image (σ k) ∪ Tf par s ℓ R I σ k
  have hU : ∀ k ∈ range R, (U k).card = ℓ + (Tf par s ℓ R I σ k).card := by
    intro k hk
    rw [mem_range] at hk
    have hinj : Set.InjOn (σ k) (range ℓ : Set ℕ) := fun i hi i' hi' h =>
      (h2 k hk i (mem_range.1 (mem_coe.1 hi)) k hk i' (mem_range.1 (mem_coe.1 hi')) h).2
    have hd : Disjoint ((range ℓ).image (σ k)) (Tf par s ℓ R I σ k) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact ((hTf k _).1 hx').2.1 (hP k hk i (mem_range.1 hi))
    rw [card_union_of_disjoint hd, card_image_of_injOn hinj, card_range]
  have hdisj : (range R : Set ℕ).PairwiseDisjoint U := by
    intro k hk k' hk' hne
    rw [mem_coe, mem_range] at hk hk'
    show Disjoint (U k) (U k')
    rw [disjoint_left]
    intro x hx hx'
    simp only [U, mem_union, mem_image, mem_range] at hx hx'
    rcases hx with ⟨i, hi, rfl⟩ | hx <;> rcases hx' with ⟨i', hi', heq⟩ | hx'
    · exact hne (h2 k hk i hi k' hk' i' hi' heq.symm).1
    · exact ((hTf k' _).1 hx').2.1 (hP k hk i hi)
    · rw [← heq] at hx
      exact ((hTf k _).1 hx).2.1 (hP k' hk' i' hi')
    · obtain ⟨-, -, i, hi, h⟩ := (hTf k x).1 hx
      obtain ⟨-, -, i', hi', h'⟩ := (hTf k' x).1 hx'
      exact hne (h2 k hk i hi k' hk' i' hi' (h.symm.trans h')).1
  calc ∑ k ∈ range R, (ℓ + (Tf par s ℓ R I σ k).card) = ∑ k ∈ range R, (U k).card :=
        sum_congr rfl fun k hk => (hU k hk).symm
    _ = ((range R).biUnion U).card := (card_biUnion hdisj).symm
    _ ≤ (range s).card := by
        apply card_le_card
        intro x hx
        obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
        simp only [U, mem_union, mem_image, mem_range] at hx
        rcases hx with ⟨i, hi, rfl⟩ | hx
        · exact mem_range.2 (h1 k (mem_range.1 hk) i hi)
        · exact mem_range.2 ((hTf k x).1 hx).1
    _ = s := card_range s

/-- Prefix averages of a nondecreasing sequence are at most the total average. -/
theorem prefix_avg_le {R : ℕ} (a : ℕ → ℕ) (ha : ∀ j k, j ≤ k → k < R → a j ≤ a k) {i : ℕ}
    (hi : i ≤ R) : R * ∑ j ∈ range i, a j ≤ i * ∑ j ∈ range R, a j := by
  rcases hi.lt_or_eq with hi | rfl
  · have hX : ∑ j ∈ range i, a j ≤ i * a i :=
      calc ∑ j ∈ range i, a j ≤ ∑ _j ∈ range i, a i :=
            sum_le_sum fun j hj => ha j i (mem_range.1 hj).le hi
        _ = i * a i := by simp
    have hY : (R - i) * a i ≤ ∑ j ∈ Ico i R, a j :=
      calc (R - i) * a i = ∑ _j ∈ Ico i R, a i := by simp
        _ ≤ _ := sum_le_sum fun j hj => ha i j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
    rw [← sum_range_add_sum_Ico a hi.le]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [Nat.add_sub_cancel_left] at hY
    nlinarith [Nat.mul_le_mul_left r hX, Nat.mul_le_mul_left i hY]
  · exact le_rfl

/-- **Sorting by weight.** `π` permutes `range R`, puts `w` in nondecreasing order, and every
prefix average of the sorted weights is at most the total average. -/
theorem sort_weight (R : ℕ) (w : ℕ → ℕ) :
    ∃ π : ℕ → ℕ, (∀ j < R, π j < R) ∧ (∀ j < R, ∀ j' < R, π j = π j' → j = j') ∧
      (∀ y < R, ∃ j < R, π j = y) ∧ (∀ j, j + 1 < R → w (π j) ≤ w (π (j + 1))) ∧
      ∀ i ≤ R, R * ∑ j ∈ range i, w (π j) ≤ i * ∑ j ∈ range R, w j := by
  obtain ⟨τ, hmono⟩ : ∃ τ : Equiv.Perm (Fin R), Monotone ((fun x : Fin R => w x) ∘ τ) :=
    ⟨_, Tuple.monotone_sort _⟩
  let π : ℕ → ℕ := fun j => if h : j < R then τ ⟨j, h⟩ else j
  have hπ : ∀ x : Fin R, π x = τ x := fun x => by simp [π, x.isLt]
  have hle : ∀ j k, j ≤ k → k < R → w (π j) ≤ w (π k) := by
    intro j k hjk hk
    have := hmono (show (⟨j, by omega⟩ : Fin R) ≤ ⟨k, hk⟩ from hjk)
    simpa [π, hk, show j < R by omega] using this
  have hsum : ∑ j ∈ range R, w (π j) = ∑ j ∈ range R, w j := by
    rw [sum_range (fun j => w (π j)), sum_range w]
    simp only [hπ]
    exact Equiv.sum_comp τ (fun x => w x)
  refine ⟨π, fun j hj => ?_, fun j hj j' hj' h => ?_, fun y hy => ?_,
    fun j hj => hle j (j + 1) (by omega) hj, fun i hi => ?_⟩
  · simp [π, hj]
  · simp only [π, hj, hj', dif_pos] at h
    simpa using τ.injective (Fin.ext h)
  · refine ⟨τ.symm ⟨y, hy⟩, (τ.symm ⟨y, hy⟩).isLt, ?_⟩
    simp [hπ]
  · rw [← hsum]
    exact prefix_avg_le (fun j => w (π j)) hle hi

end LargeTrees.ManyLeaves.Anchor

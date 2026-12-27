import Graceful.Rooted

/-!
# Classes 3/4: units of the tree

Root the tree at `x`; `A` contains `x` and is closed under parents. `F`: first vertices of units. Outside `A` a vertex that is not in `F` is the only child of its parent, and the parent is not in `A`.
Then the vertices outside `A` split into paths `c i 0 = i, c i 1, …, c i (ℓ i - 1)` going down, one for every `i ∈ F`, and every unit hangs on `A` or on the last vertex of another unit.
-/

namespace LargeTrees.LongChains
open Finset RandomTree

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}

section
open scoped Classical

private lemma iter_zero {α : Type*} (f : α → α) (a : α) : f^[0] a = a := rfl

private lemma iter_succ_left {α : Type*} (f : α → α) (k : ℕ) (a : α) :
    f^[k + 1] a = f^[k] (f a) := rfl

private lemma climb_exists (R : Prune.Rooted G x) {A F : Finset (Fin n)} (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hv : v ∉ A) : ∃ t : ℕ, R.p^[t] v ∈ F := by
  have key : ∀ r : ℕ, ∀ u : Fin n, Prune.rank G x u = r → u ∉ A → ∃ t : ℕ, R.p^[t] u ∈ F := by
    intro r
    refine Nat.strong_induction_on
      (p := fun r => ∀ u : Fin n, Prune.rank G x u = r → u ∉ A → ∃ t : ℕ, R.p^[t] u ∈ F)
      r fun r' ih u hr huA => ?_
    by_cases huF : u ∈ F
    · exact ⟨0, by rw [iter_zero]; exact huF⟩
    · have hux : u ≠ x := fun h => huA (h ▸ hx)
      have hlt : Prune.rank G x (R.p u) < r' := hr ▸ R.decrease u hux
      have hpA : R.p u ∉ A := (hF u huA huF).1
      obtain ⟨t, ht⟩ := ih (Prune.rank G x (R.p u)) hlt (R.p u) rfl hpA
      exact ⟨t + 1, by rw [iter_succ_left]; exact ht⟩
  exact key (Prune.rank G x v) v rfl hv

private noncomputable def climbH (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (v : Fin n) : ℕ :=
  if hv : v ∉ A then Nat.find (climb_exists R hx hF hv) else 0

private noncomputable def climbTop (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (v : Fin n) : Fin n :=
  R.p^[climbH R hx hF v] v

private lemma climbTop_mem_F (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hv : v ∉ A) :
    climbTop R hx hF v ∈ F := by
  rw [climbTop, climbH, dif_pos hv]
  exact Nat.find_spec (climb_exists R hx hF hv)

private lemma climbH_min (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hv : v ∉ A) {t : ℕ} (ht : t < climbH R hx hF v) :
    R.p^[t] v ∉ F := by
  rw [climbH, dif_pos hv] at ht
  exact Nat.find_min (climb_exists R hx hF hv) ht

private lemma climbH_eq_zero (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hvA : v ∉ A) (hvF : v ∈ F) :
    climbH R hx hF v = 0 := by
  rw [climbH, dif_pos hvA, Nat.find_eq_zero, iter_zero]
  exact hvF

private lemma climbH_succ (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hvA : v ∉ A) (hvF : v ∉ F) :
    R.p v ∉ A ∧
      climbH R hx hF v = climbH R hx hF (R.p v) + 1 ∧
      climbTop R hx hF v = climbTop R hx hF (R.p v) := by
  have hpA : R.p v ∉ A := (hF v hvA hvF).1
  have h1 : climbH R hx hF v = climbH R hx hF (R.p v) + 1 := by
    rw [climbH, dif_pos hvA, Nat.find_eq_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · rw [iter_succ_left]
      exact climbTop_mem_F R hx hF hpA
    · cases m with
      | zero =>
        rw [iter_zero]
        exact hvF
      | succ k =>
        change R.p^[k] (R.p v) ∉ F
        exact climbH_min R hx hF hpA (by omega : k < climbH R hx hF (R.p v))
  have h2 : climbTop R hx hF v = climbTop R hx hF (R.p v) := by
    rw [climbTop, h1, iter_succ_left]; rfl
  exact ⟨hpA, h1, h2⟩

private lemma climbH_p_of_pos (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hvA : v ∉ A) (hpos : 0 < climbH R hx hF v) :
    v ∉ F ∧ R.p v ∉ A ∧
      climbH R hx hF (R.p v) + 1 = climbH R hx hF v ∧
      climbTop R hx hF (R.p v) = climbTop R hx hF v := by
  have hvF : v ∉ F := fun h => by
    rw [climbH_eq_zero R hx hF hvA h] at hpos
    omega
  obtain ⟨hpA, h1, h2⟩ := climbH_succ R hx hF hvA hvF
  exact ⟨hvF, hpA, h1.symm, h2.symm⟩

private lemma inj_of_climbH_eq (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v) :
    ∀ k : ℕ, ∀ v w : Fin n, v ∉ A → w ∉ A →
      climbH R hx hF v = k → climbH R hx hF w = k →
      climbTop R hx hF v = climbTop R hx hF w → v = w := by
  intro k
  induction k with
  | zero =>
    intro v w _ _ hv0 hw0 htop
    change R.p^[climbH R hx hF v] v = R.p^[climbH R hx hF w] w at htop
    rw [hv0, hw0] at htop
    exact htop
  | succ k ih =>
    intro v w hvA hwA hvk hwk htop
    obtain ⟨hvF, hpvA, hvp, htvp⟩ := climbH_p_of_pos R hx hF hvA (by omega)
    obtain ⟨_, hpwA, hwp, htwp⟩ := climbH_p_of_pos R hx hF hwA (by omega)
    have hpeq : R.p v = R.p w :=
      ih (R.p v) (R.p w) hpvA hpwA (by omega) (by omega) (htvp.trans (htop.trans htwp.symm))
    exact ((hF v hvA hvF).2 w hwA hpeq.symm).symm

private noncomputable def runSet (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (i : Fin n) : Finset (Fin n) :=
  univ.filter fun v => v ∉ A ∧ climbTop R hx hF v = i

private noncomputable def runLen (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (i : Fin n) : ℕ :=
  (runSet R hx hF i).card

private noncomputable def runVert (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (i : Fin n) (k : ℕ) : Fin n :=
  if hk : ∃ v : Fin n, v ∉ A ∧ climbTop R hx hF v = i ∧ climbH R hx hF v = k then
    Classical.choose hk
  else i

private lemma mem_runSet (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {i v : Fin n} :
    v ∈ runSet R hx hF i ↔ v ∉ A ∧ climbTop R hx hF v = i := by
  simp only [runSet, mem_filter, mem_univ, true_and]

private lemma runSet_down (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {i : Fin n} :
    ∀ d : ℕ, ∀ v ∈ runSet R hx hF i, ∀ k : ℕ, k + d = climbH R hx hF v →
      ∃ u ∈ runSet R hx hF i, climbH R hx hF u = k := by
  intro d
  induction d with
  | zero =>
    intro v hv k hk
    exact ⟨v, hv, hk.symm⟩
  | succ d ih =>
    intro v hv k hk
    obtain ⟨hvA, htop⟩ := (mem_runSet R hx hF).mp hv
    obtain ⟨_, hpA, hhp, hhtop⟩ := climbH_p_of_pos R hx hF hvA (by omega)
    have hp_mem : R.p v ∈ runSet R hx hF i :=
      (mem_runSet R hx hF).mpr ⟨hpA, hhtop.trans htop⟩
    exact ih (R.p v) hp_mem k (by omega)

private lemma runSet_image_climbH (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    (i : Fin n) :
    (runSet R hx hF i).image (climbH R hx hF) = Finset.range (runLen R hx hF i) := by
  have hinj : Set.InjOn (climbH R hx hF) ↑(runSet R hx hF i) := by
    intro v hv w hw hvw
    obtain ⟨hvA, hvt⟩ := (mem_runSet R hx hF).mp (Finset.mem_coe.mp hv)
    obtain ⟨hwA, hwt⟩ := (mem_runSet R hx hF).mp (Finset.mem_coe.mp hw)
    exact inj_of_climbH_eq R hx hF (climbH R hx hF v) v w hvA hwA rfl hvw.symm (hvt.trans hwt.symm)
  have hcard : ((runSet R hx hF i).image (climbH R hx hF)).card = runLen R hx hF i := by
    rw [runLen, Finset.card_image_of_injOn hinj]
  have hsub : (runSet R hx hF i).image (climbH R hx hF) ⊆ Finset.range (runLen R hx hF i) := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    have hrsub : Finset.range (climbH R hx hF v + 1) ⊆ (runSet R hx hF i).image (climbH R hx hF) := by
      intro m hm
      rw [Finset.mem_range] at hm
      obtain ⟨u, hu, rfl⟩ :=
        runSet_down R hx hF (climbH R hx hF v - m) v hv m
          (by omega : m + (climbH R hx hF v - m) = climbH R hx hF v)
      exact Finset.mem_image_of_mem _ hu
    have hle := Finset.card_le_card hrsub
    rw [Finset.card_range, hcard] at hle
    exact Finset.mem_range.mpr (by omega)
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [Finset.card_range, hcard]))

private lemma runVert_spec (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {i : Fin n} {k : ℕ} (hk : k < runLen R hx hF i) :
    runVert R hx hF i k ∉ A ∧
      climbTop R hx hF (runVert R hx hF i k) = i ∧
      climbH R hx hF (runVert R hx hF i k) = k := by
  have hmem : k ∈ (runSet R hx hF i).image (climbH R hx hF) := by
    rw [runSet_image_climbH]
    exact Finset.mem_range.mpr hk
  obtain ⟨v, hv, hvk⟩ := Finset.mem_image.mp hmem
  obtain ⟨hvA, hvt⟩ := (mem_runSet R hx hF).mp hv
  have hex : ∃ v : Fin n, v ∉ A ∧ climbTop R hx hF v = i ∧ climbH R hx hF v = k :=
    ⟨v, hvA, hvt, hvk⟩
  rw [runVert, dif_pos hex]
  exact Classical.choose_spec hex

private lemma climbH_lt_runLen (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {v : Fin n} (hvA : v ∉ A) :
    climbH R hx hF v < runLen R hx hF (climbTop R hx hF v) := by
  have hv : v ∈ runSet R hx hF (climbTop R hx hF v) :=
    (mem_runSet R hx hF).mpr ⟨hvA, rfl⟩
  have hm : climbH R hx hF v ∈ (runSet R hx hF (climbTop R hx hF v)).image (climbH R hx hF) :=
    Finset.mem_image_of_mem _ hv
  rw [runSet_image_climbH] at hm
  exact Finset.mem_range.mp hm

private lemma runVert_eq (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v)
    {i v : Fin n} {k : ℕ} (hvA : v ∉ A) (hvt : climbTop R hx hF v = i) (hvk : climbH R hx hF v = k) :
    runVert R hx hF i k = v := by
  have hk : k < runLen R hx hF i := by
    rw [← hvt, ← hvk]
    exact climbH_lt_runLen R hx hF hvA
  obtain ⟨huA, hut, huh⟩ := runVert_spec R hx hF hk
  exact inj_of_climbH_eq R hx hF k (runVert R hx hF i k) v huA hvA huh hvk (hut.trans hvt.symm)

private lemma runs_chain (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A) (hFA : Disjoint F A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v) :
    ∀ i ∈ F, 1 ≤ runLen R hx hF i ∧ runVert R hx hF i 0 = i ∧
      ∀ k, k + 1 < runLen R hx hF i →
        R.p (runVert R hx hF i (k + 1)) = runVert R hx hF i k ∧ runVert R hx hF i (k + 1) ∉ F := by
  intro i hiF
  have hiA : i ∉ A := Finset.disjoint_left.mp hFA hiF
  have hi0 : climbH R hx hF i = 0 := climbH_eq_zero R hx hF hiA hiF
  have hit : climbTop R hx hF i = i := by rw [climbTop, hi0, iter_zero]
  have hlen : 1 ≤ runLen R hx hF i := by
    have hlt := climbH_lt_runLen R hx hF hiA
    rw [hit, hi0] at hlt
    exact hlt
  refine ⟨hlen, runVert_eq R hx hF hiA hit hi0, fun k hk1 => ?_⟩
  obtain ⟨hvA, hvt, hvh⟩ := runVert_spec R hx hF hk1
  obtain ⟨hvF, hpA, hhp, hhtop⟩ := climbH_p_of_pos R hx hF hvA (by omega)
  have hpk : climbH R hx hF (R.p (runVert R hx hF i (k + 1))) = k := by omega
  have hpt : climbTop R hx hF (R.p (runVert R hx hF i (k + 1))) = i := hhtop.trans hvt
  exact ⟨(runVert_eq R hx hF hpA hpt hpk).symm, hvF⟩

private lemma runs_hang (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A) (hFA : Disjoint F A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v) :
    ∀ w ∈ F, R.p w ∉ A → ∃ i ∈ F, R.p w = runVert R hx hF i (runLen R hx hF i - 1) := by
  intro w hwF hpA
  refine ⟨climbTop R hx hF (R.p w), climbTop_mem_F R hx hF hpA, ?_⟩
  have hk_lt : climbH R hx hF (R.p w) < runLen R hx hF (climbTop R hx hF (R.p w)) :=
    climbH_lt_runLen R hx hF hpA
  have hk_eq : climbH R hx hF (R.p w) = runLen R hx hF (climbTop R hx hF (R.p w)) - 1 := by
    by_contra hne
    have hlt1 : climbH R hx hF (R.p w) + 1 < runLen R hx hF (climbTop R hx hF (R.p w)) := by omega
    obtain ⟨hyA, hyt, hyh⟩ := runVert_spec R hx hF hlt1
    obtain ⟨hyF, hpA', hhp, hhtop⟩ := climbH_p_of_pos R hx hF hyA (by omega)
    have hpk :
        climbH R hx hF (R.p (runVert R hx hF (climbTop R hx hF (R.p w)) (climbH R hx hF (R.p w) + 1))) =
          climbH R hx hF (R.p w) := by omega
    have hpy1 :
        runVert R hx hF (climbTop R hx hF (R.p w)) (climbH R hx hF (R.p w)) =
          R.p (runVert R hx hF (climbTop R hx hF (R.p w)) (climbH R hx hF (R.p w) + 1)) :=
      runVert_eq R hx hF hpA' (hhtop.trans hyt) hpk
    have hpy2 :
        runVert R hx hF (climbTop R hx hF (R.p w)) (climbH R hx hF (R.p w)) = R.p w :=
      runVert_eq R hx hF hpA rfl rfl
    have hwA : w ∉ A := Finset.disjoint_left.mp hFA hwF
    have hweq :
        w = runVert R hx hF (climbTop R hx hF (R.p w)) (climbH R hx hF (R.p w) + 1) :=
      (hF _ hyA hyF).2 w hwA (hpy1.symm.trans hpy2).symm
    exact hyF (hweq ▸ hwF)
  rw [← hk_eq]
  exact (runVert_eq R hx hF hpA rfl rfl).symm

private lemma runs_end (R : Prune.Rooted G x) {A F : Finset (Fin n)}
    (hx : x ∈ A) (hFA : Disjoint F A)
    (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v) :
    ∀ i ∈ F, ∀ w, w ∉ A → R.p w = runVert R hx hF i (runLen R hx hF i - 1) → w ∈ F := by
  intro i hiF w hwA hpw
  by_contra hwF
  have hiA : i ∉ A := Finset.disjoint_left.mp hFA hiF
  have hi0 : climbH R hx hF i = 0 := climbH_eq_zero R hx hF hiA hiF
  have hit : climbTop R hx hF i = i := by rw [climbTop, hi0, iter_zero]
  have hlen : 1 ≤ runLen R hx hF i := by
    have hlt := climbH_lt_runLen R hx hF hiA
    rw [hit, hi0] at hlt
    exact hlt
  have hlast_lt : runLen R hx hF i - 1 < runLen R hx hF i := by omega
  obtain ⟨_, hct, hch⟩ := runVert_spec R hx hF hlast_lt
  obtain ⟨_, hwh, hwt⟩ := climbH_succ R hx hF hwA hwF
  rw [hpw, hct] at hwt
  rw [hpw, hch] at hwh
  have hlt := climbH_lt_runLen R hx hF hwA
  rw [hwt, hwh] at hlt
  omega

end

/-- **Units.** -/
theorem exists_runs (R : Prune.Rooted G x) {A F : Finset (Fin n)} (hx : x ∈ A) (hFA : Disjoint F A) (hF : ∀ v, v ∉ A → v ∉ F → R.p v ∉ A ∧ ∀ w, w ∉ A → R.p w = R.p v → w = v) :
    ∃ (ℓ : Fin n → ℕ) (c : Fin n → ℕ → Fin n), (∀ i ∈ F, 1 ≤ ℓ i ∧ c i 0 = i ∧ ∀ k, k + 1 < ℓ i → R.p (c i (k+1)) = c i k ∧ c i (k+1) ∉ F) ∧
      (∀ i ∈ F, ∀ k < ℓ i, c i k ∉ A) ∧ (∀ v, v ∉ A → ∃ i ∈ F, ∃ k < ℓ i, c i k = v) ∧
      (∀ i ∈ F, ∀ i' ∈ F, ∀ k < ℓ i, ∀ k' < ℓ i', c i k = c i' k' → i = i' ∧ k = k') ∧
      (∀ w ∈ F, R.p w ∉ A → ∃ i ∈ F, R.p w = c i (ℓ i - 1)) ∧ ∀ i ∈ F, ∀ w, w ∉ A → R.p w = c i (ℓ i - 1) → w ∈ F := by
  refine ⟨runLen R hx hF, runVert R hx hF, runs_chain R hx hFA hF,
    fun i _ k hk => (runVert_spec R hx hF hk).1,
    fun v hvA => ⟨climbTop R hx hF v, climbTop_mem_F R hx hF hvA, climbH R hx hF v,
      climbH_lt_runLen R hx hF hvA, runVert_eq R hx hF hvA rfl rfl⟩,
    ?_, runs_hang R hx hFA hF, runs_end R hx hFA hF⟩
  intro i _ i' _ k hk k' hk' heq
  obtain ⟨_, hti, hhi⟩ := runVert_spec R hx hF hk
  obtain ⟨_, hti', hhi'⟩ := runVert_spec R hx hF hk'
  rw [heq] at hti hhi
  exact ⟨hti.symm.trans hti', hhi.symm.trans hhi'⟩
end LargeTrees.LongChains

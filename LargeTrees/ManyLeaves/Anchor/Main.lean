import LargeTrees.ManyLeaves.Anchor.Detached
import LargeTrees.ManyLeaves.Anchor.Segments
import LargeTrees.ManyLeaves.Anchor.Traverse

/-!
# Anchor (`density/anchor.tex`, Theorem `anchor`), with holes, and the first Class 2 theorem

* `anchor`: every rooted tree on `s` vertices has a consistent labelling (root `0`, distinct labels,
  edge lengths = nonzero labels) with labels at most `Cst * s`.
* `anchor_holes`: the parametric form used by `degree.tex`: free scale `F` and top label `A`; every
  given bare segment of `43` vertices contains a six-edge connection from a label `≥ A - 901 F` to a
  label in `(0, 61 F]`; labels on a protected set `Q` are at least `B`, where `3^21 B + s ≤ F`.
* `graceful_of_big_pile`: a tree on `n` vertices with a set `L` of leaves at one vertex such that
  `Cst * (n - |L|) < n` is graceful.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

variable {s : ℕ} {par : ℕ → ℕ}

/-- The anchor constant (the paper has `2 ^ 312`). -/
def Cst : ℕ := 16388 * (2 ^ 31 * 3 ^ 21)

theorem kap_pos : 0 < kap := by unfold kap; positivity

/-- Labels of a state are nonnegative. -/
theorem Good.cast_toNat {st : St} {h : ℕ} (hg : Good s par h st) {v : ℕ} (hv : v ∈ st.Lb) :
    ((st.f v).toNat : ℤ) = st.f v := by
  refine Int.toNat_of_nonneg ?_
  by_cases hv0 : v = 0
  · rw [hv0, hg.f0]
  · exact (hg.pos v hv hv0).le

/-- The root and its children. -/
def I0 (s : ℕ) (par : ℕ → ℕ) : Finset ℕ := (range s).filter fun v => v = 0 ∨ par v = 0

theorem mem_I0 {v : ℕ} : v ∈ I0 s par ↔ v < s ∧ (v = 0 ∨ par v = 0) := by simp [I0]

theorem anchor_shallow (hs : 0 < s) (hpar : ∀ v, 1 ≤ v → v < s → par v < v)
    (hd : ¬ ∃ v < s, ∀ e < 21, par^[e] v ∉ I0 s par) :
    ∃ f : ℕ → ℕ, Consistent s par f ∧ ∀ v < s, f v ≤ Cst * s := by
  have hI0 : (0 : ℕ) ∈ I0 s par := mem_I0.2 ⟨hs, Or.inl rfl⟩
  let S : Sel s par :=
    { I := I0 s par
      R := 0
      σ := fun _ _ => 0
      h0 := hI0
      hIs := filter_subset _ _
      hcl := fun v hv hv0 => by
        rw [(mem_I0.1 hv).2.resolve_left hv0]; exact hI0
      hroot := fun v hv h' => mem_I0.2 ⟨hv, Or.inr h'⟩
      hσ := fun k hk => absurd hk (Nat.not_lt_zero k)
      hinj := fun k hk => absurd hk (Nat.not_lt_zero k)
      hch := fun k hk => absurd hk (Nat.not_lt_zero k)
      htop := fun k hk => absurd hk (Nat.not_lt_zero k)
      hexit := fun v hv _ => by
        by_contra hno
        refine hd ⟨v, hv, fun e he h' => hno ⟨e, by omega, ?_⟩⟩
        exact mem_cov.2 (Or.inl h') }
  have hk := kap_pos
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hF0 : (0 : ℤ) < kap * ((s : ℤ) + 1) := by positivity
  have hm : Mid S (kap * ((s : ℤ) + 1)) (4097 * (kap * ((s : ℤ) + 1))) {0} St.init :=
    { good := Good.init hs
      lb := by simp [S, St.init]
      zero := mem_singleton_self 0
      sub := by simpa [S] using hI0
      closed := fun v hv hv0 => absurd (mem_singleton.1 hv) hv0
      rest := fun v hv h' =>
        (mem_I0.1 hv).2.resolve_left fun h0 => h' (mem_singleton.2 h0)
      big := fun v hv hv0 => absurd (mem_singleton.1 hv) hv0
      lv0 := fun _ _ => rfl
      dvd := fun _ _ _ => dvd_zero _
      ends := fun k hk => absurd hk (Nat.not_lt_zero k)
      le := fun _ _ => by show (0 : ℤ) ≤ _; positivity
      act := by simp [S, St.init]
      ent := fun k hk => absurd hk (not_mem_empty k)
      cnt := by rw [nseeds_init]; omega }
  obtain ⟨st', hg, hall, hact, hle, -⟩ := traversal hpar S _ _ 0 le_rfl (by linarith)
    (by linarith) {0} St.init hm
  refine ⟨_, hg.consistent hpar hall hact, fun v hv => ?_⟩
  have h1 := hle v (hall v hv)
  rw [Int.toNat_le]
  have h2 : ((Cst * s : ℕ) : ℤ) = 16388 * (kap * s) := by
    simp only [Cst, kap]; push_cast; ring
  rw [h2]; nlinarith

set_option maxHeartbeats 1000000 in
/-- **Core of the deep case.** The selection `S` depends only on the tree; if at most half of its
paths can meet `Q`, there is a finished state with top label at most `A`, labels at least `B` on `Q`,
and a connection at positions 9–15 of every selected path. -/
theorem core (hpar : ∀ v, 1 ≤ v → v < s → par v < v)
    (hd : ∃ v < s, ∀ e < 21, par^[e] v ∉ I0 s par) (Q : Finset ℕ) (F A B : ℤ)
    (hF : kap * (3 * (s : ℤ) + 1) ≤ F) (hA : 4097 * F ≤ A) (hB : 3 ^ 21 * B + s ≤ F) :
    ∃ S : Sel s par, (∀ v ∈ S.I, v ∈ I0 s par ∨ par v ∈ I0 s par ∧ par v ≠ 0) ∧
      (2 * Q.card ≤ S.R → ∃ st : St, Good s par 21 st ∧ (∀ v < s, v ∈ st.Lb) ∧ st.act = ∅ ∧
        (∀ v ∈ st.Lb, st.f v ≤ A) ∧ (∀ v ∈ Q, v < s → v ≠ 0 → B ≤ st.f v) ∧
        ∀ k < S.R, HoleOK S F (A - F) st.f k) := by
  obtain ⟨x, hx, hchain⟩ := hd
  have hs : 0 < s := by omega
  have hI0 : (0 : ℕ) ∈ I0 s par := mem_I0.2 ⟨hs, Or.inl rfl⟩
  -- the opening vertices `o₁` (child of the root) and `o₂` below it
  obtain ⟨m', hm', hmin⟩ := first_hit hpar hI0 hx
  have hm21 : 21 ≤ m' := by
    by_contra h'; exact hchain m' (by omega) hm'
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  set o₂ := par^[m] x with ho₂
  have ho₂I : o₂ ∉ I0 s par := hmin m (by omega)
  have ho₂s : o₂ < s := iter_lt hpar hI0 hx fun e' he' => hmin e' (by omega)
  have ho₂0 : o₂ ≠ 0 := fun h' => ho₂I (h' ▸ hI0)
  rw [Function.iterate_succ_apply', ← ho₂] at hm'
  set o₁ := par o₂ with ho₁
  have ho₁0 : o₁ ≠ 0 := fun h' => ho₂I (mem_I0.2 ⟨ho₂s, Or.inr h'⟩)
  have ho₁s : o₁ < s := (mem_I0.1 hm').1
  have hpo₁ : par o₁ = 0 := (mem_I0.1 hm').2.resolve_left ho₁0
  have ho₁₂ : o₁ ≠ o₂ := (hpar o₂ (by omega) ho₂s).ne
  -- selection
  set I := insert o₂ (I0 s par) with hI
  have hII : I0 s par ⊆ I := subset_insert _ _
  have hcl : ∀ v ∈ I, v ≠ 0 → par v ∈ I := by
    intro v hv hv0
    rcases mem_insert.1 hv with rfl | hv
    · exact hII hm'
    · rw [(mem_I0.1 hv).2.resolve_left hv0]; exact hII hI0
  have hIs : I ⊆ range s := insert_subset (mem_range.2 ho₂s) (filter_subset _ _)
  obtain ⟨R, σ, i1, i2, i3, i4, i5, i6⟩ :=
    greedy_select hpar (ℓ := 20) (by norm_num) I (hII hI0) hIs hcl
  have hR : 1 ≤ R := i6 ⟨x, hx, fun e he h' => by
    rcases mem_insert.1 h' with h' | h'
    · have := iter_inj hpar hI0 (ℓ := m + 1) hx hmin (show e < m + 1 by omega)
        (show m < m + 1 by omega) h'
      omega
    · exact hmin e (by omega) h'⟩
  let S : Sel s par :=
    { I := I
      R := R
      σ := σ
      h0 := hII hI0
      hIs := hIs
      hcl := hcl
      hroot := fun v hv h' => hII (mem_I0.2 ⟨hv, Or.inr h'⟩)
      hσ := i1
      hinj := i2
      hch := i3
      htop := i4
      hexit := fun v hv h' => by
        obtain ⟨d, hd, h1, -⟩ := i5 v hv h'
        exact ⟨d + 1, by omega, h1⟩ }
  refine ⟨S, fun v hv => ?_, fun hQ => ?_⟩
  · rcases mem_insert.1 hv with rfl | hv
    · exact Or.inr ⟨hm', ho₁0⟩
    · exact Or.inl hv
  -- weights
  have hw := weight_le (par := par) (I := I) (fun k hk i hi => (i1 k hk i hi).1) i2
  have hRs : R ≤ s := by
    have : R * 20 ≤ ∑ k ∈ range R, (20 + (Tf par s 20 R I σ k).card) := by
      rw [← smul_eq_mul, ← card_range R, ← sum_const, card_range]
      exact sum_le_sum fun _ _ => Nat.le_add_right _ _
    omega
  obtain ⟨π, p1, p2, p3, p4, p5⟩ := sort_weight_bad R
    (fun k => 20 + (Tf par s 20 R I σ k).card) (S.bad Q)
    ((Nat.mul_le_mul_left 2 (Sel.card_bad_le Q)).trans hQ)
  have hW : ∀ i ≤ S.R, S.R * ∑ j ∈ range i, (S.Blk (π j)).card ≤ i * (2 * s) := fun i hi =>
    (Nat.mul_le_mul_left _ (sum_le_sum fun j _ => Sel.card_Blk_le (S := S) (π j))).trans
      ((p5 i hi).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)))
  -- scales
  have hk := kap_pos
  have hkG : (2 : ℤ) ^ 21 * 400 ≤ kap := by unfold kap; norm_num
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hR1 : (1 : ℤ) ≤ R := by exact_mod_cast hR
  have hRs' : (R : ℤ) ≤ s := by exact_mod_cast hRs
  obtain ⟨u, F', hF', hle', hlt'⟩ : ∃ u F' : ℤ, F' = R * u ∧ F' ≤ F ∧ F < F' + R :=
    ⟨F / R, _, rfl, Int.mul_ediv_self_le (by omega), by
      have h1 := Int.emod_add_ediv F R
      have h2 := Int.emod_lt_of_pos F (show (0 : ℤ) < R by omega)
      linarith⟩
  have hks : (s : ℤ) ≤ kap * s := by nlinarith
  have hFlo : kap * (((2 * s : ℕ) : ℤ) + 1) ≤ F' := by push_cast; nlinarith
  have hFk : kap ≤ F' := by push_cast at hFlo; nlinarith
  have hF0 : 0 < F' := hk.trans_le hFk
  have hB' : 3 ^ 21 * B ≤ F' := by linarith
  have hBF : B ≤ F' := by
    by_contra h'
    push_neg at h'
    linarith
  have hA' : 4097 * F' ≤ A := by linarith
  -- opening
  obtain ⟨A₁, hA1, hA2, hAd, st₁, g₁, lb₁, old₁, lv₁, f₁, act₁, -, ns₁⟩ :=
    (Good.init (par := par) (h := 21) hs).rootChild o₁
      ⟨ho₁0, ho₁s, by simpa [St.init] using ho₁0⟩ hpo₁
      (fun y hy hy0 => absurd (by simpa [St.init] using hy) hy0)
      (A - F') A (2 ^ 21) 0 (by norm_num) (by linarith)
      (by rw [nseeds_init]; norm_num [ncon]; linarith)
  rw [nseeds_init] at ns₁
  have lb₁' : st₁.Lb = {0, o₁} := by rw [lb₁]; ext; simp [St.init, or_comm]
  obtain ⟨t, ht1, ht2, htd, st₂, g₂, lb₂, old₂, lv₂, f₂, act₂, Q₂, -, ns₂⟩ :=
    g₁.pend1 o₂ o₁ 1 ⟨ho₂0, ho₂s, by rw [lb₁']; simp [ho₂0, Ne.symm ho₁₂]⟩
      (by rw [lb₁']; simp) ho₁.symm
      (fun y hy hy0 => by
        rw [lb₁'] at hy
        obtain rfl : y = o₁ := by simpa [hy0] using hy
        rw [hpo₁]; exact Ne.symm ho₂0)
      (by rw [act₁]; simp [St.init]) (8 * F') (9 * F') (2 ^ 21) 0 (by norm_num) (by linarith)
      (by rw [f₁]; linarith)
      (by
        have h1 : ncon 21 2 (nseeds st₁) ≤ 200 :=
          (ncon_mono 21 2 (by omega : nseeds st₁ ≤ 1)).trans (by norm_num [ncon])
        have h2 : ((ncon 21 2 (nseeds st₁) : ℕ) : ℤ) ≤ 200 := by exact_mod_cast h1
        have h3 : (2 : ℤ) ^ 21 * ((ncon 21 2 (nseeds st₁) : ℤ) + 2) ≤ 2 ^ 21 * 202 :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        linarith)
  rw [f₁] at Q₂
  rw [sub_zero] at hAd htd
  have lb₂' : st₂.Lb = {0, o₁, o₂} := by rw [lb₂, lb₁']; ext; simp; tauto
  have m0 : (0 : ℕ) ∈ st₁.Lb := by rw [lb₁']; simp
  have m1 : o₁ ∈ st₁.Lb := by rw [lb₁']; simp
  have fo₁ : st₂.f o₁ = A₁ := (old₂ o₁ m1).1.trans f₁
  have lo₁ : st₂.lv o₁ = 0 := (old₂ o₁ m1).2.trans lv₁
  have cases3 : ∀ {P : ℕ → Prop}, P 0 → P o₁ → P o₂ → ∀ v ∈ ({0, o₁, o₂} : Finset ℕ), P v := by
    intro P a b c v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hbig : ∀ v ∈ ({0, o₁, o₂} : Finset ℕ), v ≠ 0 → F' ≤ st₂.f v :=
    cases3 (fun h' => absurd rfl h') (fun _ => by rw [fo₁]; linarith)
      (fun _ => by rw [f₂]; linarith)
  -- the two phases
  obtain ⟨st₃, hmid, hold, hlow⟩ := detached_phase hpar S hR hRs (2 * s) (by omega) π p1 p2 p3 hW
    u F' A₁ B hF' hFlo (by linarith) hB' {0, o₁, o₂} (by simp)
    (fun v hv => cases3 (P := fun v => v ∈ I) (hII hI0) (hII hm') (mem_insert_self _ _) v hv)
    (cases3 (fun h' => absurd rfl h') (fun _ => by rw [hpo₁]; simp)
      (fun _ => by rw [← ho₁]; simp))
    (fun v hv hv' => by
      rcases mem_insert.1 hv with rfl | hv
      · exact absurd (by simp) hv'
      · exact (mem_I0.1 hv).2.resolve_left fun h' => hv' (by simp [h']))
    st₂ g₂ lb₂' hbig
    (cases3 ⟨g₂.lv0, by rw [g₂.f0]; exact dvd_zero _⟩ ⟨lo₁, by rw [fo₁]; exact hAd⟩
      ⟨lv₂, by rw [f₂]; exact htd⟩)
    (cases3 (by rw [g₂.f0]; linarith) (by rw [fo₁]) (by rw [f₂]; linarith))
    (by rw [act₂, act₁]; simp [St.init])
    (by rw [Q₂]; exact ht1) (by rw [Q₂]; exact ht2.le) (by rw [Q₂]; dsimp only; linarith)
    (by rw [Q₂]; dsimp only; linarith) (by rw [Q₂]; exact dvd_sub hAd htd)
    (by rw [Q₂]; exact htd)
    ⟨o₂, by rw [lb₂']; simp, by rw [Q₂, f₂]⟩ (by omega)
  obtain ⟨st₄, g₄, hall, hact, hle, hold', hlow', hhole⟩ := traversal hpar S F' A₁ B
    (by push_cast at hFlo; nlinarith) (by linarith) hB' _ st₃ hmid
  refine ⟨st₄, g₄, hall, hact, fun v hv => (hle v hv).trans hA2.le, fun v hvQ hvs hv0 => ?_,
    fun k hk => ?_⟩
  · by_cases hv3 : v ∈ st₃.Lb
    · rw [hold' v hv3]
      rw [hmid.lb, mem_union, mem_biUnion] at hv3
      rcases hv3 with hv3 | ⟨k, hk, hvk⟩
      · rw [hold v hv3]; exact hBF.trans (hbig v hv3 hv0)
      · obtain ⟨j, hj, rfl⟩ := p3 k (mem_range.1 hk)
        exact hlow j hj (p4 j hj (mem_filter.2 ⟨hk, v, hvQ, hvk⟩)) v hvk
    · exact hlow' v hvs hv3
  · obtain ⟨h1, h2, h3, h4⟩ := hhole k hk
    exact ⟨h1, by linarith, by linarith, h4⟩

/-- **Anchor theorem.** Every rooted tree on `s` vertices (parent array, root `0`) has a consistent
labelling with labels at most `Cst * s`. -/
theorem anchor (s : ℕ) (par : ℕ → ℕ) (hpar : ∀ v, 1 ≤ v → v < s → par v < v) :
    ∃ f : ℕ → ℕ, Consistent s par f ∧ ∀ v < s, f v ≤ Cst * s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, ⟨rfl, by simp, by simp⟩, by simp⟩
  by_cases hd : ∃ v < s, ∀ e < 21, par^[e] v ∉ I0 s par
  · have hk := kap_pos
    have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have hk1 : (1 : ℤ) ≤ kap := hk
    obtain ⟨S, -, h⟩ := core hpar hd ∅ (kap * (3 * (s : ℤ) + 1)) _ 0 le_rfl le_rfl (by nlinarith)
    obtain ⟨st, hg, hall, hact, hle, -⟩ := h (by simp)
    refine ⟨_, hg.consistent hpar hall hact, fun v hv => ?_⟩
    have h1 := hle v (hall v hv)
    rw [Int.toNat_le]
    have h2 : ((Cst * s : ℕ) : ℤ) = 16388 * (kap * s) := by
      simp only [Cst, kap]; push_cast; ring
    rw [h2]; nlinarith
  · exact anchor_shallow hs hpar hd

/-- A six-edge connection at positions 9–15 of a path labelled `x`: `U = x 9 ≥ A - 900 F`,
`0 < c = x 15 ≤ 61 F`, and the five interior labels in the form of `connect6`. -/
def HoleAt (F A : ℤ) (x : ℕ → ℤ) : Prop :=
  0 < x 15 ∧ x 15 ≤ 61 * F ∧ A - 900 * F ≤ x 9 ∧
  ∃ T Y : ℤ, x 9 = x 15 + 2 * T ∧ T < 3 * Y ∧ 3 * Y < 2 * T ∧
    x 10 = Y ∧ x 11 = x 9 - Y ∧ x 12 = x 9 - 2 * Y ∧ x 13 = T - Y ∧ x 14 = x 15 + T - Y

/-- **Anchor with holes** (`degree.tex`, "Few leaves elsewhere"). `g i` are `r ≥ 1` disjoint bare
downward segments of `43` vertices, `Q` a protected set of at most `r / 2` vertices. -/
theorem anchor_holes (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {r : ℕ} (hr : 1 ≤ r)
    (g : ℕ → ℕ → ℕ) (hs : ∀ i < r, ∀ t < 43, g i t < s) (h0 : ∀ i < r, ∀ t < 43, g i t ≠ 0)
    (hg : ∀ i < r, ∀ t, t + 1 < 43 → par (g i (t + 1)) = g i t)
    (hbare : ∀ i < r, ∀ t, t + 1 < 43 → ∀ v < s, v ≠ 0 → par v = g i t → v = g i (t + 1))
    (hdis : ∀ i < r, ∀ i' < r, ∀ t < 43, ∀ t' < 43, g i t = g i' t' → i = i')
    (Q : Finset ℕ) (hQ : 2 * Q.card ≤ r) (F A B : ℤ) (hF : kap * (3 * (s : ℤ) + 1) ≤ F)
    (hA : 4097 * F ≤ A) (hB : 3 ^ 21 * B + s ≤ F) :
    ∃ f : ℕ → ℕ, Consistent s par f ∧ (∀ v < s, (f v : ℤ) ≤ A) ∧
      (∀ v ∈ Q, v < s → v ≠ 0 → B ≤ f v) ∧
      ∀ i < r, ∃ t, t + 20 ≤ 43 ∧ HoleAt F (A - F) fun j => (f (g i (t + j)) : ℤ) := by
  have hnI0 : ∀ i < r, ∀ t, 1 ≤ t → t < 43 → g i t ∉ I0 s par := by
    intro i hi t ht1 ht h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    have := (mem_I0.1 h).2.resolve_left (h0 i hi _ ht)
    rw [hg i hi t ht] at this
    exact h0 i hi t (by omega) this
  have hit : ∀ e ≤ 42, par^[e] (g 0 42) = g 0 (42 - e) := by
    intro e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro he
      rw [Function.iterate_succ_apply', ih (by omega), show 42 - e = 42 - (e + 1) + 1 by omega]
      exact hg 0 hr _ (by omega)
  obtain ⟨S, hSI, h⟩ := core hpar ⟨g 0 42, hs 0 hr 42 (by omega), fun e he => by
    rw [hit e (by omega)]; exact hnI0 0 hr _ (by omega) (by omega)⟩ Q F A B hF hA hB
  have hseg : ∀ i < r, ∃ k < S.R, ∃ t, t + 20 ≤ 43 ∧ ∀ j < 20, S.σ k j = g i (t + j) :=
    fun i hi => Sel.segment (hs i hi) (h0 i hi) (hg i hi) (hbare i hi) fun t ht1 ht hI => by
      rcases hSI _ hI with h' | ⟨h', -⟩
      · exact hnI0 i hi t (by omega) ht h'
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        rw [show t + 2 = t + 1 + 1 by omega, hg i hi (t + 1) (by omega)] at h'
        exact hnI0 i hi (t + 1) (by omega) (by omega) h'
  choose! k hkR t ht hk using hseg
  have hrR : r ≤ S.R := by
    have := card_le_card_of_injOn (s := range r) (t := range S.R) k
      (fun i hi => mem_range.2 (hkR i (mem_range.1 hi))) fun i hi i' hi' he => by
        have hi := mem_range.1 hi
        have hi' := mem_range.1 hi'
        have e1 := hk i hi 0 (by omega)
        have e2 := hk i' hi' 0 (by omega)
        have h1 := ht i hi
        have h2 := ht i' hi'
        rw [he, e2] at e1
        exact (hdis i' hi' i hi _ (by omega) _ (by omega) e1).symm
    simpa using this
  obtain ⟨st, hgd, hall, hact, hle, hlow, hhole⟩ := h (hQ.trans hrR)
  refine ⟨_, hgd.consistent hpar hall hact, fun v hv => ?_, fun v hvQ hv hv0 => ?_,
    fun i hi => ⟨t i, ht i hi, ?_⟩⟩
  · rw [hgd.cast_toNat (hall v hv)]; exact hle v (hall v hv)
  · rw [hgd.cast_toNat (hall v hv)]; exact hlow v hvQ hv hv0
  · have hc : ∀ j < 20, (((st.f (g i (t i + j))).toNat : ℕ) : ℤ) = st.f (S.σ (k i) j) :=
      fun j hj => by
        have := ht i hi
        rw [hgd.cast_toNat (hall _ (hs i hi _ (by omega))), hk i hi j hj]
    have := hhole (k i) (hkR i hi)
    simpa only [HoleAt, HoleOK, hc 9 (by omega), hc 10 (by omega), hc 11 (by omega),
      hc 12 (by omega), hc 13 (by omega), hc 14 (by omega), hc 15 (by omega)] using this

open RandomTree in
/-- **Trees with one dominant pile of leaves are graceful** (Class 2, case (a) of `degree.tex`). -/
theorem graceful_of_big_pile {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsTree) (z : Fin n) (L : Finset (Fin n)) (hL : ∀ v ∈ L, G.Adj z v ∧ G.degree v = 1)
    (hn : Cst * (n - L.card) < n) : Graceful G := by
  classical
  obtain ⟨R⟩ := Prune.rooted hG z
  have only : ∀ v ∈ L, ∀ w, G.Adj v w → w = z := fun v hv w hw => by
    obtain ⟨y, hy⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree v).trans (hL v hv).2)
    have h1 : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 hw
    have h2 : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).2 (hL v hv).1.symm
    rw [hy, mem_singleton] at h1 h2
    rw [h1, h2]
  have hzL : z ∉ L := fun h' => G.loopless z (hL z h').1
  refine graceful_of_core R Lᶜ (mem_compl.2 hzL) (fun v hv => ?_) (fun v hv => ?_) fun par hpar => ?_
  · have hvL : v ∈ L := by simpa using hv
    exact only v hvL _ (R.step v fun h' => hzL (h' ▸ hvL))
  · by_cases hvz : v = z
    · rw [hvz, R.top]; exact mem_compl.2 hzL
    · exact mem_compl.2 fun h' => hvz (only _ h' v (R.step v hvz).symm)
  · obtain ⟨f, hf, hle⟩ := anchor _ par hpar
    refine ⟨f, hf, fun v hv => (hle v hv).trans_lt ?_⟩
    rwa [card_compl, Fintype.card_fin]

end LargeTrees.ManyLeaves.Anchor

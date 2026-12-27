import Mathlib

/-!
# Lemma `signed` (`density/ports.tex`)

Every rooted tree on `s` vertices, given as a parent array (`par v < v` for `1 ≤ v < s`, root `0`),
has a signed consistent labelling: `f 0 = 0`, the absolute labels of the nonroot vertices are nonzero,
distinct, and equal as a multiset to the edge lengths `|f v - f (par v)|`; all labels have modulus
at most `256 s + 1032` (the paper states `512 s`; only a linear bound is used later).

Proof (the paper's gadgets, processed in index order; the order is ours). At an input `p` with
unassigned children `U`: at the root each child gets its own seed `y`; otherwise two children get
`y, p - y`; a last child `u` gets `y, p - y, p - 2y` along a path `u, b, c` when `u` has a grandchild,
and `p / 2` (a half) otherwise. Seeds are multiples of `4` near `p / 2` and avoid every collision
`2^i |x| = 2^j |x'|`, `i, j < 3`, so halves and quarters stay distinct.

General form `signed_from` (for the large sites of Class 2): the vertices of `E.A₀` have prescribed
labels `E.f₀`; `E.D ⊆ E.A₀` are reserved labels at vertices without children; the seed at a parent with label `q` is
`≡ E.y₀ q mod 4 Λ`, and all labels stay in a class `E.C`. `signed` is the case without prescriptions.
-/

open Finset

namespace LargeTrees.ManyLeaves

/-- At most one seed per affine constraint is bad. -/
theorem exists_avoid {ι : Type*} [DecidableEq ι] (C : Finset ℤ) (I : Finset ι) (α β : ι → ℤ)
    (h : ∀ i ∈ I, α i ≠ 0 ∨ β i ≠ 0) (hc : I.card < C.card) :
    ∃ y ∈ C, ∀ i ∈ I, α i * y + β i ≠ 0 := by
  have hle : ∀ i ∈ I, (C.filter fun y => α i * y + β i = 0).card ≤ 1 := by
    intro i hi
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_cases h0 : α i = 0
    · rw [h0, zero_mul, zero_add] at ha
      rcases h i hi with h1 | h1
      · exact absurd h0 h1
      · exact absurd ha.2 h1
    · exact mul_left_cancel₀ h0 (by linarith [ha.2, hb.2])
  have hbad : (C.filter fun y => ∃ i ∈ I, α i * y + β i = 0) ⊆
      I.biUnion fun i => C.filter fun y => α i * y + β i = 0 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hy ⊢
    obtain ⟨hyC, i, hi, he⟩ := hy
    exact ⟨i, hi, hyC, he⟩
  have hcard : (C.filter fun y => ∃ i ∈ I, α i * y + β i = 0).card < C.card := by
    calc _ ≤ _ := Finset.card_le_card hbad
      _ ≤ ∑ i ∈ I, (C.filter fun y => α i * y + β i = 0).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum hle
      _ = I.card := by simp
      _ < C.card := hc
  obtain ⟨y, hyC, hy⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcard
  exact ⟨y, hyC, fun i hi h0 => hy (Finset.mem_filter.2 ⟨hyC, i, hi, h0⟩)⟩

/-- Number of seed trials on each side. -/
def Kc (s : ℕ) : ℕ := 32 * s + 128

/-- Half the label bound. -/
def Gc (Λ s : ℕ) : ℤ := Λ * (4 * Kc s + 4)

/-- Seed candidates near `p / 2`: the residue `y₀` modulo `4 Λ`. -/
def cand (Λ : ℕ) (y₀ : ℤ) (s : ℕ) (p : ℤ) : Finset ℤ :=
  (Finset.range (2 * Kc s)).image fun t : ℕ => y₀ + (4 * Λ : ℤ) * ((p - 2 * y₀) / (8 * Λ) + ((t : ℤ) - Kc s))

theorem card_cand {Λ : ℕ} (hΛ : 0 < Λ) (y₀ : ℤ) (s : ℕ) (p : ℤ) : (cand Λ y₀ s p).card = 2 * Kc s := by
  unfold cand
  have h4 : (4 * Λ : ℤ) ≠ 0 := by positivity
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have := mul_left_cancel₀ h4 (add_left_cancel h); simpa using this), Finset.card_range]

theorem cand_spec {Λ s : ℕ} (hΛ : 0 < Λ) {y₀ p y : ℤ} (hy : y ∈ cand Λ y₀ s p) :
    (4 * Λ : ℤ) ∣ y - y₀ ∧ |2 * y - p| ≤ 2 * Gc Λ s := by
  unfold cand at hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
  have ht' : (t : ℤ) + 1 ≤ 2 * Kc s := by exact_mod_cast Finset.mem_range.1 ht
  refine ⟨by rw [add_sub_cancel_left]; exact dvd_mul_right _ _, ?_⟩
  have hL : (0 : ℤ) < Λ := by exact_mod_cast hΛ
  have h1 := Int.emod_add_ediv (p - 2 * y₀) (8 * Λ)
  have h2 := Int.emod_nonneg (p - 2 * y₀) (by positivity : (8 * Λ : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos (p - 2 * y₀) (by positivity : (0 : ℤ) < 8 * Λ)
  have h4 : (0 : ℤ) ≤ Λ * t := by positivity
  have h5 := mul_le_mul_of_nonneg_left ht' hL.le
  rw [abs_le]
  unfold Gc
  constructor <;> nlinarith

/-- Prescribed start of the labelling. -/
structure Start where
  /-- prescribed vertices -/
  A₀ : Finset ℕ
  /-- reserved labels: prescribed vertices without children -/
  D : Finset ℕ
  /-- prescribed labels -/
  f₀ : ℕ → ℤ
  /-- seeds are prescribed modulo `4 Λ` -/
  Λ : ℕ
  /-- residue of the seed at a parent with label `q` -/
  y₀ : ℤ → ℤ
  /-- class of the labels -/
  C : ℤ → Prop
  /-- numbers which no new label may hit -/
  Res : Finset ℤ

/-- Output forms `y, p - y, p - 2y`. -/
def fa : Fin 3 → ℤ := ![1, -1, -2]
def fb : Fin 3 → ℤ := ![0, 1, 1]

theorem fa_ne (k : Fin 3) : fa k ≠ 0 := by fin_cases k <;> decide

theorem forms_indep : ∀ k k' : Fin 3, k ≠ k' → ∀ i j : Fin 3, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    (2 : ℤ) ^ (i : ℕ) * fa k - σ * 2 ^ (j : ℕ) * fa k' ≠ 0 ∨
      (2 : ℤ) ^ (i : ℕ) * fb k - σ * 2 ^ (j : ℕ) * fb k' ≠ 0 := by
  intro k k' hk i j σ hσ
  rcases hσ with rfl | rfl <;> fin_cases k <;> fin_cases k' <;> fin_cases i <;> fin_cases j <;>
    simp_all [fa, fb]

theorem abs_scale (i : ℕ) (x : ℤ) : (2 : ℤ) ^ i * |x| = |2 ^ i * x| := by
  rw [abs_mul, abs_pow, abs_two]

/-- **Good seed.** Among the candidates there is a seed whose outputs (forms in `J`) are nonzero and
avoid every collision `2^i |x| = 2^j |x'|` with the old labels and with each other. -/
theorem good_seed {Λ : ℕ} (hΛ : 0 < Λ) (y₀ : ℤ) {s : ℕ} {A : Finset ℕ} (hA : A.card ≤ s) (f : ℕ → ℤ) (p : ℤ)
    (J : Finset (Fin 3)) (hJ : p ≠ 0 ∨ J.card ≤ 1) :
    ∃ y ∈ cand Λ y₀ s p, (∀ k ∈ J, fa k * y + fb k * p ≠ 0) ∧
      (∀ k ∈ J, ∀ w ∈ A, ∀ i j : Fin 3,
        (2 : ℤ) ^ (i : ℕ) * |fa k * y + fb k * p| ≠ 2 ^ (j : ℕ) * |f w|) ∧
      (∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → ∀ i j : Fin 3,
        (2 : ℤ) ^ (i : ℕ) * |fa k * y + fb k * p| ≠ 2 ^ (j : ℕ) * |fa k' * y + fb k' * p|) := by
  classical
  let sg : Bool → ℤ := fun σ => if σ then 1 else -1
  let T : Finset (Option (ℕ ⊕ Fin 3)) :=
    insert none (A.image (fun w => some (Sum.inl w)) ∪ J.image (fun k => some (Sum.inr k)))
  let I : Finset (Fin 3 × Option (ℕ ⊕ Fin 3) × Fin 3 × Fin 3 × Bool) := J ×ˢ T ×ˢ univ
  let α : Fin 3 × Option (ℕ ⊕ Fin 3) × Fin 3 × Fin 3 × Bool → ℤ := fun x =>
    match x with
    | (k, none, _, _, _) => fa k
    | (k, some (Sum.inl _), i, _, _) => 2 ^ (i : ℕ) * fa k
    | (k, some (Sum.inr k'), i, j, σ) =>
        if k = k' then 0 else 2 ^ (i : ℕ) * fa k - sg σ * 2 ^ (j : ℕ) * fa k'
  let β : Fin 3 × Option (ℕ ⊕ Fin 3) × Fin 3 × Fin 3 × Bool → ℤ := fun x =>
    match x with
    | (k, none, _, _, _) => fb k * p
    | (k, some (Sum.inl w), i, j, σ) => 2 ^ (i : ℕ) * (fb k * p) - sg σ * 2 ^ (j : ℕ) * f w
    | (k, some (Sum.inr k'), i, j, σ) =>
        if k = k' then 1 else (2 ^ (i : ℕ) * fb k - sg σ * 2 ^ (j : ℕ) * fb k') * p
  have hsg : ∀ σ, sg σ = 1 ∨ sg σ = -1 := fun σ => by cases σ <;> simp [sg]
  have hJ3 : J.card ≤ 3 := by
    calc J.card ≤ (univ : Finset (Fin 3)).card := Finset.card_le_univ J
      _ = 3 := by simp
  have hT : T.card ≤ s + 4 := by
    calc T.card ≤ (A.image (fun w => some (Sum.inl w)) ∪
          J.image (fun k => some (Sum.inr k))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (A.image (fun w => some (Sum.inl w) : ℕ → Option (ℕ ⊕ Fin 3))).card +
          (J.image (fun k => some (Sum.inr k) : Fin 3 → Option (ℕ ⊕ Fin 3))).card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ A.card + J.card + 1 :=
          Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ ≤ s + 4 := by omega
  have hI : I.card < (cand Λ y₀ s p).card := by
    rw [card_cand hΛ]
    simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    unfold Kc
    have := Nat.mul_le_mul hJ3 (Nat.mul_le_mul_right 18 hT)
    nlinarith
  have hαβ : ∀ x ∈ I, α x ≠ 0 ∨ β x ≠ 0 := by
    rintro ⟨k, c, i, j, σ⟩ hx
    simp only [I, T, Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, and_true] at hx
    rcases c with _ | w | k'
    · exact Or.inl (fa_ne k)
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ two_ne_zero) (fa_ne k))
    · simp only [α, β]
      by_cases hkk : k = k'
      · right; rw [if_pos hkk]; exact one_ne_zero
      · rw [if_neg hkk, if_neg hkk]
        rcases forms_indep k k' hkk i j (sg σ) (hsg σ) with h1 | h1
        · exact Or.inl h1
        · right
          rcases hJ with hp | hJ1
          · exact mul_ne_zero h1 hp
          · exfalso
            obtain ⟨hk, hc⟩ := hx
            rcases hc with hc | ⟨⟨w, _, hw⟩ | ⟨k'', hk'', hc⟩⟩
            · cases hc
            · cases hw
            · cases hc
              exact hkk (Finset.card_le_one.1 hJ1 k hk k' hk'')
  obtain ⟨y, hyC, hy⟩ := exists_avoid (cand Λ y₀ s p) I α β hαβ hI
  refine ⟨y, hyC, fun k hk => ?_, fun k hk w hw i j => ?_, fun k hk k' hk' hkk i j => ?_⟩
  · have := hy (k, none, 0, 0, true) (by simp [I, T, hk])
    simpa [α, β] using this
  · intro he
    rw [abs_scale, abs_scale, abs_eq_abs] at he
    rcases he with he | he
    · have := hy (k, some (Sum.inl w), i, j, true) (by simp [I, T, hk, hw])
      apply this
      simp only [α, β, sg, if_true]
      linear_combination he
    · have := hy (k, some (Sum.inl w), i, j, false) (by simp [I, T, hk, hw])
      apply this
      simp only [α, β, sg, Bool.false_eq_true, if_false]
      linear_combination he
  · intro he
    rw [abs_scale, abs_scale, abs_eq_abs] at he
    rcases he with he | he
    · have := hy (k, some (Sum.inr k'), i, j, true) (by simp [I, T, hk, hk'])
      apply this
      simp only [α, β, sg, if_true, if_neg hkk]
      linear_combination he
    · have := hy (k, some (Sum.inr k'), i, j, false) (by simp [I, T, hk, hk'])
      apply this
      simp only [α, β, sg, Bool.false_eq_true, if_false, if_neg hkk]
      linear_combination he

/-- The same with reserved numbers `R`. -/
theorem good_seed' {Λ : ℕ} (hΛ : 0 < Λ) (y₀ : ℤ) {s : ℕ} {A : Finset ℕ} (hA : ∀ v ∈ A, v < s) (R : Finset ℤ) (f : ℕ → ℤ) (p : ℤ)
    (J : Finset (Fin 3)) (hJ : p ≠ 0 ∨ J.card ≤ 1) :
    ∃ y ∈ cand Λ y₀ (s + R.card) p, (∀ k ∈ J, fa k * y + fb k * p ≠ 0) ∧
      (∀ k ∈ J, ∀ w ∈ A, ∀ i j : Fin 3,
        (2 : ℤ) ^ (i : ℕ) * |fa k * y + fb k * p| ≠ 2 ^ (j : ℕ) * |f w|) ∧
      (∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → ∀ i j : Fin 3,
        (2 : ℤ) ^ (i : ℕ) * |fa k * y + fb k * p| ≠ 2 ^ (j : ℕ) * |fa k' * y + fb k' * p|) ∧
      ∀ k ∈ J, ∀ r ∈ R, ∀ i j : Fin 3, (2 : ℤ) ^ (i : ℕ) * |fa k * y + fb k * p| ≠ 2 ^ (j : ℕ) * |r| := by
  obtain ⟨g, g1, g2⟩ : ∃ g : ℕ → ℤ, (∀ w < s, g w = f w) ∧ ∀ r ∈ R, ∃ w, s ≤ w ∧ w < s + R.card ∧ g w = r :=
    ⟨fun w => if w < s then f w else if h : w - s < R.card then (R.equivFin.symm ⟨w - s, h⟩ : ℤ) else 0,
      fun w hw => if_pos hw, fun r hr => ⟨s + R.equivFin ⟨r, hr⟩, by omega, by have := (R.equivFin ⟨r, hr⟩).2; omega, by
        simp⟩⟩
  obtain ⟨y, h1, h2, h3, h4⟩ := good_seed hΛ y₀ (s := s + R.card) (A := A ∪ Finset.Ico s (s + R.card))
    ((Finset.card_le_card (t := Finset.range (s + R.card)) fun v hv => Finset.mem_range.2 (by
      rcases Finset.mem_union.1 hv with h | h
      · have := hA v h; omega
      · exact (Finset.mem_Ico.1 h).2)).trans (Finset.card_range _).le) g p J hJ
  refine ⟨y, h1, h2, fun k hk w hw => ?_, h4, fun k hk r hr => ?_⟩
  · rw [← g1 w (hA w hw)]; exact h3 k hk w (Finset.mem_union_left _ hw)
  · obtain ⟨w, w1, w2, rfl⟩ := g2 r hr
    exact h3 k hk w (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨w1, w2⟩))

/-- Vertex roles: seeded (`ord`, labels `≡ 0 mod 4`), half and quarter of a seeded label, and seeded
leaves below a half (`leafy`). -/
inductive Ty | ord | half | quarter | leafy
  deriving DecidableEq

/-- Roles carrying their own seed. -/
def Seed (t : Ty) : Prop := t = .ord ∨ t = .leafy

/-- State after processing the inputs `< p`: assigned vertices `A`, roles, labels. -/
structure Inv (E : Start) (s : ℕ) (par : ℕ → ℕ) (A : Finset ℕ) (ty : ℕ → Ty) (f : ℕ → ℤ) (p : ℕ) : Prop where
  mem : ∀ v ∈ A, 1 ≤ v ∧ v < s
  cl : ∀ v ∈ A, par v ∈ A ∨ par v = 0
  pos : ∀ v, 1 ≤ v → v < s → par v < p → v ∈ A
  ps : p ≤ s
  bal : A.val.map (fun v => (f v).natAbs) = A.val.map (fun v => (f v - f (par v)).natAbs)
  f0 : f 0 = 0
  ne : ∀ v ∈ A, f v ≠ 0
  bd : ∀ v ∈ A, |f v| ≤ 2 * Gc E.Λ (s + E.Res.card)
  ord4 : ∀ v ∈ A, v ∉ E.D → ty v = .ord → 4 ∣ f v
  hΛ : 0 < E.Λ
  hC0 : E.C 0
  hy₀ : ∀ q y, E.C q → (4 * E.Λ : ℤ) ∣ y - E.y₀ q → 4 ∣ y ∧ E.C y ∧ E.C (q - y) ∧ E.C (q - 2 * y)
  hC2 : ∀ x, E.C (2 * x) → E.C x
  keep : ∀ v ∈ E.A₀, v ∈ A ∧ f v = E.f₀ v
  hD : ∀ v ∈ E.D, v ∈ E.A₀ ∧ ∀ w, 1 ≤ w → w < s → par w ≠ v
  hDi : ∀ v ∈ E.D, ∀ w ∈ E.D, |E.f₀ v| = |E.f₀ w| → v = w
  cls : ∀ v ∈ A, E.C (f v)
  sep : ∀ v ∈ A, ∀ w ∈ A, Seed (ty v) → Seed (ty w) → v ≠ w → ¬(v ∈ E.D ∧ w ∈ E.D) → ∀ i j : Fin 3,
    (2 : ℤ) ^ (i : ℕ) * |f v| ≠ 2 ^ (j : ℕ) * |f w|
  half : ∀ v ∈ A, ty v = .half → par v ∈ A ∧ ty (par v) = .ord ∧ 2 * f v = f (par v)
  quar : ∀ v ∈ A, ty v = .quarter → par v ∈ A ∧ ty (par v) = .half ∧ 2 * f v = f (par v)
  hsib : ∀ v ∈ A, (ty v = .half ∨ ty v = .quarter) → ∀ w, 1 ≤ w → w < s → par w = par v → w ∈ A
  huniq : ∀ v ∈ A, ∀ w ∈ A, (ty v = .half ∨ ty v = .quarter) → (ty w = .half ∨ ty w = .quarter) →
    par v = par w → v = w
  leaf : ∀ v ∈ A, (ty v = .leafy ∨ ty v = .quarter) → ∀ w, 1 ≤ w → w < s → par w ≠ v
  hleaf : ∀ v ∈ A, ty v = .half → ∀ w, 1 ≤ w → w < s → par w = v → ∀ x, 1 ≤ x → x < s →
    par x ≠ w
  res : ∀ v ∈ A, v ∉ E.A₀ → Seed (ty v) → ∀ r ∈ E.Res, ∀ i j : Fin 3, (2 : ℤ) ^ (i : ℕ) * |f v| ≠ 2 ^ (j : ℕ) * |r|

/-- Adding a locally balanced gadget `N`. -/
theorem Inv.extend {E : Start} {s : ℕ} {par : ℕ → ℕ} {A : Finset ℕ} {ty : ℕ → Ty} {f : ℕ → ℤ} {p : ℕ}
    (h : Inv E s par A ty f p) (N : Finset ℕ) (ty' : ℕ → Ty) (f' : ℕ → ℤ)
    (hdisj : Disjoint A N) (hty : ∀ v ∉ N, ty' v = ty v) (hf : ∀ v ∉ N, f' v = f v)
    (hNmem : ∀ v ∈ N, 1 ≤ v ∧ v < s)
    (hNcl : ∀ v ∈ N, par v ∈ A ∨ par v ∈ N ∨ par v = 0)
    (hNbal : N.val.map (fun v => (f' v).natAbs) = N.val.map (fun v => (f' v - f' (par v)).natAbs))
    (hNne : ∀ v ∈ N, f' v ≠ 0) (hNbd : ∀ v ∈ N, |f' v| ≤ 2 * Gc E.Λ (s + E.Res.card))
    (hNord4 : ∀ v ∈ N, ty' v = .ord → 4 ∣ f' v) (hNcls : ∀ v ∈ N, E.C (f' v))
    (hNsep : ∀ v ∈ N, ∀ w ∈ A ∪ N, Seed (ty' v) → Seed (ty' w) → v ≠ w → ∀ i j : Fin 3,
      (2 : ℤ) ^ (i : ℕ) * |f' v| ≠ 2 ^ (j : ℕ) * |f' w|)
    (hNhalf : ∀ v ∈ N, ty' v = .half →
      par v ∈ A ∪ N ∧ ty' (par v) = .ord ∧ 2 * f' v = f' (par v))
    (hNquar : ∀ v ∈ N, ty' v = .quarter →
      par v ∈ A ∪ N ∧ ty' (par v) = .half ∧ 2 * f' v = f' (par v))
    (hNsib : ∀ v ∈ N, (ty' v = .half ∨ ty' v = .quarter) → ∀ w, 1 ≤ w → w < s →
      par w = par v → w ∈ A ∪ N)
    (hNuniq : ∀ v ∈ N, ∀ w ∈ A ∪ N, (ty' v = .half ∨ ty' v = .quarter) →
      (ty' w = .half ∨ ty' w = .quarter) → par v = par w → v = w)
    (hNleaf : ∀ v ∈ N, (ty' v = .leafy ∨ ty' v = .quarter) → ∀ w, 1 ≤ w → w < s → par w ≠ v)
    (hNhleaf : ∀ v ∈ N, ty' v = .half → ∀ w, 1 ≤ w → w < s → par w = v → ∀ x, 1 ≤ x → x < s →
      par x ≠ w)
    (hNres : ∀ v ∈ N, Seed (ty' v) → ∀ r ∈ E.Res, ∀ i j : Fin 3, (2 : ℤ) ^ (i : ℕ) * |f' v| ≠ 2 ^ (j : ℕ) * |r|) :
    Inv E s par (A ∪ N) ty' f' p := by
  have hAN : ∀ v ∈ A, v ∉ N := fun v hv hvN => Finset.disjoint_left.1 hdisj hv hvN
  have h0N : (0 : ℕ) ∉ N := fun h0 => by have := (hNmem 0 h0).1; omega
  have hparA : ∀ v ∈ A, par v ∉ N := fun v hv => by
    rcases h.cl v hv with h1 | h1
    · exact hAN _ h1
    · rw [h1]; exact h0N
  refine ⟨?_, ?_, ?_, h.ps, ?_, ?_, ?_, ?_, ?_, h.hΛ, h.hC0, h.hy₀, h.hC2, ?_, h.hD, h.hDi, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact h.mem v hv
    · exact hNmem v hv
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases h.cl v hv with h1 | h1
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr h1
    · rcases hNcl v hv with h1 | h1 | h1
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inl (Finset.mem_union_right _ h1)
      · exact Or.inr h1
  · intro v h1 h2 h3
    exact Finset.mem_union_left _ (h.pos v h1 h2 h3)
  · have hval : (A.disjUnion N hdisj).val = A.val + N.val := rfl
    rw [← Finset.disjUnion_eq_union _ _ hdisj, hval, Multiset.map_add,
      Multiset.map_add, hNbal]
    congr 1
    have e1 : A.val.map (fun v => (f' v).natAbs) = A.val.map (fun v => (f v).natAbs) :=
      Multiset.map_congr rfl fun v hv => by rw [hf v (hAN v hv)]
    have e2 : A.val.map (fun v => (f' v - f' (par v)).natAbs) =
        A.val.map (fun v => (f v - f (par v)).natAbs) :=
      Multiset.map_congr rfl fun v hv => by rw [hf v (hAN v hv), hf _ (hparA v hv)]
    rw [e1, e2]
    exact h.bal
  · rw [hf 0 h0N]; exact h.f0
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [hf v (hAN v hv)]; exact h.ne v hv
    · exact hNne v hv
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [hf v (hAN v hv)]; exact h.bd v hv
    · exact hNbd v hv
  · intro v hv hD ht
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [hf v (hAN v hv)]; rw [hty v (hAN v hv)] at ht; exact h.ord4 v hv hD ht
    · exact hNord4 v hv ht
  · intro v hv
    obtain ⟨h1, h2⟩ := h.keep v hv
    exact ⟨Finset.mem_union_left _ h1, by rw [hf v (hAN v h1), h2]⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [hf v (hAN v hv)]; exact h.cls v hv
    · exact hNcls v hv
  · intro v hv w hw h1 h2 hvw hvD i j
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rcases Finset.mem_union.1 hw with hw' | hw'
      · rw [hf v (hAN v hv'), hf w (hAN w hw')]
        rw [hty v (hAN v hv')] at h1
        rw [hty w (hAN w hw')] at h2
        exact h.sep v hv' w hw' h1 h2 hvw hvD i j
      · exact fun he => hNsep w hw' v hv h2 h1 (Ne.symm hvw) j i he.symm
    · exact hNsep v hv' w hw h1 h2 hvw i j
  · intro v hv ht
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hty v (hAN v hv')] at ht
      obtain ⟨h1, h2, h3⟩ := h.half v hv' ht
      refine ⟨Finset.mem_union_left _ h1, ?_, ?_⟩
      · rw [hty _ (hAN _ h1)]; exact h2
      · rw [hf v (hAN v hv'), hf _ (hAN _ h1)]; exact h3
    · exact hNhalf v hv' ht
  · intro v hv ht
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hty v (hAN v hv')] at ht
      obtain ⟨h1, h2, h3⟩ := h.quar v hv' ht
      refine ⟨Finset.mem_union_left _ h1, ?_, ?_⟩
      · rw [hty _ (hAN _ h1)]; exact h2
      · rw [hf v (hAN v hv'), hf _ (hAN _ h1)]; exact h3
    · exact hNquar v hv' ht
  · intro v hv ht w h1 h2 h3
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hty v (hAN v hv')] at ht
      exact Finset.mem_union_left _ (h.hsib v hv' ht w h1 h2 h3)
    · exact hNsib v hv' ht w h1 h2 h3
  · intro v hv w hw h1 h2 h3
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rcases Finset.mem_union.1 hw with hw' | hw'
      · rw [hty v (hAN v hv')] at h1
        rw [hty w (hAN w hw')] at h2
        exact h.huniq v hv' w hw' h1 h2 h3
      · exact (hNuniq w hw' v hv h2 h1 h3.symm).symm
    · exact hNuniq v hv' w hw h1 h2 h3
  · intro v hv ht
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hty v (hAN v hv')] at ht; exact h.leaf v hv' ht
    · exact hNleaf v hv' ht
  · intro v hv ht
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hty v (hAN v hv')] at ht; exact h.hleaf v hv' ht
    · exact hNhleaf v hv' ht
  · intro v hv hA ht
    rcases Finset.mem_union.1 hv with hv' | hv'
    · rw [hf v (hAN v hv')]; rw [hty v (hAN v hv')] at ht; exact h.res v hv' hA ht
    · exact hNres v hv' ht

section Gadgets

variable {E : Start} {s : ℕ} {par : ℕ → ℕ} {A : Finset ℕ} {ty : ℕ → Ty} {f : ℕ → ℤ} {p : ℕ}

theorem Inv.card_le (h : Inv E s par A ty f p) : A.card ≤ s :=
  (Finset.card_le_card (fun v hv => Finset.mem_range.2 (h.mem v hv).2)).trans
    (Finset.card_range s).le

theorem abs_out {G q y : ℤ} (hq : |q| ≤ 2 * G) (hy : |2 * y - q| ≤ 2 * G) :
    |y| ≤ 2 * G ∧ |q - y| ≤ 2 * G ∧ |q - 2 * y| ≤ 2 * G := by
  simp only [abs_le] at *
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Inv.lt (h : Inv E s par A ty f p) : ∀ v ∈ A, v < s := fun v hv => (h.mem v hv).2

/-- A vertex with a child is not reserved. -/
theorem Inv.nD (h : Inv E s par A ty f p) {v w : ℕ} (hw : 1 ≤ w ∧ w < s) (e : par w = v) : v ∉ E.D := fun hd =>
  (h.hD v hd).2 w hw.1 hw.2 e

/-- Root gadget: a child of the root gets its own seed. -/
theorem Inv.root (h : Inv E s par A ty f 0) {u : ℕ} (hu1 : 1 ≤ u) (hus : u < s) (hpu : par u = 0)
    (huA : u ∉ A) : ∃ ty' f', Inv E s par (A ∪ {u}) ty' f' 0 := by
  obtain ⟨y, hyC, hy0, hy1, -, hyR⟩ := good_seed' h.hΛ (E.y₀ 0) h.lt E.Res f 0 {0} (Or.inr (by simp))
  have hy0' : y ≠ 0 := by simpa [fa, fb] using hy0 0 (by simp)
  have hy1' : ∀ w ∈ A, ∀ i j : Fin 3, (2 : ℤ) ^ (i : ℕ) * |y| ≠ 2 ^ (j : ℕ) * |f w| := by
    intro w hw i j; simpa [fa, fb] using hy1 0 (by simp) w hw i j
  obtain ⟨hyL, hyb⟩ := cand_spec h.hΛ hyC
  obtain ⟨hy4, hyC1, -, -⟩ := h.hy₀ 0 y h.hC0 hyL
  have hG : 0 ≤ Gc E.Λ (s + E.Res.card) := by unfold Gc; positivity
  have hub : |y| ≤ 2 * Gc E.Λ (s + E.Res.card) :=
    (abs_out (q := 0) (by rw [abs_zero]; linarith) (by simpa using hyb)).1
  have hu0 : (0 : ℕ) ≠ u := by omega
  refine ⟨Function.update ty u .ord, Function.update f u y, h.extend {u} _ _
    (Finset.disjoint_singleton_right.2 huA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro v hv; rw [Finset.mem_singleton] at hv; simp [Function.update_apply, hv]
  · intro v hv; rw [Finset.mem_singleton] at hv; simp [Function.update_apply, hv]
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact ⟨hu1, hus⟩
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact Or.inr (Or.inr hpu)
  · simp [Function.update_apply, hpu, hu0, h.f0]
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; simpa using hy0'
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; simpa using hub
  · intro v hv _; rw [Finset.mem_singleton] at hv; subst hv; simpa using hy4
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; simpa using hyC1
  · intro v hv w hw _ _ hvw i j
    rw [Finset.mem_singleton] at hv; subst hv
    have hwA : w ∈ A := by
      rcases Finset.mem_union.1 hw with hw | hw
      · exact hw
      · exact absurd (Finset.mem_singleton.1 hw).symm hvw
    have hwu : w ≠ v := fun e => hvw e.symm
    simpa [Function.update_apply, hwu] using hy1' w hwA i j
  rotate_right
  · intro v hv _ r hr i j; rw [Finset.mem_singleton] at hv; subst hv
    simpa [fa, fb] using hyR 0 (by simp) r hr i j
  all_goals intro v hv; rw [Finset.mem_singleton] at hv; subst hv; simp

/-- Pair gadget at a nonzero seeded or half input: two children get `y, q - y`. -/
theorem Inv.pair (h : Inv E s par A ty f p) (hpA : p ∈ A)
    (hty : ty p = .ord ∨ ty p = .half) {u₁ u₂ : ℕ} (h12 : u₁ ≠ u₂)
    (hu1 : 1 ≤ u₁ ∧ u₁ < s) (hu2 : 1 ≤ u₂ ∧ u₂ < s) (hp1 : par u₁ = p) (hp2 : par u₂ = p)
    (hA1 : u₁ ∉ A) (hA2 : u₂ ∉ A) : ∃ ty' f', Inv E s par (A ∪ {u₁, u₂}) ty' f' p := by
  set q := f p with hq
  have hq0 : q ≠ 0 := h.ne p hpA
  obtain ⟨y, hyC, hy0, hy1, hy2, hyR⟩ := good_seed' h.hΛ (E.y₀ q) h.lt E.Res f q {0, 1} (Or.inl hq0)
  have e0 : fa 0 * y + fb 0 * q = y := by simp [fa, fb]
  have e1 : fa 1 * y + fb 1 * q = q - y := by simp [fa, fb]; ring
  obtain ⟨hyL, hyb⟩ := cand_spec h.hΛ hyC
  obtain ⟨hy4, hyC1, hyC2, hyC3⟩ := h.hy₀ q y (h.cls p hpA) hyL
  obtain ⟨hb1, hb2, -⟩ := abs_out (h.bd p hpA) hyb
  let t : Ty := if ty p = .ord then .ord else .leafy
  have ht : Seed t := by by_cases e : ty p = .ord <;> simp [t, e, Seed]
  let ty' := Function.update (Function.update ty u₁ t) u₂ t
  let f' := Function.update (Function.update f u₁ y) u₂ (q - y)
  have f'1 : f' u₁ = y := by simp [f', Function.update_apply, h12]
  have f'2 : f' u₂ = q - y := by simp [f', Function.update_apply]
  have f'p : f' p = q := by
    have : p ≠ u₁ := fun e => hA1 (e ▸ hpA)
    have : p ≠ u₂ := fun e => hA2 (e ▸ hpA)
    simp [f', Function.update_apply, *]
  have ty'1 : ty' u₁ = t := by simp [ty', Function.update_apply, h12]
  have ty'2 : ty' u₂ = t := by simp [ty', Function.update_apply]
  have hN : ∀ v ∈ ({u₁, u₂} : Finset ℕ), v = u₁ ∨ v = u₂ := fun v hv => by simpa using hv
  have hoff : ∀ v ∉ ({u₁, u₂} : Finset ℕ), v ≠ u₁ ∧ v ≠ u₂ := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; exact hv
  have hleafy : ty p = .half → ∀ v, v = u₁ ∨ v = u₂ → ∀ w, 1 ≤ w → w < s → par w ≠ v := by
    intro hh v hv w hw1 hw2 hpw
    rcases hv with rfl | rfl
    · exact h.hleaf p hpA hh v hu1.1 hu1.2 hp1 w hw1 hw2 hpw
    · exact h.hleaf p hpA hh v hu2.1 hu2.2 hp2 w hw1 hw2 hpw
  refine ⟨ty', f', h.extend {u₁, u₂} ty' f' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]; exact ⟨hA1, hA2⟩
  · intro v hv; obtain ⟨a, b⟩ := hoff v hv; simp [ty', Function.update_apply, a, b]
  · intro v hv; obtain ⟨a, b⟩ := hoff v hv; simp [f', Function.update_apply, a, b]
  · intro v hv; rcases hN v hv with rfl | rfl; exacts [hu1, hu2]
  · intro v hv; rcases hN v hv with rfl | rfl
    · rw [hp1]; exact Or.inl hpA
    · rw [hp2]; exact Or.inl hpA
  · rw [Finset.insert_val_of_not_mem (by simpa using h12), Finset.singleton_val,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.map_singleton,
      hp1, hp2, f'1, f'2, f'p, show y - q = -(q - y) by ring, Int.natAbs_neg,
      show q - y - q = -y by ring, Int.natAbs_neg]
    exact Multiset.pair_comm _ _
  · intro v hv; rcases hN v hv with rfl | rfl
    · rw [f'1]; intro e; exact hy0 0 (by simp) (by rw [e0]; exact e)
    · rw [f'2]; intro e; exact hy0 1 (by simp) (by rw [e1]; exact e)
  · intro v hv; rcases hN v hv with rfl | rfl
    · rw [f'1]; exact hb1
    · rw [f'2]; exact hb2
  · intro v hv hto; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hto
      have : ty p = .ord := by by_contra e; simp [t, e] at hto
      rw [f'1]; exact hy4
    · rw [ty'2] at hto
      have : ty p = .ord := by by_contra e; simp [t, e] at hto
      rw [f'2]; exact dvd_sub (hq ▸ h.ord4 p hpA (h.nD hu1 hp1) this) hy4
  · intro v hv; rcases hN v hv with rfl | rfl
    · rw [f'1]; exact hyC1
    · rw [f'2]; exact hyC2
  · intro v hv w hw _ _ hvw i j
    rcases Finset.mem_union.1 hw with hwA | hwN
    · have hw1 : w ≠ u₁ := fun e => hA1 (e ▸ hwA)
      have hw2 : w ≠ u₂ := fun e => hA2 (e ▸ hwA)
      have f'w : f' w = f w := by simp [f', Function.update_apply, hw1, hw2]
      rw [f'w]
      rcases hN v hv with rfl | rfl
      · rw [f'1, ← e0]; exact hy1 0 (by simp) w hwA i j
      · rw [f'2, ← e1]; exact hy1 1 (by simp) w hwA i j
    · rcases hN v hv with rfl | rfl <;> rcases hN w hwN with rfl | rfl
      · exact absurd rfl hvw
      · rw [f'1, f'2]; have := hy2 0 (by simp) 1 (by simp) (by decide) i j; rwa [e0, e1] at this
      · rw [f'1, f'2]; have := hy2 1 (by simp) 0 (by simp) (by decide) i j; rwa [e0, e1] at this
      · exact absurd rfl hvw
  · intro v hv hh; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
    · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
  · intro v hv hh; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
    · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
  · intro v hv hh; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
    · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
  · intro v hv w hw hh; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
    · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
  · intro v hv hh w hw1 hw2
    have hhalf : ty p = .half := by
      rcases hN v hv with rfl | rfl
      · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
        rcases hty with e' | e'; exact absurd e' e; exact e'
      · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
        rcases hty with e' | e'; exact absurd e' e; exact e'
    exact hleafy hhalf v (hN v hv) w hw1 hw2
  · intro v hv hh; rcases hN v hv with rfl | rfl
    · rw [ty'1] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
    · rw [ty'2] at hh; by_cases e : ty p = .ord <;> simp [t, e] at hh
  · intro v hv _ r hr i j; rcases hN v hv with rfl | rfl
    · rw [f'1, ← e0]; exact hyR 0 (by simp) r hr i j
    · rw [f'2, ← e1]; exact hyR 1 (by simp) r hr i j

/-- Triple gadget at a seeded input: the path `u, b, c` gets `y, q - y, q - 2y`. -/
theorem Inv.triple (h : Inv E s par A ty f p) (hpA : p ∈ A) (hty : ty p = .ord) {u b c : ℕ}
    (hu : 1 ≤ u ∧ u < s) (hb : 1 ≤ b ∧ b < s) (hc : 1 ≤ c ∧ c < s) (hub : u < b) (hbc : b < c)
    (hpu : par u = p) (hpb : par b = u) (hpc : par c = b) (huA : u ∉ A) :
    ∃ ty' f', Inv E s par (A ∪ {u, b, c}) ty' f' p := by
  have hbA : b ∉ A := fun hbA => by
    rcases h.cl b hbA with h1 | h1
    · rw [hpb] at h1; exact huA h1
    · rw [hpb] at h1; omega
  have hcA : c ∉ A := fun hcA => by
    rcases h.cl c hcA with h1 | h1
    · rw [hpc] at h1; exact hbA h1
    · rw [hpc] at h1; omega
  set q := f p with hq
  have hq0 : q ≠ 0 := h.ne p hpA
  obtain ⟨y, hyC, hy0, hy1, hy2, hyR⟩ := good_seed' h.hΛ (E.y₀ q) h.lt E.Res f q univ (Or.inl hq0)
  have e0 : fa 0 * y + fb 0 * q = y := by simp [fa, fb]
  have e1 : fa 1 * y + fb 1 * q = q - y := by simp [fa, fb]; ring
  have e2 : fa 2 * y + fb 2 * q = q - 2 * y := by simp [fa, fb]; ring
  obtain ⟨hyL, hyb⟩ := cand_spec h.hΛ hyC
  obtain ⟨hy4, hyC1, hyC2, hyC3⟩ := h.hy₀ q y (h.cls p hpA) hyL
  obtain ⟨hb1, hb2, hb3⟩ := abs_out (h.bd p hpA) hyb
  have hq4 : 4 ∣ q := hq ▸ h.ord4 p hpA (h.nD hu hpu) hty
  have hne1 : u ≠ b := by omega
  have hne2 : u ≠ c := by omega
  have hne3 : b ≠ c := by omega
  let ty' := Function.update (Function.update (Function.update ty u Ty.ord) b Ty.ord) c Ty.ord
  let f' := Function.update (Function.update (Function.update f u y) b (q - y)) c (q - 2 * y)
  have fu : f' u = y := by simp [f', Function.update_apply, hne1, hne2]
  have fb' : f' b = q - y := by simp [f', Function.update_apply, hne3]
  have fc : f' c = q - 2 * y := by simp [f', Function.update_apply]
  have fp : f' p = q := by
    have : p ≠ u := fun e => huA (e ▸ hpA)
    have : p ≠ b := fun e => hbA (e ▸ hpA)
    have : p ≠ c := fun e => hcA (e ▸ hpA)
    simp [f', Function.update_apply, *]
  have hN : ∀ v ∈ ({u, b, c} : Finset ℕ), v = u ∨ v = b ∨ v = c := fun v hv => by simpa using hv
  have hoff : ∀ v ∉ ({u, b, c} : Finset ℕ), v ≠ u ∧ v ≠ b ∧ v ≠ c := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; exact hv
  have hty' : ∀ v ∈ ({u, b, c} : Finset ℕ), ty' v = .ord := fun v hv => by
    rcases hN v hv with rfl | rfl | rfl <;> simp [ty', Function.update_apply]
  have hval : ∀ k : Fin 3, ∀ v, (k = 0 ∧ v = u ∨ k = 1 ∧ v = b ∨ k = 2 ∧ v = c) →
      f' v = fa k * y + fb k * q := by
    rintro k v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [fu, e0]
    · rw [fb', e1]
    · rw [fc, e2]
  have hidx : ∀ v ∈ ({u, b, c} : Finset ℕ), ∃ k : Fin 3,
      (k = 0 ∧ v = u ∨ k = 1 ∧ v = b ∨ k = 2 ∧ v = c) := fun v hv => by
    rcases hN v hv with rfl | rfl | rfl
    exacts [⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩]
  refine ⟨ty', f', h.extend {u, b, c} ty' f' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨huA, hbA, hcA⟩
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hoff v hv; simp [ty', Function.update_apply, h1, h2, h3]
  · intro v hv; obtain ⟨h1, h2, h3⟩ := hoff v hv; simp [f', Function.update_apply, h1, h2, h3]
  · intro v hv; rcases hN v hv with rfl | rfl | rfl; exacts [hu, hb, hc]
  · intro v hv; rcases hN v hv with rfl | rfl | rfl
    · rw [hpu]; exact Or.inl hpA
    · rw [hpb]; exact Or.inr (Or.inl (by simp))
    · rw [hpc]; exact Or.inr (Or.inl (by simp))
  · rw [Finset.insert_val_of_not_mem (by simp [hne1, hne2]),
      Finset.insert_val_of_not_mem (by simpa using hne3), Finset.singleton_val]
    simp only [Multiset.map_cons, Multiset.map_singleton]
    rw [hpu, hpb, hpc, fu, fb', fc, fp, show y - q = -(q - y) by ring, Int.natAbs_neg,
      show q - y - y = q - 2 * y by ring, show q - 2 * y - (q - y) = -y by ring, Int.natAbs_neg,
      Multiset.cons_swap]
    congr 1
    exact Multiset.pair_comm _ _
  · intro v hv; obtain ⟨k, hk⟩ := hidx v hv
    rw [hval k v hk]; exact hy0 k (Finset.mem_univ _)
  · intro v hv; rcases hN v hv with rfl | rfl | rfl
    · rw [fu]; exact hb1
    · rw [fb']; exact hb2
    · rw [fc]; exact hb3
  · intro v hv _; rcases hN v hv with rfl | rfl | rfl
    · rw [fu]; exact hy4
    · rw [fb']; exact dvd_sub hq4 hy4
    · rw [fc]; exact dvd_sub hq4 (dvd_mul_of_dvd_right hy4 2)
  · intro v hv; rcases hN v hv with rfl | rfl | rfl
    · rw [fu]; exact hyC1
    · rw [fb']; exact hyC2
    · rw [fc]; exact hyC3
  · intro v hv w hw _ _ hvw i j
    obtain ⟨k, hk⟩ := hidx v hv
    rw [hval k v hk]
    rcases Finset.mem_union.1 hw with hwA | hwN
    · obtain ⟨h1, h2, h3⟩ := hoff w (fun hwN => by
        rcases hN w hwN with rfl | rfl | rfl
        exacts [huA hwA, hbA hwA, hcA hwA])
      have f'w : f' w = f w := by simp [f', Function.update_apply, h1, h2, h3]
      rw [f'w]
      exact hy1 k (Finset.mem_univ _) w hwA i j
    · obtain ⟨k', hk'⟩ := hidx w hwN
      rw [hval k' w hk']
      have hkk : k ≠ k' := by
        rintro rfl
        rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          rcases hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      exact hy2 k (Finset.mem_univ _) k' (Finset.mem_univ _) hkk i j
  · intro v hv hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv w _ hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv hh; rw [hty' v hv] at hh; simp at hh
  · intro v hv _ r hr i j; obtain ⟨k, hk⟩ := hidx v hv
    rw [hval k v hk]; exact hyR k (Finset.mem_univ _) r hr i j

/-- Half or quarter gadget: the last child `u` of a seeded or half input gets `q / 2`. -/
theorem Inv.halve (h : Inv E s par A ty f p) (hpA : p ∈ A) (hty : ty p = .ord ∨ ty p = .half)
    {u : ℕ} (hu : 1 ≤ u ∧ u < s) (hpu : par u = p) (huA : u ∉ A)
    (honly : ∀ w, 1 ≤ w → w < s → par w = p → w ∈ A ∨ w = u)
    (hng : ty p = .ord → ∀ w, 1 ≤ w → w < s → par w = u → ∀ x, 1 ≤ x → x < s → par x ≠ w) :
    ∃ ty' f', Inv E s par (A ∪ {u}) ty' f' p := by
  set q := f p with hq
  have hq0 : q ≠ 0 := h.ne p hpA
  have hq2 : 2 ∣ q := by
    rcases hty with e | e
    · exact (dvd_trans (by norm_num) (h.ord4 p hpA (h.nD hu hpu) e))
    · obtain ⟨h1, h2, h3⟩ := h.half p hpA e
      have := h.ord4 _ h1 (h.nD (h.mem p hpA) rfl) h2
      rw [← h3] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
  obtain ⟨x, hx⟩ := hq2
  let t : Ty := if ty p = .ord then .half else .quarter
  let ty' := Function.update ty u t
  let f' := Function.update f u x
  have hpu' : p ≠ u := fun e => huA (e ▸ hpA)
  have fu : f' u = x := by simp [f']
  have fp : f' p = q := by simp [f', Function.update_apply, hpu', hq]
  have tyu : ty' u = t := by simp [ty']
  have typ : ty' p = ty p := by simp [ty', Function.update_apply, hpu']
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact hq0 hx
  have hG : |x| ≤ 2 * Gc E.Λ (s + E.Res.card) := by
    have hb : |q| ≤ 2 * Gc E.Λ (s + E.Res.card) := h.bd p hpA
    have h2 : |q| = 2 * |x| := by rw [hx, abs_mul, abs_two]
    have hG0 : 0 ≤ Gc E.Λ (s + E.Res.card) := by unfold Gc; positivity
    linarith [abs_nonneg x]
  have hsib : ∀ w, 1 ≤ w → w < s → par w = par u → w ∈ A ∪ {u} := by
    intro w h1 h2 h3
    rw [hpu] at h3
    rcases honly w h1 h2 h3 with h4 | h4
    · exact Finset.mem_union_left _ h4
    · exact Finset.mem_union_right _ (by simp [h4])
  have hnot : ¬ (Seed t) := by rcases hty with e | e <;> simp [t, e, Seed]
  refine ⟨ty', f', h.extend {u} ty' f' (Finset.disjoint_singleton_right.2 huA) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro v hv; rw [Finset.mem_singleton] at hv; simp [ty', Function.update_apply, hv]
  · intro v hv; rw [Finset.mem_singleton] at hv; simp [f', Function.update_apply, hv]
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact hu
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; rw [hpu]; exact Or.inl hpA
  · rw [Finset.singleton_val, Multiset.map_singleton, Multiset.map_singleton, hpu, fu, fp, hx,
      show x - 2 * x = -x by ring, Int.natAbs_neg]
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; rw [fu]; exact hx0
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; rw [fu]; exact hG
  · intro v hv hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    rcases hty with e | e <;> simp [t, e] at hh
  · intro v hv; rw [Finset.mem_singleton] at hv; subst hv; rw [fu]
    exact h.hC2 x (hx ▸ h.cls p hpA)
  · intro v hv w _ hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    exact absurd hh hnot
  · intro v hv hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    have e : ty p = .ord := by rcases hty with e | e; exact e; simp [t, e] at hh
    rw [hpu, typ, fu, fp, hx]
    exact ⟨Finset.mem_union_left _ hpA, e, rfl⟩
  · intro v hv hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    have e : ty p = .half := by rcases hty with e | e; simp [t, e] at hh; exact e
    rw [hpu, typ, fu, fp, hx]
    exact ⟨Finset.mem_union_left _ hpA, e, rfl⟩
  · intro v hv _; rw [Finset.mem_singleton] at hv; subst hv; exact hsib
  · intro v hv w hw _ hw' hpw
    rw [Finset.mem_singleton] at hv; subst hv
    rcases Finset.mem_union.1 hw with hwA | hwN
    · exfalso
      have hwu : w ≠ v := fun e => huA (e ▸ hwA)
      have : ty' w = ty w := by simp [ty', Function.update_apply, hwu]
      rw [this] at hw'
      have hmem := Finset.mem_Ico.1 (Finset.mem_Ico.2 hu)
      exact huA (h.hsib w hwA hw' v hu.1 hu.2 hpw)
    · exact (Finset.mem_singleton.1 hwN).symm
  · intro v hv hh w h1 h2; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    have e : ty p = .half := by rcases hty with e | e; simp [t, e] at hh; exact e
    exact h.hleaf p hpA e v hu.1 hu.2 hpu w h1 h2
  · intro v hv hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh
    have e : ty p = .ord := by rcases hty with e | e; exact e; simp [t, e] at hh
    exact hng e
  · intro v hv hh; rw [Finset.mem_singleton] at hv; subst hv; rw [tyu] at hh; exact absurd hh hnot

end Gadgets

/-- One step: add a gadget at the current input, or move to the next input. -/
theorem Inv.step (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (h : Inv E s par A ty f p) (hp : p < s) :
    ∃ A' ty' f' p', Inv E s par A' ty' f' p' ∧ A.card + p < A'.card + p' := by
  classical
  set U := (Finset.Ico 1 s).filter (fun v => par v = p ∧ v ∉ A) with hU
  have hmemU : ∀ v, v ∈ U ↔ (1 ≤ v ∧ v < s) ∧ par v = p ∧ v ∉ A := fun v => by
    simp [hU, Finset.mem_Ico]
  have hgrow : ∀ N : Finset ℕ, Disjoint A N → N.Nonempty → A.card + p < (A ∪ N).card + p :=
    fun N hd hn => by
      rw [Finset.card_union_of_disjoint hd]
      have := hn.card_pos
      omega
  by_cases hUe : U = ∅
  · refine ⟨A, ty, f, p + 1, { h with pos := ?_, ps := by omega }, by omega⟩
    intro v hv1 hvs hvp
    by_cases hlt : par v < p
    · exact h.pos v hv1 hvs hlt
    · by_contra hvA
      have : v ∈ U := (hmemU v).2 ⟨⟨hv1, hvs⟩, by omega, hvA⟩
      rw [hUe] at this
      simp at this
  · obtain ⟨u, huU⟩ := Finset.nonempty_iff_ne_empty.2 hUe
    obtain ⟨hu, hpu, huA⟩ := (hmemU u).1 huU
    by_cases hp0 : p = 0
    · subst hp0
      obtain ⟨ty', f', h'⟩ := h.root hu.1 hu.2 hpu huA
      exact ⟨_, ty', f', 0, h',
        hgrow _ (Finset.disjoint_singleton_right.2 huA) (Finset.singleton_nonempty _)⟩
    · have hpA : p ∈ A := h.pos p (by omega) hp (hpar p (by omega) hp)
      have hsingle : U.card ≤ 1 → ∀ w, 1 ≤ w → w < s → par w = p → w ∈ A ∨ w = u := by
        intro h1 w hw1 hws hpw
        by_cases hwA : w ∈ A
        · exact Or.inl hwA
        · exact Or.inr (Finset.card_le_one.1 h1 w ((hmemU w).2 ⟨⟨hw1, hws⟩, hpw, hwA⟩) u huU)
      rcases hty : ty p with _ | _ | _ | _
      · -- seeded input
        by_cases h2 : 1 < U.card
        · obtain ⟨u₁, h1, u₂, h2', h12⟩ := Finset.one_lt_card.1 h2
          obtain ⟨hu1, hp1, hA1⟩ := (hmemU u₁).1 h1
          obtain ⟨hu2, hp2, hA2⟩ := (hmemU u₂).1 h2'
          obtain ⟨ty', f', h'⟩ := h.pair hpA (Or.inl hty) h12 hu1 hu2 hp1 hp2 hA1 hA2
          exact ⟨_, ty', f', p, h', hgrow _ (by
            rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]; exact ⟨hA1, hA2⟩)
            (Finset.insert_nonempty _ _)⟩
        · have honly := hsingle (by omega)
          by_cases hgc : ∃ b c, (1 ≤ b ∧ b < s) ∧ (1 ≤ c ∧ c < s) ∧ par b = u ∧ par c = b
          · obtain ⟨b, c, hb, hc, hpb, hpc⟩ := hgc
            have hub : u < b := hpb ▸ hpar b hb.1 hb.2
            have hbc : b < c := hpc ▸ hpar c hc.1 hc.2
            obtain ⟨ty', f', h'⟩ := h.triple hpA hty hu hb hc hub hbc hpu hpb hpc huA
            refine ⟨_, ty', f', p, h', hgrow _ ?_ (Finset.insert_nonempty _ _)⟩
            have hbA : b ∉ A := fun hbA => by
              rcases h.cl b hbA with h1 | h1
              · rw [hpb] at h1; exact huA h1
              · rw [hpb] at h1; omega
            have hcA : c ∉ A := fun hcA => by
              rcases h.cl c hcA with h1 | h1
              · rw [hpc] at h1; exact hbA h1
              · rw [hpc] at h1; omega
            rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right,
              Finset.disjoint_singleton_right]
            exact ⟨huA, hbA, hcA⟩
          · push_neg at hgc
            obtain ⟨ty', f', h'⟩ := h.halve hpA (Or.inl hty) hu hpu huA honly
              (fun _ w hw1 hws hpw x hx1 hxs hpx => hgc w x ⟨hw1, hws⟩ ⟨hx1, hxs⟩ hpw hpx)
            exact ⟨_, ty', f', p, h',
              hgrow _ (Finset.disjoint_singleton_right.2 huA) (Finset.singleton_nonempty _)⟩
      · -- half input
        by_cases h2 : 1 < U.card
        · obtain ⟨u₁, h1, u₂, h2', h12⟩ := Finset.one_lt_card.1 h2
          obtain ⟨hu1, hp1, hA1⟩ := (hmemU u₁).1 h1
          obtain ⟨hu2, hp2, hA2⟩ := (hmemU u₂).1 h2'
          obtain ⟨ty', f', h'⟩ := h.pair hpA (Or.inr hty) h12 hu1 hu2 hp1 hp2 hA1 hA2
          exact ⟨_, ty', f', p, h', hgrow _ (by
            rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]; exact ⟨hA1, hA2⟩)
            (Finset.insert_nonempty _ _)⟩
        · obtain ⟨ty', f', h'⟩ := h.halve hpA (Or.inr hty) hu hpu huA (hsingle (by omega))
            (fun e => by rw [hty] at e; cases e)
          exact ⟨_, ty', f', p, h',
            hgrow _ (Finset.disjoint_singleton_right.2 huA) (Finset.singleton_nonempty _)⟩
      · exact absurd hpu (h.leaf p hpA (Or.inr hty) u hu.1 hu.2)
      · exact absurd hpu (h.leaf p hpA (Or.inl hty) u hu.1 hu.2)

theorem Inv.run (hpar : ∀ v, 1 ≤ v → v < s → par v < v) :
    ∀ k : ℕ, ∀ (A : Finset ℕ) (ty : ℕ → Ty) (f : ℕ → ℤ) (p : ℕ), Inv E s par A ty f p →
      2 * s ≤ A.card + p + k → ∃ A ty f, Inv E s par A ty f s := by
  intro k
  induction k with
  | zero =>
    intro A ty f p h hk
    have := h.card_le
    have := h.ps
    have hps : p = s := by omega
    exact ⟨A, ty, f, hps ▸ h⟩
  | succ k ih =>
    intro A ty f p h hk
    by_cases hps : p = s
    · exact ⟨A, ty, f, hps ▸ h⟩
    · obtain ⟨A', ty', f', p', h', hlt⟩ := h.step hpar (by have := h.ps; omega)
      exact ih A' ty' f' p' h' (by omega)

theorem Inv.base (h : Inv E s par A ty f p) {v : ℕ} (hv : v ∈ A) :
    ∃ b ∈ A, Seed (ty b) ∧ ∃ i : ℕ, 4 * |f v| = 2 ^ i * |f b| ∧
      ((i = 2 ∧ b = v) ∨ (i = 1 ∧ ty v = .half ∧ b = par v) ∨
        (i = 0 ∧ ty v = .quarter ∧ ty (par v) = .half ∧ b = par (par v))) := by
  rcases hty : ty v with _ | _ | _ | _
  · exact ⟨v, hv, Or.inl hty, 2, by ring, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.half v hv hty
    refine ⟨par v, h1, Or.inl h2, 1, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    rw [← h3, abs_mul]; norm_num; ring
  · obtain ⟨h1, h2, h3⟩ := h.quar v hv hty
    obtain ⟨h4, h5, h6⟩ := h.half (par v) h1 h2
    refine ⟨par (par v), h4, Or.inl h5, 0, ?_, Or.inr (Or.inr ⟨rfl, rfl, h2, rfl⟩)⟩
    rw [← h6, ← h3, abs_mul, abs_mul]; norm_num; ring
  · exact ⟨v, hv, Or.inr hty, 2, by ring, Or.inl ⟨rfl, rfl⟩⟩

theorem Inv.inj (h : Inv E s par A ty f p) {v w : ℕ} (hv : v ∈ A) (hw : w ∈ A)
    (he : |f v| = |f w|) : v = w := by
  obtain ⟨b, hb, hbs, i, hi, hci⟩ := h.base hv
  obtain ⟨b', hb', hbs', i', hi', hci'⟩ := h.base hw
  have hDb : b ∈ E.D → b = v := fun hb0 => by
    rcases hci with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, hq, -, e⟩
    · exact e
    · exact absurd e.symm ((h.hD b hb0).2 v (h.mem v hv).1 (h.mem v hv).2)
    · have h1 := (h.quar v hv hq).1
      exact absurd e.symm ((h.hD b hb0).2 _ (h.mem _ h1).1 (h.mem _ h1).2)
  have hDb' : b' ∈ E.D → b' = w := fun hb0 => by
    rcases hci' with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, hq, -, e⟩
    · exact e
    · exact absurd e.symm ((h.hD b' hb0).2 w (h.mem w hw).1 (h.mem w hw).2)
    · have h1 := (h.quar w hw hq).1
      exact absurd e.symm ((h.hD b' hb0).2 _ (h.mem _ h1).1 (h.mem _ h1).2)
  by_cases hDD : b ∈ E.D ∧ b' ∈ E.D
  · have e1 := hDb hDD.1
    have e2 := hDb' hDD.2
    rw [← e1, ← e2]
    refine h.hDi b hDD.1 b' hDD.2 ?_
    rw [← (h.keep b (h.hD b hDD.1).1).2, ← (h.keep b' (h.hD b' hDD.2).1).2, e1, e2, he]
  have hbb : b = b' := by
    by_contra hne
    have sep' : ∀ i j : ℕ, (2 : ℤ) ^ i * |f b| = 2 ^ j * |f b'| → i < 3 → j < 3 → False :=
      fun i j he hi hj => h.sep b hb b' hb' hbs hbs' hne hDD ⟨i, hi⟩ ⟨j, hj⟩ he
    rcases hci with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases hci' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      exact sep' _ _ (by rw [← hi, ← hi', he]) (by norm_num) (by norm_num)
  subst hbb
  have hpos : 0 < |f b| := abs_pos.2 (h.ne b hb)
  have hii : 2 ^ i * |f b| = 2 ^ i' * |f b| := by rw [← hi, ← hi', he]
  have hi_eq : i = i' := by
    rcases hci with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases hci' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first | rfl | (exfalso; linarith)
  subst hi_eq
  rcases hci with ⟨hi2, hbv⟩ | ⟨hi1, h1, hbv⟩ | ⟨hi0, h1, h2, hbv⟩
  · rcases hci' with ⟨_, hbw⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact hbv.symm.trans hbw
    · omega
    · omega
  · rcases hci' with ⟨h', _⟩ | ⟨_, h1', hbw⟩ | ⟨h', _⟩
    · omega
    · exact h.huniq v hv w hw (Or.inl h1) (Or.inl h1') (hbv.symm.trans hbw)
    · omega
  · rcases hci' with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h1', h2', hbw⟩
    · omega
    · omega
    · have hpv := (h.quar v hv h1).1
      have hpw := (h.quar w hw h1').1
      have e1 : par v = par w :=
        h.huniq _ hpv _ hpw (Or.inl h2) (Or.inl h2') (hbv.symm.trans hbw)
      exact h.huniq v hv w hw (Or.inr h1) (Or.inr h1') e1

/-- **Labelling with a prescribed start.** The vertices of `E.A₀` hang from the root in `par` and keep their labels.
Off `E.A₀` labels and edge lengths agree. -/
theorem signed_from (E : Start) (s : ℕ) (par : ℕ → ℕ) (hpar : ∀ v, 1 ≤ v → v < s → par v < v) (hΛ : 0 < E.Λ)
    (hC0 : E.C 0)
    (hy₀ : ∀ q y, E.C q → (4 * E.Λ : ℤ) ∣ y - E.y₀ q → 4 ∣ y ∧ E.C y ∧ E.C (q - y) ∧ E.C (q - 2 * y))
    (hC2 : ∀ x, E.C (2 * x) → E.C x) (hA : ∀ v ∈ E.A₀, (1 ≤ v ∧ v < s) ∧ par v = 0)
    (hD : ∀ v ∈ E.D, v ∈ E.A₀ ∧ ∀ w, 1 ≤ w → w < s → par w ≠ v)
    (hDi : ∀ v ∈ E.D, ∀ w ∈ E.D, |E.f₀ v| = |E.f₀ w| → v = w)
    (h0 : ∀ v ∈ E.A₀, E.f₀ v ≠ 0 ∧ (v ∉ E.D → 4 ∣ E.f₀ v) ∧ |E.f₀ v| ≤ E.Λ * (256 * (s + E.Res.card) + 1032) ∧ E.C (E.f₀ v))
    (hres : ∀ v ∈ E.A₀, v ∉ E.D → ∀ r ∈ E.Res, |E.f₀ v| ≠ 2 * |r| ∧ |E.f₀ v| ≠ 4 * |r|)
    (hsep : ∀ v ∈ E.A₀, ∀ w ∈ E.A₀, v ≠ w → ¬(v ∈ E.D ∧ w ∈ E.D) → ∀ i j : Fin 3,
      (2 : ℤ) ^ (i : ℕ) * |E.f₀ v| ≠ 2 ^ (j : ℕ) * |E.f₀ w|) :
    ∃ f : ℕ → ℤ, f 0 = 0 ∧ (∀ v ∈ E.A₀, f v = E.f₀ v) ∧
      (∀ v ∈ Finset.Ico 1 s, f v ≠ 0 ∧ |f v| ≤ E.Λ * (256 * (s + E.Res.card) + 1032) ∧ E.C (f v)) ∧
      (∀ v ∈ Finset.Ico 1 s, ∀ w ∈ Finset.Ico 1 s, |f v| = |f w| → v = w) ∧
      (Finset.Ico 1 s \ E.A₀).val.map (fun v => (f v).natAbs) =
        (Finset.Ico 1 s \ E.A₀).val.map (fun v => (f v - f (par v)).natAbs) ∧
      ∀ v ∈ Finset.Ico 1 s, v ∉ E.A₀ → ∀ r ∈ E.Res, |f v| ≠ |r| := by
  have hG : 2 * Gc E.Λ (s + E.Res.card) = E.Λ * (256 * (s + E.Res.card) + 1032) := by unfold Gc Kc; push_cast; ring
  have n0 : (0 : ℕ) ∉ E.A₀ := fun h => by have := (hA 0 h).1.1; omega
  have h0 : Inv E s par E.A₀ (fun _ => Ty.ord) (fun v => if v ∈ E.A₀ then E.f₀ v else 0) 0 := by
    refine ⟨fun v hv => (hA v hv).1, fun v hv => Or.inr (hA v hv).2, fun v _ _ h => absurd h (Nat.not_lt_zero _),
      Nat.zero_le _, ?_, if_neg n0, fun v hv => ?_, fun v hv => ?_, fun v hv hvD _ => ?_, hΛ, hC0, hy₀, hC2,
      fun v hv => ⟨hv, if_pos hv⟩, hD, hDi, fun v hv => ?_, fun v hv w hw _ _ hvw hvD i j => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun v hv hv' => absurd hv hv'⟩
    · refine Multiset.map_congr rfl fun v hv => ?_
      rw [(hA v hv).2, if_neg n0, sub_zero]
    · rw [if_pos hv]; exact (h0 v hv).1
    · rw [if_pos hv, hG]; exact (h0 v hv).2.2.1
    · rw [if_pos hv]; exact (h0 v hv).2.1 hvD
    · rw [if_pos hv]; exact (h0 v hv).2.2.2
    · rw [if_pos hv, if_pos hw]; exact hsep v hv w hw hvw hvD i j
    all_goals simp
  obtain ⟨A, ty, f, h⟩ := Inv.run hpar (2 * s) _ _ _ 0 h0 (by omega)
  have hAs : A = Finset.Ico 1 s := by
    ext v
    rw [Finset.mem_Ico]
    exact ⟨fun hv => h.mem v hv, fun hv => h.pos v hv.1 hv.2 (lt_trans (hpar v hv.1 hv.2) hv.2)⟩
  subst hAs
  refine ⟨f, h.f0, fun v hv => (h.keep v hv).2, fun v hv => ⟨h.ne v hv, hG ▸ h.bd v hv, h.cls v hv⟩,
    fun v hv w hw he => h.inj hv hw he, ?_, fun v hv hvA r hr e => ?_⟩
  rotate_left
  · obtain ⟨b, hb, hbs, i, hi, hci⟩ := h.base hv
    rw [e] at hi
    by_cases hbA : b ∈ E.A₀
    · have hbv : ∀ w ∈ Finset.Ico 1 s, par w = b → b ∉ E.D := fun w hw e => h.nD (Finset.mem_Ico.1 hw) e
      rcases hci with ⟨-, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, hq, -, e⟩
      · exact hvA (e ▸ hbA)
      · have h1 := (hres b hbA (hbv v hv e.symm) r hr).1
        rw [← (h.keep b hbA).2] at h1; exact h1 (by linarith)
      · have h1 := (hres b hbA (hbv _ (h.quar v hv hq).1 e.symm) r hr).2
        rw [← (h.keep b hbA).2] at h1; exact h1 (by linarith)
    · rcases hci with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h.res b hb hbA hbs r hr 2 2 (by simpa using hi.symm)
      · exact h.res b hb hbA hbs r hr 1 2 (by norm_num; linarith)
      · exact h.res b hb hbA hbs r hr 0 2 (by norm_num; linarith)
  have hsub : E.A₀ ⊆ Finset.Ico 1 s := fun v hv => (h.keep v hv).1
  have e1 : ∀ φ : ℕ → ℕ, (Finset.Ico 1 s).val.map φ = (Finset.Ico 1 s \ E.A₀).val.map φ + E.A₀.val.map φ :=
    fun φ => by
      have hd : Disjoint (Finset.Ico 1 s \ E.A₀) E.A₀ := Finset.sdiff_disjoint
      rw [← Multiset.map_add]
      congr 1
      have : ((Finset.Ico 1 s \ E.A₀).disjUnion E.A₀ hd).val = (Finset.Ico 1 s \ E.A₀).val + E.A₀.val := rfl
      rw [← this, Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hsub]
  have e2 : E.A₀.val.map (fun v => (f v - f (par v)).natAbs) = E.A₀.val.map fun v => (f v).natAbs :=
    Multiset.map_congr rfl fun v hv => by rw [(hA v hv).2, h.f0, sub_zero]
  have h3 := h.bal
  rw [e1, e1, e2] at h3
  exact add_right_cancel h3

/-- **Lemma `signed`** (`ports.tex`). -/
theorem signed (s : ℕ) (par : ℕ → ℕ) (hpar : ∀ v, 1 ≤ v → v < s → par v < v) :
    ∃ f : ℕ → ℤ, f 0 = 0 ∧ (∀ v ∈ Finset.Ico 1 s, f v ≠ 0 ∧ |f v| ≤ 256 * s + 1032) ∧
      (∀ v ∈ Finset.Ico 1 s, ∀ w ∈ Finset.Ico 1 s, |f v| = |f w| → v = w) ∧
      (Finset.Ico 1 s).val.map (fun v => (f v).natAbs) =
        (Finset.Ico 1 s).val.map (fun v => (f v - f (par v)).natAbs) := by
  obtain ⟨f, h1, -, h2, h3, h4, -⟩ := signed_from ⟨∅, ∅, fun _ => 0, 1, fun _ => 0, fun _ => True, ∅⟩ s par hpar one_pos trivial
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨f, h1, fun v hv => ⟨(h2 v hv).1, by simpa using (h2 v hv).2.1⟩, h3, by simpa using h4⟩

end LargeTrees.ManyLeaves

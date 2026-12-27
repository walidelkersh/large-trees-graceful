import LargeTrees.Rows.Solid
import LargeTrees.Rows.Supply

/-!
# Rows on numbers: families of completions and the stock of the reserve
-/

noncomputable section

namespace LargeTrees.Rows
open Finset
open scoped Classical

variable {S : Type} [DecidableEq S] {U W : Finset S} {𝓐 : Finset (Finset S)} {D k : ℕ} {Φ : Finset S → Prop}

/-- A family of small good sets with bounded degrees. -/
structure Fam (U : Finset S) (𝓐 : Finset (Finset S)) (D : ℕ) (Φ : Finset S → Prop) : Prop where
  sub : ∀ X ∈ 𝓐, X ⊆ U
  good : ∀ X ∈ 𝓐, Φ X
  small : ∀ X ∈ 𝓐, X.card ≤ 3
  deg : ∀ s, ∀ 𝓑 ⊆ 𝓐, (∀ X ∈ 𝓑, s ∈ X) → 𝓑.card ≤ D

theorem Fam.image {K : Type} {A : Finset K} {f : K → Finset S} (h1 : ∀ k ∈ A, f k ⊆ U)
    (h2 : ∀ k ∈ A, Φ (f k)) (h3 : ∀ k ∈ A, (f k).card ≤ 3)
    (h4 : ∀ s, ∀ A' ⊆ A, (∀ k ∈ A', s ∈ f k) → A'.card ≤ D) : Fam U (A.image f) D Φ where
  sub X hX := by obtain ⟨k, hk, rfl⟩ := mem_image.1 hX; exact h1 k hk
  good X hX := by obtain ⟨k, hk, rfl⟩ := mem_image.1 hX; exact h2 k hk
  small X hX := by obtain ⟨k, hk, rfl⟩ := mem_image.1 hX; exact h3 k hk
  deg s 𝓑 hB hs := by
    refine (card_le_card (t:=(A.filter fun k => s ∈ f k).image f) fun X hX => ?_).trans
      (card_image_le.trans (h4 s _ (filter_subset _ _) fun k hk => (mem_filter.1 hk).2))
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (hB hX)
    exact mem_image_of_mem _ (mem_filter.2 ⟨hk, hs _ hX⟩)

theorem Fam.supply (h : Fam U 𝓐 D Φ) (hk : (k + W.card) * D < 𝓐.card) :
    Supply (U \ W) k Φ := fun B hB => by
  obtain ⟨X, hX, hd⟩ := avoid (f:=id) h.deg (B ∪ W)
    ((Nat.mul_le_mul_right D ((card_union_le _ _).trans (Nat.add_le_add_right hB _))).trans_lt hk)
  obtain ⟨h1, h2⟩ := disjoint_union_left.1 hd
  exact ⟨X, subset_sdiff.2 ⟨h.sub X hX, h2.symm⟩, h1, h.good X hX⟩

theorem Fam.restrict (h : Fam U 𝓐 D Φ) {𝓑 : Finset (Finset S)} (hB : 𝓑 ⊆ 𝓐) {Q : Finset S}
    (hQ : ∀ X ∈ 𝓑, X ⊆ Q) : Fam (Q ∩ U) 𝓑 D Φ where
  sub X hX := subset_inter (hQ X hX) (h.sub X (hB hX))
  good X hX := h.good X (hB hX)
  small X hX := h.small X (hB hX)
  deg s 𝓒 hC := h.deg s 𝓒 (hC.trans hB)

variable {m : ℕ} {Y : Fin 3 → Finset ℕ} {c : ℝ}

theorem card_le_of_inj {K : Type} {A : Finset K} {f : K → ℕ} {M : ℕ} (hf : ∀ k ∈ A, f k ≤ M)
    (hi : Set.InjOn f A) : A.card ≤ M + 1 := by
  exact_mod_cast card_le_range hf hi

/-- The row of two labels. -/
def rw2 (m : ℕ) (z : ℕ × ℕ) : Finset (Nm m) := tri (ob 0 z.1, ob 1 z.2, ob 2 (gap z.1 z.2))

theorem rw2_part {z : ℕ × ℕ} (h1 : z.1 ≤ m) (h2 : z.2 ≤ m) {s : Nm m} (hs : s ∈ rw2 m z) :
    (s.1 = 0 ∧ s.2.val = z.1) ∨ (s.1 = 1 ∧ s.2.val = z.2) ∨
      (s.1 = 2 ∧ s.2.val = gap z.1 z.2) := by
  rcases tri_part (e:=(ob 0 z.1, ob 1 z.2, ob 2 (gap z.1 z.2))) (isRow_ob h1 h2 rfl) hs with
    ⟨p, e⟩ | ⟨p, e⟩ | ⟨p, e⟩
  · exact Or.inl (ob_eq h1 e)
  · exact Or.inr (Or.inl (ob_eq h2 e))
  · exact Or.inr (Or.inr (ob_eq (by unfold gap; omega) e))

/-- An object lies in at most `2m+2` rows. -/
theorem row_deg {A' : Finset (ℕ × ℕ)} (hA : ∀ z ∈ A', z.1 ≤ m ∧ z.2 ≤ m) {s : Nm m}
    (hs : ∀ z ∈ A', s ∈ rw2 m z) : A'.card ≤ 2*m+2 := by
  have hpt (z) (hz : z ∈ A') (s) (hs : s ∈ rw2 m z) := rw2_part (hA z hz).1 (hA z hz).2 hs
  have hi {g : ℕ × ℕ → ℕ} {M : ℕ} (hg : ∀ z ∈ A', g z ≤ M) (hM : M ≤ 2*m+1)
      (hi : Set.InjOn g A') : A'.card ≤ 2*m+2 := (card_le_of_inj hg hi).trans (by omega)
  by_cases h0 : s.1 = 0
  · refine hi (g:=Prod.snd) (M:=m) (fun z hz => (hA z hz).2) (by omega)
      fun z hz z' hz' he => ?_
    rcases hpt z hz s (hs z hz) with ⟨_, e⟩ | ⟨p, _⟩ | ⟨p, _⟩
    · rcases hpt z' hz' s (hs z' hz') with ⟨_, e'⟩ | ⟨p, _⟩ | ⟨p, _⟩
      · exact Prod.ext (e.symm.trans e') he
      · rw [h0] at p; exact absurd p (by decide)
      · rw [h0] at p; exact absurd p (by decide)
    · rw [h0] at p; exact absurd p (by decide)
    · rw [h0] at p; exact absurd p (by decide)
  by_cases h1 : s.1 = 1
  · refine hi (g:=Prod.fst) (M:=m) (fun z hz => (hA z hz).1) (by omega)
      fun z hz z' hz' he => ?_
    rcases hpt z hz s (hs z hz) with ⟨p, _⟩ | ⟨_, e⟩ | ⟨p, _⟩
    · exact absurd p h0
    · rcases hpt z' hz' s (hs z' hz') with ⟨p, _⟩ | ⟨_, e'⟩ | ⟨p, _⟩
      · exact absurd p h0
      · exact Prod.ext he (e.symm.trans e')
      · rw [h1] at p; exact absurd p (by decide)
    · rw [h1] at p; exact absurd p (by decide)
  · refine hi (g:=fun z => z.1 + if z.2 < z.1 then m+1 else 0) (M:=2*m+1) (fun z hz => ?_) le_rfl
      fun z hz z' hz' he => ?_
    · have := (hA z hz).1
      dsimp only
      split <;> omega
    · obtain ⟨l1, l2⟩ := hA z hz
      obtain ⟨l3, l4⟩ := hA z' hz'
      rcases hpt z hz s (hs z hz) with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, e⟩
      · exact absurd p h0
      · exact absurd p h1
      rcases hpt z' hz' s (hs z' hz') with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, e'⟩
      · exact absurd p h0
      · exact absurd p h1
      dsimp only at he
      unfold gap at e e'
      exact Prod.ext (by split at he <;> split at he <;> omega)
        (by split at he <;> split at he <;> omega)

theorem Lists.row_fam (h : Lists m Y c) (θ : Bool × Bool) :
    ∃ 𝓐, Fam (objs m Y) 𝓐 (2*m+2) ((num m).Typed θ) ∧ c*(m:ℝ)^2 ≤ 𝓐.card := by
  let A := (Y 0 ×ˢ Y 1).filter fun z =>
    par z.1 = θ.1 ∧ par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2
  let f : ℕ × ℕ → Finset (Nm m) := rw2 m
  have hA (z) (hz : z ∈ A) : z.1 ≤ m ∧ z.2 ≤ m ∧ z.1 ∈ Y 0 ∧ z.2 ∈ Y 1 ∧ par z.1 = θ.1 ∧
      par z.2 = θ.2 ∧ gap z.1 z.2 ∈ Y 2 := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hz
    obtain ⟨h5, h6⟩ := mem_product.1 h1
    exact ⟨h.le _ _ h5, h.le _ _ h6, h5, h6, h2, h3, h4⟩
  have hrow (z) (hz : z ∈ A) : (num m).IsRow (ob 0 z.1) (ob 1 z.2) (ob 2 (gap z.1 z.2)) := by
    obtain ⟨h1, h2, -⟩ := hA z hz
    exact isRow_ob h1 h2 rfl
  have hpt (z) (hz : z ∈ A) (s) (hs : s ∈ f z) := rw2_part (hA z hz).1 (hA z hz).2.1 hs
  refine ⟨A.image f, Fam.image (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => (hrow z hz).val.2.le) fun s A' hA' hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -, -, h5⟩ := hA z hz
    exact (mem_rowsIn.1 (row_mem h1 h2 rfl h3 h4 h5)).2
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA z hz
    refine ⟨![ob 0 z.1, ob 1 z.2, ob 2 (gap z.1 z.2)], fun p => ?_, ?_, ?_⟩
    · fin_cases p
      · show (num m).cls (ob 0 z.1) = (0, θ.1)
        rw [cls_ob h1, h5]
      · show (num m).cls (ob 1 z.2) = (1, θ.2)
        rw [cls_ob h2, h6]
      · show (num m).cls (ob 2 (gap z.1 z.2)) = (2, xor θ.1 θ.2)
        rw [cls_ob (h.le _ _ h7), ← h5, ← h6]
        congr 1
        unfold par gap
        rcases Nat.mod_two_eq_zero_or_one z.1 with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one z.2 with b | b <;>
        · have : ((z.1:ℤ) - z.2).natAbs % 2 = (z.1 % 2 + z.2 % 2) % 2 := by omega
          rw [this, a, b]; rfl
    · rw [Fin.sum_univ_three]
      exact (hrow z hz).val.1
    · show (tri (ob 0 z.1, ob 1 z.2, ob 2 (gap z.1 z.2))).val ∈ _
      rw [(hrow z hz).val.1]
      exact (hrow z hz).mem
  · exact row_deg (fun z hz => ⟨(hA z (hA' hz)).1, (hA z (hA' hz)).2.1⟩) hs
  · rw [card_image_of_injOn fun z hz z' hz' he => ?_]
    · exact h.row θ
    · obtain ⟨l1, l2, -⟩ := hA z hz
      obtain ⟨l3, l4, -⟩ := hA z' hz'
      have he' : f z = f z' := he
      have m1 : (ob 0 z.1 : Nm m) ∈ f z' := he' ▸ mem_insert_self _ _
      have m2 : (ob 1 z.2 : Nm m) ∈ f z' :=
        he' ▸ mem_insert_of_mem (mem_insert_self _ _)
      have e1 : z.1 = z'.1 := by
        rcases hpt z' hz' _ m1 with ⟨_, e⟩ | ⟨p, _⟩ | ⟨p, _⟩
        · rwa [ob_val l1] at e
        · exact absurd (show (0 : Fin 3) = 1 from p) (by decide)
        · exact absurd (show (0 : Fin 3) = 2 from p) (by decide)
      have e2 : z.2 = z'.2 := by
        rcases hpt z' hz' _ m2 with ⟨p, _⟩ | ⟨_, e⟩ | ⟨p, _⟩
        · exact absurd (show (1 : Fin 3) = 0 from p) (by decide)
        · rwa [ob_val l2] at e
        · exact absurd (show (1 : Fin 3) = 2 from p) (by decide)
      exact Prod.ext e1 e2

/-- Pairs completing one object. -/
abbrev Done (m : ℕ) (s : Nm m) (X : Finset (Nm m)) : Prop :=
  X.card = 2 ∧ {s} + X.val ∈ (num m).T

theorem pair_val {S : Type} [DecidableEq S] {a b : S} (h : a ≠ b) :
    ({a, b} : Finset S).val = {a} + {b} := by
  rw [insert_val_of_not_mem (by simpa using h)]
  rfl

theorem label_fam (hY : ∀ i, ∀ x ∈ Y i, x ≤ m) {i : Fin 3} (hi : i ≠ 2) {x : ℕ} (hx : x ≤ m)
    {a : ℝ} (ha : a ≤ (((Y (oth i)).filter fun y => gap x y ∈ Y 2).card : ℝ)) :
    ∃ 𝓐, Fam (objs m Y) 𝓐 2 (Done m (ob i x)) ∧ a ≤ 𝓐.card := by
  obtain ⟨o1, o2⟩ := oth_ne i
  let A := (Y (oth i)).filter fun y => gap x y ∈ Y 2
  let f : ℕ → Finset (Nm m) := fun y => {ob (oth i) y, ob 2 (gap x y)}
  have hA (y) (hy : y ∈ A) : y ≤ m ∧ y ∈ Y (oth i) ∧ gap x y ∈ Y 2 ∧ gap x y ≤ m := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact ⟨hY _ _ h1, h1, h2, hY _ _ h2⟩
  have hne (y) : (ob (oth i) y : Nm m) ≠ ob 2 (gap x y) := fun he => o2 (ob_fst he)
  have hpt (y) (hy : y ∈ A) (s) (hs : s ∈ f y) : (s.1 = oth i ∧ s.2.val = y) ∨
      (s.1 = 2 ∧ s.2.val = gap x y) := by
    obtain ⟨h1, -, -, h3⟩ := hA y hy
    simp only [f, mem_insert, mem_singleton] at hs
    exact hs.imp (ob_eq h1) (ob_eq h3)
  refine ⟨A.image f, Fam.image (fun y hy => ?_) (fun y hy => ⟨card_pair (hne y), ?_⟩)
    (fun y _ => card_le_two.trans (by norm_num)) fun s A' hA' hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hA y hy
    intro s hs
    simp only [f, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact (mem_objs h1).2 h2
    · exact (mem_objs h4).2 h3
  · obtain ⟨h1, h2, h3, h4⟩ := hA y hy
    simp only [f]
    rw [pair_val (hne y), ← add_assoc]
    refine Obj.Pair.mem ⟨rfl, ?_, ?_⟩
    · show (i = 0 ∧ oth i = 1) ∨ (i = 1 ∧ oth i = 0)
      fin_cases i
      · left; decide
      · right; decide
      · exact absurd rfl hi
    · show (((ob i x : Nm m).2.val : ℤ) - (ob (oth i) y : Nm m).2.val).natAbs =
        (ob 2 (gap x y) : Nm m).2.val
      rw [ob_val hx, ob_val h1, ob_val h4]
      rfl
  · by_cases h2 : s.1 = 2
    · refine (card_le_card (t:={x + s.2.val, x - s.2.val}) fun y hy => ?_).trans card_le_two
      rcases hpt y (hA' hy) s (hs y hy) with ⟨p, _⟩ | ⟨_, e⟩
      · exact absurd (p.symm.trans h2) o2
      · simp only [mem_insert, mem_singleton]
        unfold gap at e
        omega
    · refine (card_le_card (t:={s.2.val}) fun y hy => ?_).trans (by simp)
      rcases hpt y (hA' hy) s (hs y hy) with ⟨_, e⟩ | ⟨p, _⟩
      · exact mem_singleton.2 e.symm
      · exact absurd p h2
  · rw [card_image_of_injOn fun y hy y' hy' he => ?_]
    · exact ha
    · have he' : f y = f y' := he
      have m1 : (ob (oth i) y : Nm m) ∈ f y' := he' ▸ mem_insert_self _ _
      rcases hpt y' hy' _ m1 with ⟨_, e⟩ | ⟨p, _⟩
      · rwa [ob_val (hA y hy).1] at e
      · exact absurd p o2

theorem len_fam (hY : ∀ i, ∀ x ∈ Y i, x ≤ m) {d : ℕ} {a : ℝ}
    (ha : a ≤ (((Y 0).filter fun x => x + d ∈ Y 1).card : ℝ)) :
    ∃ 𝓐, Fam (objs m Y) 𝓐 2 (Done m (ob 2 d)) ∧ a ≤ 𝓐.card := by
  let A := (Y 0).filter fun x => x + d ∈ Y 1
  let f : ℕ → Finset (Nm m) := fun x => {ob 0 x, ob 1 (x + d)}
  have hA (x) (hx : x ∈ A) : x ≤ m ∧ x ∈ Y 0 ∧ x + d ∈ Y 1 ∧ x + d ≤ m := by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact ⟨hY _ _ h1, h1, h2, hY _ _ h2⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hne (x) : (ob 0 x : Nm m) ≠ ob 1 (x + d) := fun he => h01 (ob_fst he)
  have hpt (x) (hx : x ∈ A) (s) (hs : s ∈ f x) : (s.1 = 0 ∧ s.2.val = x) ∨
      (s.1 = 1 ∧ s.2.val = x + d) := by
    obtain ⟨h1, -, -, h3⟩ := hA x hx
    simp only [f, mem_insert, mem_singleton] at hs
    exact hs.imp (ob_eq h1) (ob_eq h3)
  refine ⟨A.image f, Fam.image (fun x hx => ?_) (fun x hx => ⟨card_pair (hne x), ?_⟩)
    (fun x _ => card_le_two.trans (by norm_num)) fun s A' hA' hs => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hA x hx
    intro s hs
    simp only [f, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact (mem_objs h1).2 h2
    · exact (mem_objs h4).2 h3
  · obtain ⟨h1, h2, h3, h4⟩ := hA x hx
    simp only [f]
    rw [pair_val (hne x), add_comm]
    exact (isRow_ob h1 h4 (by unfold gap; omega)).mem
  · refine (card_le_card (t:={s.2.val, s.2.val - d}) fun x hx => ?_).trans card_le_two
    simp only [mem_insert, mem_singleton]
    rcases hpt x (hA' hx) s (hs x hx) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  · rw [card_image_of_injOn fun x hx x' hx' he => ?_]
    · exact ha
    · have he' : f x = f x' := he
      have m1 : (ob 0 x : Nm m) ∈ f x' := he' ▸ mem_insert_self _ _
      rcases hpt x' hx' _ m1 with ⟨_, e⟩ | ⟨p, _⟩
      · rwa [ob_val (hA x hx).1] at e
      · exact absurd p h01

/-- **Length switch away from a small set.** -/
theorem Lists.len_exch (h : Lists m Y c) {s t : ℕ} (hs : s ∈ Y 2) (ht : t ∈ Y 2) (hne : s ≠ t)
    (hp : s % 2 = t % 2) (B : Finset (Nm m)) (hB : (4 * (B.card + 3) + 1 : ℝ) < c * m) :
    ∃ X ⊆ objs m Y, X.card ≤ 8 ∧ Disjoint B X ∧
      X.val + {ob 2 s} ∈ (num m).T ∧ X.val + {ob 2 t} ∈ (num m).T := by
  let A := (Y 0).filter fun a => a + s ∈ Y 1 ∧ a + t ∈ Y 1
  let f : ℕ → Finset (Nm m) := fun a => {ob 0 a, ob 1 (a+s), ob 1 (a+t)}
  have hA (a) (ha : a ∈ A) : a ∈ Y 0 ∧ a + s ∈ Y 1 ∧ a + t ∈ Y 1 ∧ a + s ≤ m ∧ a + t ≤ m := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ha
    exact ⟨h1, h2, h3, h.le _ _ h2, h.le _ _ h3⟩
  obtain ⟨a, ha, hd⟩ := avoid (A:=A) (f:=f) (D:=3) (fun v A' hA' hv => by
    refine (card_le_card (t:={v.2.val, v.2.val - s, v.2.val - t}) fun a ha => ?_).trans card_le_three
    have h1 := hv a ha
    obtain ⟨-, -, -, l1, l2⟩ := hA a (hA' ha)
    simp only [f, mem_insert, mem_singleton] at h1 ⊢
    rcases h1 with h1 | h1 | h1
    · have := (ob_eq (by omega) h1).2; omega
    · have := (ob_eq l1 h1).2; omega
    · have := (ob_eq l2 h1).2; omega) B (by
    have h1 := h.len s hs t ht hne hp
    have h2 : ((B.card * 3 : ℕ) : ℝ) < A.card := by
      push_cast
      have h3 : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
      linarith only [h1, hB, h3]
    exact_mod_cast h2)
  obtain ⟨a0, a1, a2, l1, l2⟩ := hA a ha
  have hc3 : (f a).card ≤ 3 := card_le_three
  obtain ⟨K, hK, hKc, hKd, k1, k2⟩ := h.label_exch (i:=1) (by decide) a1 a2 (by omega) (by omega)
    (B ∪ f a) (by
      have h1 : ((B ∪ f a).card : ℝ) ≤ B.card + 3 := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left hc3 _)
      linarith only [h1, hB])
  obtain ⟨hd1, hd2⟩ := disjoint_union_left.1 hKd
  have h01 {x y : ℕ} : (ob 0 x : Nm m) ≠ ob 1 y := fun he =>
    absurd (ob_fst he) (by decide)
  have hyy : (ob 1 (a+s) : Nm m) ≠ ob 1 (a+t) := fun he => by
    have := ob_inj l1 l2 he
    omega
  have hval : (f a).val = {ob 0 a} + {ob 1 (a+s)} + {ob 1 (a+t)} := by
    simp only [f]
    rw [insert_val_of_not_mem (by simp [h01]), pair_val hyy]
    rfl
  have hsw := length_switch (O:=num m) (isRow_ob (m:=m) (x:=a) (y:=a+s) (d:=s) (by omega) l1
    (by unfold gap; omega)) (isRow_ob (m:=m) (x:=a) (y:=a+t) (d:=t) (by omega) l2
    (by unfold gap; omega)) ⟨k1, k2⟩
  refine ⟨f a ∪ K, union_subset (fun v hv => ?_) hK, (card_union_le _ _).trans (by omega),
    disjoint_union_right.2 ⟨hd, hd1⟩, ?_⟩
  · simp only [f, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (mem_objs (by omega)).2 a0
    · exact (mem_objs l1).2 a1
    · exact (mem_objs l2).2 a2
  · rw [val_union hd2, hval]
    exact hsw

/-- **Stock of the reserve** outside a small set `W`. -/
theorem Lists.stock (h : Lists m Y c) {W : Finset (Nm m)} {k : ℕ} (hm : 1 ≤ m)
    (hk : 4 * ((k:ℝ) + W.card + 4) ≤ c * m) : (num m).Stock (objs m Y \ W) (objs m Y) k where
  sub := sdiff_subset
  row θ := by
    obtain ⟨𝓐, hA, hc⟩ := h.row_fam θ
    refine hA.supply ?_
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (((k + W.card) * (2*m+2) : ℕ) : ℝ) < 𝓐.card := by
      push_cast
      have h2 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) m)
      have h3 : 0 ≤ ((k:ℝ) + W.card) * (m - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hm')
      nlinarith only [h2, h3, hc, hm']
    exact_mod_cast h1
  exch s hs t ht hne hcls B hB := by
    have hsU := (mem_sdiff.1 hs).1
    have s1 : s.2.val ∈ Y s.1 := (mem_filter.1 hsU).2
    have t1 : t.2.val ∈ Y t.1 := (mem_filter.1 ht).2
    have hcls' : ((s.1, par s.2.val) : Cls) = (t.1, par t.2.val) := hcls
    have hpart : s.1 = t.1 := (Prod.ext_iff.1 hcls').1
    have hpar : s.2.val % 2 = t.2.val % 2 := par_eq.1 (Prod.ext_iff.1 hcls').2
    have hne' : s.2.val ≠ t.2.val := fun he => hne (Prod.ext hpart (Fin.ext he))
    have hBW : ((B ∪ W).card : ℝ) + 8 ≤ k + W.card := by
      have := card_union_le B W
      exact_mod_cast (show (B ∪ W).card + 8 ≤ k + W.card by omega)
    have key : ∃ X ⊆ objs m Y, X.card ≤ 8 ∧ Disjoint (B ∪ W) X ∧
        X.val + {ob s.1 s.2.val} ∈ (num m).T ∧ X.val + {ob t.1 t.2.val} ∈ (num m).T := by
      by_cases h2 : s.1 = 2
      · rw [← hpart, h2]
        rw [← hpart, h2] at t1
        rw [h2] at s1
        exact h.len_exch s1 t1 hne' hpar _ (by linarith only [hBW, hk])
      · rw [← hpart]
        rw [← hpart] at t1
        obtain ⟨X, hX, hc, hd, hT⟩ := h.label_exch h2 s1 t1 hne' hpar (B ∪ W)
          (by linarith only [hBW, hk])
        exact ⟨X, hX, hc.trans (by norm_num), hd, hT⟩
    obtain ⟨X, hX, hc, hd, hT⟩ := key
    rw [ob_eta, ob_eta] at hT
    obtain ⟨hd1, hd2⟩ := disjoint_union_left.1 hd
    exact ⟨X, subset_sdiff.2 ⟨hX, hd2.symm⟩, hc, hd1, hT⟩

end LargeTrees.Rows

import Mathlib

/-!
# The longest lengths next to suppliers

`hub_start`: contacts at right depth `y - b y` below suppliers of label `b y`, and children of some contacts at left depths,
give every deficit below `J` exactly once. The numbers `b y` are multiples of 12 and grow slowly. Explicit residues mod 12
replace the choice of children in the paper (`copies.tex`); contacts without a child remain at positive density.
-/

namespace LargeTrees.Start
open Finset

/-- Every `h ∈ X` gets a candidate, no two chosen candidates conflict. -/
theorem greedy {β : Type*} [Inhabited β] (bad : β → β → Prop) (hs : ∀ a b, bad a b → bad b a) (c : ℕ) (X : Finset ℕ)
    (K : ℕ → Finset β) (h1 : ∀ h ∈ X, c*(X.filter (· < h)).card < (K h).card)
    (h2 : ∀ h ∈ X, ∀ b, ∃ S : Finset β, S.card ≤ c ∧ ∀ a ∈ K h, bad a b → a ∈ S) :
    ∃ f : ℕ → β, (∀ h ∈ X, f h ∈ K h) ∧ ∀ h ∈ X, ∀ h' ∈ X, h ≠ h' → ¬ bad (f h) (f h') := by
  classical
  induction X using Finset.induction_on_max with
  | h0 => exact ⟨fun _ => default, by simp, by simp⟩
  | step x X hX ih =>
    have hx : x ∉ X := fun h => lt_irrefl _ (hX x h)
    obtain ⟨f, h3, h4⟩ := ih (fun h hh => (Nat.mul_le_mul_left c (card_le_card (filter_subset_filter _
      (subset_insert x X)))).trans_lt (h1 h (mem_insert_of_mem hh))) fun h hh => h2 h (mem_insert_of_mem hh)
    choose S hS hS' using h2 x (mem_insert_self x X)
    have h5 : (X.biUnion fun h => S (f h)).card < (K x).card := by
      refine (card_biUnion_le_card_mul _ _ c fun h _ => hS _).trans_lt ?_
      rw [mul_comm]
      refine (Nat.mul_le_mul_left c (card_le_card fun h hh => ?_)).trans_lt (h1 x (mem_insert_self x X))
      exact mem_filter.2 ⟨mem_insert_of_mem hh, hX h hh⟩
    obtain ⟨a, ha, ha'⟩ := exists_mem_not_mem_of_card_lt_card h5
    have key (h) (hh : h ∈ X) : ¬ bad a (f h) := fun hb => ha' (mem_biUnion.2 ⟨h, hh, hS' _ a ha hb⟩)
    refine ⟨Function.update f x a, fun h hh => ?_, fun h hh h' hh' hne => ?_⟩
    · rcases mem_insert.1 hh with rfl | hh
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (fun he : h = x => hx (he ▸ hh))]; exact h3 h hh
    · rcases mem_insert.1 hh with e | e <;> rcases mem_insert.1 hh' with e' | e'
      · exact absurd (e.trans e'.symm) hne
      · rw [e, Function.update_self, Function.update_of_ne (fun he : h' = x => hx (he ▸ e'))]; exact key h' e'
      · rw [e', Function.update_self, Function.update_of_ne (fun he : h = x => hx (he ▸ e))]
        exact fun hb => key h e (hs _ _ hb)
      · rw [Function.update_of_ne (fun he : h = x => hx (he ▸ e)),
          Function.update_of_ne (fun he : h' = x => hx (he ▸ e'))]
        exact h4 h e h' e' hne

variable {b : ℕ → ℕ}

/-- Right depth of the contact number `y`. -/
def dep (b : ℕ → ℕ) (y : ℕ) : ℕ := y - b y

/-- The depth of `y` exceeds all earlier ones. -/
def Good (b : ℕ → ℕ) (y : ℕ) : Prop := ∀ z < y, dep b z < dep b y

theorem Good.inj {y z : ℕ} (hy : Good b y) (hz : Good b z) (h : dep b y = dep b z) : y = z := by
  rcases lt_trichotomy y z with h1 | h1 | h1
  · exact absurd h (hz y h1).ne
  · exact h1
  · exact absurd h.symm (hy z h1).ne

open scoped Classical in
/-- Few numbers are skipped. -/
theorem skipped (hb : Monotone b) (n : ℕ) : ((Icc 1 n).filter fun y => ¬ Good b y).card ≤ b n := by
  have key (n : ℕ) : ∀ y ≤ n, dep b y ≤ ((Icc 1 n).filter (Good b)).card := by
    induction n with
    | zero => intro y hy; obtain rfl := Nat.le_zero.1 hy; simp [dep]
    | succ n ih =>
      have h1 : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext; simp only [mem_Icc, mem_insert]; omega
      have h2 : n+1 ∉ (Icc 1 n).filter (Good b) := by simp
      intro y hy
      by_cases hg : Good b (n+1)
      · rw [h1, filter_insert, if_pos hg, card_insert_of_not_mem h2]
        rcases Nat.lt_or_ge y (n+1) with h3 | h3
        · exact (ih y (by omega)).trans (Nat.le_succ _)
        · obtain rfl : y = n+1 := by omega
          have h4 := ih n le_rfl
          have h5 := hb (Nat.le_succ n)
          unfold dep at h4 ⊢; simp only [Nat.succ_eq_add_one] at h5; omega
      · rw [h1, filter_insert, if_neg hg]
        rcases Nat.lt_or_ge y (n+1) with h3 | h3
        · exact ih y (by omega)
        · obtain rfl : y = n+1 := by omega
          unfold Good at hg; push_neg at hg
          obtain ⟨z, hz, h4⟩ := hg
          exact h4.trans (ih z (by omega))
  have h1 := key n n le_rfl
  have h2 := filter_card_add_filter_neg_card_eq_card (s:=Icc 1 n) (Good b)
  rw [Nat.card_Icc] at h2
  unfold dep at h1; omega

/-- Contact whose child gives the deficit `4k`. -/
def yy (k : ℕ) : ℕ := 12*(k/6) + if k%6 = 0 then 5 else if k%6 = 1 then 6 else if k%6 = 2 then 7 else
  if k%6 = 3 then 9 else if k%6 = 4 then 10 else 11

theorem yy_spec (k : ℕ) : 2*k ≤ yy k + 6 ∧ yy k ≤ 2*k + 5 ∧
    ((k%6 = 0 ∧ yy k%12 = 5) ∨ (k%6 = 1 ∧ yy k%12 = 6) ∨ (k%6 = 2 ∧ yy k%12 = 7) ∨
      (k%6 = 3 ∧ yy k%12 = 9) ∨ (k%6 = 4 ∧ yy k%12 = 10) ∨ (k%6 = 5 ∧ yy k%12 = 11)) ∧ yy k/12 = k/6 := by
  unfold yy; split_ifs <;> omega

theorem yy_inj {k l : ℕ} (h : yy k = yy l) : k = l := by
  have h1 := yy_spec k
  have h2 := yy_spec l
  rw [h] at h1; omega

/-- Residue of the depth of a spare contact that serves `h`. -/
def rr (h : ℕ) : ℕ := if h%12 = 0 ∨ h%12 = 3 ∨ h%12 = 5 ∨ h%12 = 6 ∨ h%12 = 9 then 1 else
  if h%12 = 4 ∨ h%12 = 7 ∨ h%12 = 10 ∨ h%12 = 1 then 2 else 3

theorem rr_spec {h t : ℕ} (ht : t ≤ h) (hr : t%12 = rr h) :
    ((h-t)%12 = 2 ∨ (h-t)%12 = 4 ∨ (h-t)%12 = 5 ∨ (h-t)%12 = 8 ∨ (h-t)%12 = 11) := by
  unfold rr at hr; split_ifs at hr <;> omega

theorem rr_mem (h : ℕ) : rr h = 1 ∨ rr h = 2 ∨ rr h = 3 := by
  unfold rr; split_ifs <;> simp

theorem residue_count {a n r : ℕ} (hr : r < 12) : n ≤ ((Ico a (a+12*n)).filter fun y => y%12 = r).card := by
  have h1 : ((range n).image fun i => a + (r + 11*a)%12 + 12*i) ⊆ (Ico a (a+12*n)).filter fun y => y%12 = r := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hi
    rw [mem_filter, mem_Ico]; omega
  have h2 := card_le_card h1
  rwa [card_image_of_injective _ (fun i j h => by omega), card_range] at h2

set_option maxHeartbeats 2000000 in
/-- **All deficits below `J` next to suppliers.** `V`: contacts used; `c h`: contact whose child gives `h ∉ V`;
`R`: spare contacts. -/
theorem hub_start (hb : Monotone b) (h12 : ∀ y, 12 ∣ b y) (hs : ∀ y, 1000*b y ≤ y) {J : ℕ} (hJ : 10000 ≤ J) :
    ∃ (V R : Finset ℕ) (c : ℕ → ℕ), V ⊆ range J ∧ (∀ y ∈ V, Good b y) ∧
      (∀ h < J, h ∉ V → c h ∈ V ∧ dep b (c h) < h ∧ 5*(h - dep b (c h)) ≤ 4*J ∧ ¬ 12 ∣ h - dep b (c h)) ∧
      (∀ h < J, h ∉ V → ∀ h' < J, h' ∉ V → h ≠ h' →
        c h ≠ c h' ∧ h - dep b (c h) ≠ h' - dep b (c h')) ∧
      R ⊆ V ∧ (∀ r ∈ R, 8*r ≤ J ∧ ∀ h < J, h ∉ V → c h ≠ r) ∧ J ≤ 200*R.card := by
  classical
  have small (y : ℕ) (hy : y < 12000) : b y = 0 := by
    obtain ⟨k, hk⟩ := h12 y
    have := hs y; omega
  have good0 (y : ℕ) (hy : y < 12000) : Good b y := fun z hz => by
    unfold dep; rw [small y hy, small z (by omega)]; omega
  have dle (y : ℕ) : dep b y ≤ y := Nat.sub_le _ _
  have dge (y : ℕ) : 999*y ≤ 1000*dep b y := by have := hs y; unfold dep; omega
  have dmod (y : ℕ) : dep b y % 12 = y % 12 := by
    obtain ⟨k, hk⟩ := h12 y
    have := hs y; unfold dep; omega
  let V := (range J).filter fun y => Good b y ∧ (y < 24 ∨ y%4 ≠ 0)
  let P (h : ℕ) : Prop := 24 ≤ h ∧ h%4 = 0 ∧ Good b (yy (h/4))
  let F := (range J).filter fun h => h ∉ V ∧ ¬ P h
  have hF (h : ℕ) (hh : h ∈ F) : 12000 ≤ h ∧ h < J := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hh
    rw [mem_range] at h1
    refine ⟨?_, h1⟩
    by_contra h4
    push_neg at h4
    by_cases h5 : h < 24 ∨ h%4 ≠ 0
    · exact h2 (mem_filter.2 ⟨mem_range.2 h1, good0 h h4, h5⟩)
    · push_neg at h5
      exact h3 ⟨h5.1, h5.2, good0 _ (by have := yy_spec (h/4); omega)⟩
  -- few lost deficits
  have cF (n : ℕ) : (F.filter (· < n)).card ≤ 2*b n := by
    let A := (Icc 1 n).filter fun y => ¬ Good b y
    have h1 : F.filter (· < n) ⊆ A ∪ (F.filter (· < n)).filter fun h => h%4 = 0 ∧ ¬ Good b (yy (h/4)) := by
      intro h hh
      obtain ⟨h1, h2⟩ := mem_filter.1 hh
      have h3 := hF h h1
      obtain ⟨h4, h5, h6⟩ := mem_filter.1 h1
      by_cases h7 : h%4 = 0
      · exact mem_union_right _ (mem_filter.2 ⟨hh, h7, fun h8 => h6 ⟨by omega, h7, h8⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h2.le⟩, fun h8 =>
          h5 (mem_filter.2 ⟨h4, h8, Or.inr h7⟩)⟩)
    have h2 : ((F.filter (· < n)).filter fun h => h%4 = 0 ∧ ¬ Good b (yy (h/4))).card ≤ A.card := by
      refine card_le_card_of_injOn (fun h => yy (h/4)) (fun h hh => ?_) fun h hh h' hh' he => ?_
      · obtain ⟨h1, _, h3⟩ := mem_filter.1 (mem_coe.1 hh)
        obtain ⟨h1, h4⟩ := mem_filter.1 h1
        have := hF h h1
        have := yy_spec (h/4)
        show yy (h/4) ∈ (A : Set ℕ)
        exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h3⟩)
      · have h1 := (mem_filter.1 (mem_coe.1 hh)).2.1
        have h2 := (mem_filter.1 (mem_coe.1 hh')).2.1
        have := yy_inj he
        omega
    have h3 := skipped hb n
    have h4 := (card_le_card h1).trans (card_union_le _ _)
    have h5 : A.card ≤ b n := h3
    omega
  -- choice of spare contacts
  let D (h : ℕ) : Finset ℕ := (Ico (h/4) (h/4+12*(h/60))).filter fun y => y%12 = rr h ∧ Good b y
  let K (h : ℕ) : Finset (ℕ × ℕ) := (D h).image fun z => (z, h - dep b z)
  have hD (h : ℕ) (hh : 12000 ≤ h) : h/60 ≤ (D h).card + b h := by
    have h1 := residue_count (a:=h/4) (n:=h/60) (r:=rr h) (by rcases rr_mem h with h | h | h <;> omega)
    have h2 : (Ico (h/4) (h/4+12*(h/60))).filter (fun y => y%12 = rr h) ⊆
        D h ∪ (Icc 1 h).filter fun y => ¬ Good b y := by
      intro y hy
      obtain ⟨h3, h4⟩ := mem_filter.1 hy
      rw [mem_Ico] at h3
      by_cases h5 : Good b y
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Ico.2 h3, h4, h5⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h5⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := skipped hb h
    omega
  have hK (h : ℕ) : (K h).card = (D h).card :=
    card_image_of_injective _ fun x y hxy => (Prod.ext_iff.1 hxy).1
  obtain ⟨g, hg1, hg2⟩ := greedy (fun u v : ℕ × ℕ => u.1 = v.1 ∨ u.2 = v.2)
    (fun u v h => h.imp Eq.symm Eq.symm) 2 F K (fun h hh => by
      have h1 := cF h
      have h2 := hF h hh
      have h3 := hD h h2.1
      have h4 := hs h
      rw [hK]; omega) fun h hh v => by
      have h1 : ((K h).filter fun u => u.1 = v.1 ∨ u.2 = v.2).card ≤ 2 := by
        have h2 : (K h).filter (fun u => u.1 = v.1 ∨ u.2 = v.2) ⊆
            ((K h).filter fun u => u.1 = v.1) ∪ (K h).filter fun u => u.2 = v.2 := by
          rw [filter_or]
        refine (card_le_card h2).trans ((card_union_le _ _).trans (add_le_add ?_ ?_ : _ ≤ 1 + 1)) <;>
          refine card_le_one.2 fun u hu u' hu' => ?_ <;>
          obtain ⟨hu, e⟩ := mem_filter.1 hu <;> obtain ⟨hu', e'⟩ := mem_filter.1 hu' <;>
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hu <;> obtain ⟨z', hz', rfl⟩ := mem_image.1 hu'
        · have : z = z' := e.trans e'.symm
          rw [this]
        · obtain ⟨hz1, _, hz2⟩ := mem_filter.1 hz
          obtain ⟨hz3, _, hz4⟩ := mem_filter.1 hz'
          rw [mem_Ico] at hz1 hz3
          have h3 : h - dep b z = h - dep b z' := e.trans e'.symm
          have h4 := dle z
          have h5 := dle z'
          have : z = z' := hz2.inj hz4 (by omega)
          rw [this]
      exact ⟨_, h1, fun a ha hb => mem_filter.2 ⟨ha, hb⟩⟩
  have gs (h : ℕ) (hh : h ∈ F) : (g h).2 = h - dep b (g h).1 ∧ h/4 ≤ (g h).1 ∧ (g h).1 < h/4+12*(h/60) ∧
      (g h).1%12 = rr h ∧ Good b (g h).1 := by
    obtain ⟨z, hz, h1⟩ := mem_image.1 (hg1 h hh)
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hz
    rw [mem_Ico] at h2
    rw [← h1]; exact ⟨rfl, h2.1, h2.2, h3, h4⟩
  let c (h : ℕ) : ℕ := if P h then yy (h/4) else (g h).1
  have cP {h : ℕ} (hp : P h) : c h = yy (h/4) := if_pos hp
  have cN {h : ℕ} (hp : ¬ P h) : c h = (g h).1 := if_neg hp
  have inF {h : ℕ} (h1 : h < J) (h2 : h ∉ V) (h3 : ¬ P h) : h ∈ F := mem_filter.2 ⟨mem_range.2 h1, h2, h3⟩
  have eP {h : ℕ} (hp : P h) : (h - dep b (c h))%12 = (h - yy (h/4))%12 ∧ dep b (c h) ≤ yy (h/4) ∧
      999*yy (h/4) ≤ 1000*dep b (c h) ∧ dep b (c h) % 12 = yy (h/4) % 12 := by
    rw [cP hp]
    have h1 := dle (yy (h/4))
    have h2 := dge (yy (h/4))
    have h3 := dmod (yy (h/4))
    have h4 := yy_spec (h/4)
    have h5 := hp.1
    refine ⟨?_, h1, h2, h3⟩
    omega
  have eN {h : ℕ} (hh : h ∈ F) (hp : ¬ P h) : (g h).2 = h - dep b (c h) ∧ h/4 ≤ c h ∧ c h < h/4+12*(h/60) ∧
      c h%12 = rr h ∧ Good b (c h) ∧ dep b (c h) ≤ c h ∧ 999*c h ≤ 1000*dep b (c h) ∧
      dep b (c h) % 12 = c h % 12 := by
    rw [cN hp]
    obtain ⟨h1, h2, h3, h4, h5⟩ := gs h hh
    exact ⟨h1, h2, h3, h4, h5, dle _, dge _, dmod _⟩
  let R := (Ico 0 (0+12*(J/96))).filter fun y => (y%12 = 1 ∧ Good b y) ∧ ∀ h < J, h ∉ V → c h ≠ y
  refine ⟨V, R, c, filter_subset _ _, fun y hy => (mem_filter.1 hy).2.1, fun h h1 h2 => ?_,
    fun h h1 h2 h' h1' h2' hne => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · by_cases hp : P h
    · obtain ⟨e1, e2, e3, e4⟩ := eP hp
      have h4 := yy_spec (h/4)
      obtain ⟨p1, p2, p3⟩ := hp
      refine ⟨mem_filter.2 ⟨mem_range.2 ?_, ?_⟩, by omega, by omega, by omega⟩
      · rw [cP ⟨p1, p2, p3⟩]; omega
      · rw [cP ⟨p1, p2, p3⟩]; exact ⟨p3, by omega⟩
    · have h3 := inF h1 h2 hp
      have h4 := hF h h3
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := eN h3 hp
      have h5 := rr_mem h
      have h6 := rr_spec (h:=h) (t:=dep b (c h)) (by omega) (by omega)
      exact ⟨mem_filter.2 ⟨mem_range.2 (by omega), e5, by omega⟩, by omega, by omega, by omega⟩
  · by_cases hp : P h <;> by_cases hp' : P h'
    · obtain ⟨e1, e2, e3, e4⟩ := eP hp
      obtain ⟨e1', e2', e3', e4'⟩ := eP hp'
      have h4 := yy_spec (h/4)
      have h4' := yy_spec (h'/4)
      obtain ⟨p1, p2, p3⟩ := hp
      obtain ⟨p1', p2', p3'⟩ := hp'
      rw [cP ⟨p1, p2, p3⟩, cP ⟨p1', p2', p3'⟩] at *
      refine ⟨fun he => hne (by have := yy_inj he; omega), fun he => ?_⟩
      have h5 : (h/4)%6 = (h'/4)%6 := by omega
      have s1 := hs (yy (h/4))
      have s2 := hs (yy (h'/4))
      unfold dep at he e2 e2'
      rcases Nat.lt_or_ge (h/4) (h'/4) with h6 | h6
      · have := hb (show yy (h/4) ≤ yy (h'/4) by omega); omega
      · have := hb (show yy (h'/4) ≤ yy (h/4) by omega); omega
    · have h3 := inF h1' h2' hp'
      have h5 := hF h' h3
      obtain ⟨e1, e2, e3, e4⟩ := eP hp
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := eN h3 hp'
      have h4 := yy_spec (h/4)
      have h6 := rr_mem h'
      have h7 := rr_spec (h:=h') (t:=dep b (c h')) (by omega) (by omega)
      have h8 := cP hp
      have h9 := hp.1
      have h10 := hp.2.1
      constructor <;> omega
    · have h3 := inF h1 h2 hp
      have h5 := hF h h3
      obtain ⟨e1, e2, e3, e4⟩ := eP hp'
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := eN h3 hp
      have h4 := yy_spec (h'/4)
      have h6 := rr_mem h
      have h7 := rr_spec (h:=h) (t:=dep b (c h)) (by omega) (by omega)
      have h8 := cP hp'
      have h9 := hp'.1
      have h10 := hp'.2.1
      constructor <;> omega
    · have h3 := inF h1 h2 hp
      have h3' := inF h1' h2' hp'
      have h4 := hg2 h h3 h' h3' hne
      rw [not_or, (eN h3 hp).1, (eN h3' hp').1, ← cN hp, ← cN hp'] at h4
      exact h4
  · obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := mem_filter.1 hy
    rw [mem_Ico] at h1
    exact mem_filter.2 ⟨mem_range.2 (by omega), h3, by omega⟩
  · obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := mem_filter.1 hy
    rw [mem_Ico] at h1
    exact ⟨by omega, h4⟩
  · have h1 := residue_count (a:=0) (n:=J/96) (r:=1) (by omega)
    have h2 : (Ico 0 (0+12*(J/96))).filter (fun y => y%12 = 1) ⊆ (R ∪ (Icc 1 J).filter fun y => ¬ Good b y) ∪
        (F.filter (· < J)).image c := by
      intro y hy
      obtain ⟨h3, h4⟩ := mem_filter.1 hy
      rw [mem_Ico] at h3
      by_cases h5 : Good b y
      · by_cases h6 : ∀ h < J, h ∉ V → c h ≠ y
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_Ico.2 h3, ⟨h4, h5⟩, h6⟩))
        · push_neg at h6
          obtain ⟨h, h7, h8, h9⟩ := h6
          have h10 : ¬ P h := fun hp => by
            have := yy_spec (h/4)
            rw [cP hp] at h9; omega
          exact mem_union_right _ (mem_image.2 ⟨h, mem_filter.2 ⟨inF h7 h8 h10, h7⟩, h9⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h5⟩))
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (add_le_add_right (card_union_le _ _) _))
    have h4 := skipped hb J
    have h5 : ((F.filter (· < J)).image c).card ≤ (F.filter (· < J)).card := card_image_le
    have h6 := cF J
    have h7 := hs J
    omega

end LargeTrees.Start

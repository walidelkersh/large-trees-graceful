import LargeTrees.Rows.Draw
import LargeTrees.Rows.Supply

/-!
# Rows: the count tests

The four families of patterns behind the counts of `Good` (`Lists and switches`, `completion.tex`):
patterns sit on different integers, have at most five objects, each object lies in at most four
patterns of a family, and the families are large.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset
open scoped Classical

variable {m J : ℕ} {p₀ : ℝ} {p : Nm m → ℝ}

theorem apart_of {S : Finset (Nm m)}
    (h : ∀ u ∈ S, ∀ v ∈ S, u.1 ≠ v.1 → u.2.val ≠ v.2.val) : Apart S := fun u hu v hv hne he =>
  h u hu v hv (fun hp => hne (Prod.ext hp he)) (congrArg Fin.val he)

/-- A family of patterns that `counts` accepts. -/
structure Pat (m : ℕ) (p₀ : ℝ) (p : Nm m → ℝ) (A : Finset ℕ) (S : ℕ → Finset (Nm m)) : Prop where
  le : ∀ a ∈ A, a ≤ m
  ok : ∀ a ∈ A, Apart (S a) ∧ (S a).card ≤ 5 ∧ ∀ v ∈ S a, p₀ ≤ p v
  deg : ∀ v, ∀ A' ⊆ A, (∀ a ∈ A', v ∈ S a) → A'.card ≤ 4

theorem Pat.none (S : ℕ → Finset (Nm m)) : Pat m p₀ p ∅ S :=
  ⟨by simp, by simp, fun v A' h _ => by rw [subset_empty.1 h]; simp⟩

/-- Label completions. -/
def A₁ (m J x : ℕ) (b : Bool) : Finset ℕ := (range (m+1)).filter fun y =>
  par y = b ∧ 1 ≤ y ∧ 1 ≤ gap x y ∧ 10*gap x y ≤ 9*m ∧ gap x y + J ≤ m ∧ y ≠ gap x y

def S₁ (m : ℕ) (i : Fin 3) (x y : ℕ) : Finset (Nm m) := {ob (oth i) y, ob 2 (gap x y)}

/-- Label switches. -/
def A₂ (m s t : ℕ) : Finset ℕ := ((range (m+1)).filter fun u => u % 2 = s % 2) \
  {0, s, t, s/3, t/3, (t-s)/2, (s-t)/2}

/-- Length switches. -/
def A₃ (m s t : ℕ) : Finset ℕ := (range (m+1)).filter fun a => 1 ≤ a ∧ a + s ≤ m ∧ a + t ≤ m

def S₃ (m s t a : ℕ) : Finset (Nm m) := {ob 0 a, ob 1 (a+s), ob 1 (a+t)}

/-- Length completions. -/
def A₄ (m d : ℕ) : Finset ℕ := (range (m+1)).filter fun a => m - d ≤ 3*a ∧ 3*a ≤ 2*(m-d)

def S₄ (m d a : ℕ) : Finset (Nm m) := {ob 0 a, ob 1 (a+d)}

variable (hl : ∀ i, i ≠ 2 → ∀ x, 1 ≤ x → x ≤ m → p₀ ≤ p (ob i x))
  (hd : ∀ d, 1 ≤ d → d + J ≤ m → p₀ ≤ p (ob 2 d))
include hl

include hd in
theorem pat₁ (i : Fin 3) (x : ℕ) (b : Bool) : Pat m p₀ p (A₁ m J x b) (S₁ m i x) := by
  have hA {y} (hy : y ∈ A₁ m J x b) := mem_filter.1 hy
  refine ⟨fun y hy => by have := mem_range.1 (hA hy).1; omega, fun y hy => ⟨?_, ?_, ?_⟩,
    fun v A' hA' hv => ?_⟩
  · obtain ⟨h1, -, h2, h3, -, h4, h5⟩ := hA hy
    have h1 := mem_range.1 h1
    refine apart_of fun u hu v hv hne => ?_
    simp only [S₁, mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (by rw [hu, hv]) hne
    · rw [(ob_eq (by omega) hu).2, (ob_eq (by omega) hv).2]; exact h5
    · rw [(ob_eq (by omega) hu).2, (ob_eq (by omega) hv).2]; exact h5.symm
    · exact absurd (by rw [hu, hv]) hne
  · exact card_le_two.trans (by norm_num)
  · obtain ⟨h1, -, h2, h3, -, h4, h5⟩ := hA hy
    have h1 := mem_range.1 h1
    intro v hv
    simp only [S₁, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hl _ (oth_ne i).2 y h2 (by omega)
    · exact hd _ h3 h4
  · refine (card_le_card (t:={v.2.val, x + v.2.val, x - v.2.val}) fun y hy => ?_).trans
      (card_le_three.trans (by norm_num))
    have h2 := hv y hy
    obtain ⟨h3, -, -, -, -, h4, -⟩ := hA (hA' hy)
    have h3 := mem_range.1 h3
    simp only [S₁, mem_insert, mem_singleton] at h2 ⊢
    rcases h2 with h2 | h2
    · have := (ob_eq (by omega) h2).2; omega
    · have := (ob_eq (by omega) h2).2
      unfold gap at this; omega

set_option maxHeartbeats 1000000 in
include hd in
theorem pat₂ (hJ : 2*J ≤ m) {i : Fin 3} (hi : i ≠ 2) {s t : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (ht : 1 ≤ t) (htm : t ≤ m) (hp : s % 2 = t % 2) :
    Pat m p₀ p (A₂ m s t) fun u => (swL m i s t u).toFinset := by
  have hA {u} (hu : u ∈ A₂ m s t) : u ≤ m ∧ u % 2 = s % 2 ∧ u ≠ 0 ∧ u ≠ s ∧ u ≠ t ∧ u ≠ s/3 ∧
      u ≠ t/3 ∧ u ≠ (t-s)/2 ∧ u ≠ (s-t)/2 := by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    simp only [mem_insert, mem_singleton, not_or] at h2
    exact ⟨by have := mem_range.1 h3; omega, h4, h2⟩
  obtain ⟨o1, o2⟩ := oth_ne i
  have hS {u} (hu : u ∈ A₂ m s t) {v : Nm m} (hv : v ∈ (swL m i s t u).toFinset) :
      (v.1 = i ∧ v.2.val = u) ∨
      (v.1 = oth i ∧ v.2.val = (s+u)/2) ∨ (v.1 = 2 ∧ v.2.val = gap s u/2) ∨
      (v.1 = oth i ∧ v.2.val = (t+u)/2) ∨ (v.1 = 2 ∧ v.2.val = gap t u/2) := by
    obtain ⟨h2, -⟩ := hA hu
    simp only [swL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | h1 | h1 | h1 | h1
    · exact Or.inl (ob_eq h2 h1)
    · exact Or.inr (Or.inl (ob_eq (by omega) h1))
    · exact Or.inr (Or.inr (Or.inl (ob_eq (by unfold gap; omega) h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ob_eq (by omega) h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ob_eq (by unfold gap; omega) h1))))
  refine ⟨fun u hu => (hA hu).1, fun u hu => ⟨?_, ?_, fun v hv => ?_⟩, fun v A' hA' hv =>
    piv_deg hi hsm htm hp (fun u hu => ⟨(hA (hA' hu)).1, (hA (hA' hu)).2.1⟩) hv⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hA hu
    refine apart_of fun v hv v' hv' hne => ?_
    have h1 := hS hu hv
    have h2 := hS hu hv'
    unfold gap at h1 h2
    rcases h1 with ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ <;>
    rcases h2 with ⟨p2, u2⟩ | ⟨p2, u2⟩ | ⟨p2, u2⟩ | ⟨p2, u2⟩ | ⟨p2, u2⟩ <;>
    first
    | exact absurd (p1.trans p2.symm) hne
    | (rw [u1, u2]; omega)
  · exact (List.toFinset_card_le _).trans (by simp [swL])
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hA hu
    have he : v = ob v.1 v.2.val := (ob_eta v).symm
    have h1 := hS hu hv
    unfold gap at h1
    rw [he]
    rcases h1 with ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ <;> rw [p1, u1]
    · exact hl _ hi _ (by omega) (by omega)
    · exact hl _ o2 _ (by omega) (by omega)
    · exact hd _ (by omega) (by omega)
    · exact hl _ o2 _ (by omega) (by omega)
    · exact hd _ (by omega) (by omega)

theorem pat₃ {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : Pat m p₀ p (A₃ m s t) (S₃ m s t) := by
  have hA {a} (ha : a ∈ A₃ m s t) := (mem_filter.1 ha).2
  have hS {a} (ha : a ∈ A₃ m s t) {v : Nm m} (hv : v ∈ S₃ m s t a) :
      (v.1 = 0 ∧ v.2.val = a) ∨ (v.1 = 1 ∧ v.2.val = a+s) ∨ (v.1 = 1 ∧ v.2.val = a+t) := by
    obtain ⟨h1, h2, h3⟩ := hA ha
    simp only [S₃, mem_insert, mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl (ob_eq (by omega) h)
    · exact Or.inr (Or.inl (ob_eq h2 h))
    · exact Or.inr (Or.inr (ob_eq h3 h))
  refine ⟨fun a ha => by have := hA ha; omega, fun a ha => ⟨?_, card_le_three.trans (by norm_num),
    fun v hv => ?_⟩, fun v A' hA' hv => ?_⟩
  · refine apart_of fun v hv v' hv' hne => ?_
    rcases hS ha hv with ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ <;>
    rcases hS ha hv' with ⟨p2, u2⟩ | ⟨p2, u2⟩ | ⟨p2, u2⟩ <;>
    first
    | exact absurd (p1.trans p2.symm) hne
    | (rw [u1, u2]; omega)
  · obtain ⟨h1, h2, h3⟩ := hA ha
    rw [← ob_eta v]
    rcases hS ha hv with ⟨p1, u1⟩ | ⟨p1, u1⟩ | ⟨p1, u1⟩ <;> rw [p1, u1]
    · exact hl _ (by decide) _ h1 (by omega)
    · exact hl _ (by decide) _ (by omega) h2
    · exact hl _ (by decide) _ (by omega) h3
  · refine (card_le_card (t:={v.2.val, v.2.val - s, v.2.val - t}) fun a ha => ?_).trans
      (card_le_three.trans (by norm_num))
    simp only [mem_insert, mem_singleton]
    rcases hS (hA' ha) (hv a ha) with ⟨-, u1⟩ | ⟨-, u1⟩ | ⟨-, u1⟩ <;> omega

theorem pat₄ {d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) : Pat m p₀ p (A₄ m d) (S₄ m d) := by
  have hA {a} (ha : a ∈ A₄ m d) := (mem_filter.1 ha).2
  have hS {a} (ha : a ∈ A₄ m d) {v : Nm m} (hv : v ∈ S₄ m d a) :
      (v.1 = 0 ∧ v.2.val = a) ∨ (v.1 = 1 ∧ v.2.val = a+d) := by
    obtain ⟨h1, h2⟩ := hA ha
    simp only [S₄, mem_insert, mem_singleton] at hv
    rcases hv with h | h
    · exact Or.inl (ob_eq (by omega) h)
    · exact Or.inr (ob_eq (by omega) h)
  refine ⟨fun a ha => by have := hA ha; omega, fun a ha => ⟨?_, card_le_two.trans (by norm_num),
    fun v hv => ?_⟩, fun v A' hA' hv => ?_⟩
  · refine apart_of fun v hv v' hv' hne => ?_
    rcases hS ha hv with ⟨p1, u1⟩ | ⟨p1, u1⟩ <;>
    rcases hS ha hv' with ⟨p2, u2⟩ | ⟨p2, u2⟩ <;>
    first
    | exact absurd (p1.trans p2.symm) hne
    | (rw [u1, u2]; omega)
  · obtain ⟨h1, h2⟩ := hA ha
    rw [← ob_eta v]
    rcases hS ha hv with ⟨p1, u1⟩ | ⟨p1, u1⟩ <;> rw [p1, u1]
    · exact hl _ (by decide) _ (by omega) (by omega)
    · exact hl _ (by decide) _ (by omega) (by omega)
  · refine (card_le_card (t:={v.2.val, v.2.val - d}) fun a ha => ?_).trans
      (card_le_two.trans (by norm_num))
    simp only [mem_insert, mem_singleton]
    rcases hS (hA' ha) (hv a ha) with ⟨-, u1⟩ | ⟨-, u1⟩ <;> omega

omit hl

theorem card₁ (hm : 100 ≤ m) (hJ : 2*J ≤ m) {x : ℕ} (hx : 1 ≤ x) (hxm : x ≤ m) (b : Bool) :
    m/10 ≤ (A₁ m J x b).card := by
  obtain ⟨e, he, hb⟩ : ∃ e, e ≤ 1 ∧ par (x+1+e) = b := by
    by_cases h : par (x+1) = b
    · exact ⟨0, by omega, h⟩
    · refine ⟨1, le_rfl, ?_⟩
      unfold par at h ⊢
      cases b <;> simp at h ⊢ <;> omega
  have hpar (z : ℕ) (hz : z % 2 = (x+1+e) % 2) : par z = b := by rw [← hb]; exact par_eq.2 hz
  rw [← card_range (m/10)]
  by_cases h : 2*x ≤ m
  · refine card_le_card_of_injOn (fun k => x + (2*k+1+e)) (fun k hk => ?_) fun k _ k' _ h => ?_
    · have hk := mem_range.1 (mem_coe.1 hk)
      beta_reduce
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), hpar _ (by omega), ?_⟩)
      unfold gap
      omega
    · dsimp only at h; omega
  · refine card_le_card_of_injOn (fun k => x - (2*k+1+e)) (fun k hk => ?_) fun k hk k' hk' h => ?_
    · have hk := mem_range.1 (mem_coe.1 hk)
      beta_reduce
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), hpar _ (by omega), ?_⟩)
      unfold gap
      omega
    · have hk := mem_range.1 (mem_coe.1 hk)
      have hk' := mem_range.1 (mem_coe.1 hk')
      dsimp only at h; omega

theorem card₂ (s t : ℕ) : m/2 ≤ (A₂ m s t).card + 7 := by
  have h1 : m/2 ≤ ((range (m+1)).filter fun u => u % 2 = s % 2).card := by
    rw [← card_range (m/2)]
    refine card_le_card_of_injOn (fun k => 2*k + s % 2) (fun k hk => ?_) fun k _ k' _ h => ?_
    · have hk := mem_range.1 (mem_coe.1 hk)
      beta_reduce
      exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    · dsimp only at h; omega
  have h2 := le_card_sdiff ({0, s, t, s/3, t/3, (t-s)/2, (s-t)/2} : Finset ℕ)
    ((range (m+1)).filter fun u => u % 2 = s % 2)
  have h3 : ({0, s, t, s/3, t/3, (t-s)/2, (s-t)/2} : Finset ℕ).card ≤ 7 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
  unfold A₂
  omega

theorem card₃ {s t : ℕ} (hs : 10*s ≤ 9*m) (ht : 10*t ≤ 9*m) : m/10 ≤ (A₃ m s t).card := by
  rw [← card_range (m/10)]
  refine card_le_card_of_injOn (fun k => k+1) (fun k hk => ?_) fun k _ k' _ h => ?_
  · have hk := mem_range.1 (mem_coe.1 hk)
    beta_reduce
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
  · dsimp only at h; omega

theorem card₄ {d : ℕ} (hd1 : 1 ≤ d) : m - d ≤ 3*(A₄ m d).card + 3 := by
  have h1 : (Icc ((m-d+2)/3) (2*(m-d)/3)).card ≤ (A₄ m d).card := by
    refine card_le_card fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.1 ha
    exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  rw [Nat.card_Icc] at h1
  omega

end LargeTrees.Rows

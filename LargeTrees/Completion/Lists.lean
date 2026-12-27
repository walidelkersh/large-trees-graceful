import LargeTrees.Completion.Reduction
import LargeTrees.Completion.Templates
import LargeTrees.Completion.Traffic

/-! D.3 §§2–5. Local inputs for the completion argument.
Families consist of actual rows with the recorded unused slots.
For a pivot it is enough that one pair of halves be disjoint. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def Family (U : Finset (Slot n)) (k l : ℕ) (s t : Slot n)
    (R : Row n → Row n → Prop) (a : ℝ) :=
  ∃ (I : Type) (A : Finset I) (x y : I → Row n), a ≤ A.card ∧
    Set.InjOn x A ∧ Set.InjOn y A ∧
    ∀ i ∈ A, R (x i) (y i) ∧ ∃ B, Patch U k l s t (x i) (y i) B

def leg (f g : Tag n) (s u : Slot n) (x y : Row n) :=
  f x = s ∧ g x = u ∧ f y = u ∧ g y = s

def pairTag : Tag n := fun z => pair z.1

def PairLists (U : Finset (Slot n)) (c : ℝ) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = 2 → s ≠ t →
    Family U 2 2 s t (fun x y => pairTag x = s ∧ pairTag y = t) (c*(n:ℝ)^6)

def HalfLists (U : Finset (Slot n)) (k l : ℕ) (f g : Tag n) (c : ℝ) :=
  ∀ s ∈ U, ∀ t ∈ U, part s = part t → grade (part s) = k → s ≠ t →
    (∃ D, TwoPatches U k l s t D) ∧
    ∃ R : Finset (Slot n), c*n ≤ R.card ∧ ∀ u ∈ R,
      Family U k l s u (leg f g s u) (c*(n:ℝ)^5) ∧
      Family U k l t u (leg f g t u) (c*(n:ℝ)^5)

structure Lists (U : Finset (Slot n)) (m : Mode) (c : ℝ) : Prop where
  types : DenseTypes U m c
  labels : ∃ f g, HalfLists U 0 0 f g c
  lengths : ∃ f g, HalfLists U 1 1 f g c
  pairs : PairLists U c

def priceCost (c : ℝ) := 1/c + 2/(c*c)
def tolerance (c : ℝ) := min (1/2) (1/repairCost c (priceCost c))

variable {U V : Finset (Slot n)} {m : Mode} {k l : ℕ} {s t : Slot n}
  {a c C β : ℝ} {R : Row n → Row n → Prop} {Z Y : Finset (Row n)} {f g : Tag n}

theorem Family.one (h : Family U k l s t R a) (ha : 0 < a) : ∃ B, OnePatch U k l s t B := by
  obtain ⟨I,A,x,y,hn,_,_,h⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp (ha.trans_le hn))
  obtain ⟨B,hB⟩ := (h i hi).2
  exact ⟨B,_,_,hB⟩

theorem Family.compare (h : Family U k l s t R a)
    (hf : ∀ x ∈ paths U, ∀ y ∈ paths U, R x y → x ∈ Z ∧ y ∈ Y) :
    CompareRows U k s t Z Y a := by
  obtain ⟨I,A,x,y,hn,hx,hy,h⟩ := h
  refine ⟨I,A,x,y,hn,hx,hy,?_⟩
  intro i hi
  obtain ⟨hr,B,hB⟩ := h i hi
  obtain ⟨hz,hz'⟩ := hf _ hB.legal.1 _ hB.legal.2 hr
  exact ⟨hz,hz',fun _ hp => hB.prices hp⟩

theorem Family.via (h : Family U k l s t (leg f g s t) a) : Via U k s t f g a := by
  apply h.compare
  rintro x hx y hy ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩,h₂⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,h₄⟩,h₃⟩⟩

theorem PairLists.direct (h : PairLists U c) : DirectRich U 2 pairTag c := by
  intro s hs t ht he hk hn
  apply (h s hs t ht he hk hn).compare
  rintro x hx y hy ⟨h₁,h₂⟩
  exact ⟨mem_filter.mpr ⟨hx,h₁⟩,mem_filter.mpr ⟨hy,h₂⟩⟩

theorem HalfLists.pivots (h : HalfLists U k l f g c) : PivotRich U k f g c := by
  intro s hs t ht he hk hn
  obtain ⟨R,hr,hR⟩ := (h s hs t ht he hk hn).2
  exact ⟨R,hr,fun u hu => ⟨(hR u hu).1.via,(hR u hu).2.via⟩⟩

theorem Lists.templates (h : Lists U m c) (hn : 0 < n) (hc : 0 < c) : Templates U := by
  obtain ⟨_,_,hl⟩ := h.labels
  obtain ⟨_,_,hd⟩ := h.lengths
  exact ⟨fun s hs t ht he hk hne => (hl s hs t ht he hk hne).1,
    fun s hs t ht he hk hne => (hd s hs t ht he hk hne).1,
    fun s hs t ht he hk hne => (h.pairs s hs t ht he hk hne).one (by positivity)⟩

theorem priceCost_nonneg (hc : 0 < c) : 0 ≤ priceCost c := by unfold priceCost; positivity

theorem tolerance_pos (hc : 0 < c) : 0 < tolerance c := by
  have := repairCost_pos hc (priceCost_nonneg hc)
  exact lt_min (by norm_num) (by positivity)

theorem Lists.control (h : Lists U m c) (hc : 0 < c) : ∀ j, j < 3 → Control U j (priceCost c) := by
  obtain ⟨_,_,hl⟩ := h.labels
  obtain ⟨_,_,hd⟩ := h.lengths
  intro j hj
  interval_cases j
  · exact (hl.pivots.control hc).mono (le_add_of_nonneg_left (by positivity))
  · exact (hd.pivots.control hc).mono (le_add_of_nonneg_left (by positivity))
  exact (h.pairs.direct.control hc).mono (le_add_of_nonneg_right (by positivity))

theorem After.stock_matching (h : After U k (fun V => Lists V m c ∧ Start V (tolerance c) C))
    (hs : Supported m (profile U)) (hu : U.card ≤ 3*n) (hp : Separated U)
    (hn : 0 < n) (hc : 0 < c) : Stock U m k ∧ UniformMatching U k C := by
  have hl : After U k (fun V => Lists V m c) := h.mono fun _ _ hh => hh.1
  have hw : After U k (fun V => Start V (tolerance c) C) := h.mono fun _ _ hh => hh.2
  have ht : After U k Templates := hl.mono fun _ _ hh => hh.templates hn hc
  have he : tolerance c < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨⟨fun s hs' => hw.through he hs',
    (hl.mono (fun _ _ hh => hh.types)).typed hn hc,ht.exchange⟩,?_⟩
  apply After.matching (c:=c) (δ:=tolerance c) _ hs hu hn hc hp
    (priceCost_nonneg hc) (min_le_right _ _)
  exact h.mono fun _ _ hh => ⟨hh.1.types,hh.1.control hc,hh.2⟩

theorem core_of_lists (hv : V ⊆ U) (ht : Tiled (bag V)) (hs : Supported m (profile (U \ V)))
    (hu : U.card ≤ 3*n) (hp : Separated U) (hn : 0 < n) (hc : 0 < c)
    (h : After (U \ V) (cut β n) (fun W => Lists W m c ∧ Start W (tolerance c) C)) :
    Core U β C := by
  refine ⟨V,hv,ht,m,hs,?_⟩
  exact h.stock_matching hs ((card_le_card sdiff_subset).trans hu)
    (hp.mono sdiff_subset) hn hc

end LargeTrees.Completion

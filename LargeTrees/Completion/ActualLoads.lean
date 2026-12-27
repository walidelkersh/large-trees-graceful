import LargeTrees.Completion.Slices

/-! D.3 §2, relate the unrestricted sum to Dumas's
Graceful/Incidence.load on the legal row family. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Rounding

def poolSlots (ω : Colouring n) (A : Finset (Pair n)) :=
  resources A (initP ω) (initD ω)

def totalLoad (q : ℝ) (ω : Colouring n) (A : Finset (Pair n)) (s : Slot n) :=
  ∑ p ∈ A, ∑ x ∈ Omega n, realized q ω p x * pathBag p x s

variable {p : Pair n} {x : Inside n} {q : ℝ} {ω : Colouring n}
  {A : Finset (Pair n)} {U : Finset (Slot n)}

theorem IsPairing.ends (ha : IsPairing (initE ω) A) (h : p ∈ A) : AtEnds ω p := ha.mem h

theorem pool_path (p : Pair n) (x : Inside n) :
    (p,x) ∈ paths (poolSlots ω A) ↔ p ∈ A ∧ (∀ i, x i ∈ initP ω) ∧
      (∀ e, edge p x e ∈ initD ω) ∧ Injective (site p x) := by
  rw [paths,mem_filter,entry_inj]
  cases p
  simp [face,image_subset_iff,entry,num,poolSlots,resources,Sum.forall,and_assoc]

theorem pool_path_spec (h : (p,x) ∈ paths (poolSlots ω A)) :
    x ∈ Omega n ∧ Clean p x ∧ ∀ i ∈ allSites p x, ω i = 1 := by
  obtain ⟨_,hp,hd,hi⟩ := (pool_path _ _).mp h
  have hl (i) := (mem_filter.mp (mem_filter.mp (hd i)).1).2
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,⟨hi,fun i => (hl i).1⟩,?_⟩
  · intro i
    rw [← inner_edge p]
    exact (hl _).2
  intro i hh
  obtain ⟨r,_,rfl⟩ := mem_image.mp hh
  cases r with
  | inl j => exact (mem_filter.mp (hp j)).2
  | inr e => exact (mem_filter.mp (hd e)).2

theorem realized_on_path (h : (p,x) ∈ paths (poolSlots ω A)) (q : ℝ) :
    realized q ω p x = initialWeight q (p,x) := by
  obtain ⟨_,hc,he⟩ := pool_path_spec h
  simp only [realized,hc,if_true,sampleWeight_eq,RandomTree.Colour.hit,if_pos he,mul_one,
    initialWeight]

theorem realized_off_path (hp : p ∈ A) (hc : Central p) (hx : x ∈ Omega n)
    (h : (p,x) ∉ paths (poolSlots ω A)) (q : ℝ) : realized q ω p x = 0 := by
  rw [realized,sampleWeight_eq,RandomTree.Colour.hit]
  split
  next hi =>
    split
    next hh =>
      exfalso
      apply h
      rw [pool_path]
      have hm (r) := hh (site p x r) (mem_image_of_mem _ (mem_univ r))
      refine ⟨hp,fun i => mem_filter.mpr ⟨mem_univ _,hm (.inl i)⟩,?_,hi.1⟩
      intro i
      exact mem_filter.mpr ⟨site_admissible hc hx hi (.inr i) rfl,hm (.inr i)⟩
    simp
  rfl

theorem inc_bag (z : PathIn U) (s : ↥U) : inc (block U) s z = (pathBag z.val.1 z.val.2 s.val : ℝ) := by
  rw [← face_bag z.val (legal z).2,bag_apply]
  simp [inc,block,within]

theorem load_paths (q : ℝ) (s : ↥U) :
    load (block U) (fun z => initialWeight q z.val) s =
      ∑ z ∈ paths U, initialWeight q z * pathBag z.1 z.2 s.val := by
  simp only [load,inc_bag]
  exact sum_attach (paths U) (fun z => initialWeight q z * pathBag z.1 z.2 s.val)

theorem load_eq_total (ha : IsPairing (initE ω) A) (q : ℝ) (s : ↥(poolSlots ω A)) :
    load (block (poolSlots ω A)) (fun z => initialWeight q z.val) s =
      totalLoad q ω A s.val := by
  rw [load_paths,totalLoad,← sum_product A (Omega n) (fun z : Row n =>
    realized q ω z.1 z.2 * pathBag z.1 z.2 s.val)]
  have hs : paths (poolSlots ω A) ⊆ A ×ˢ Omega n := by
    rintro ⟨p,x⟩ h
    exact mem_product.mpr ⟨((pool_path _ _).mp h).1,(pool_path_spec h).1⟩
  refine Eq.trans ?_ (sum_subset hs (f:=fun z : Row n =>
    realized q ω z.1 z.2 * pathBag z.1 z.2 s.val) ?_)
  · apply sum_congr rfl
    rintro ⟨p,x⟩ h
    simp only [realized_on_path h]
  rintro ⟨p,x⟩ h he
  obtain ⟨hp,hx⟩ := mem_product.mp h
  dsimp only
  rw [realized_off_path hp (ha.ends hp).central hx he,zero_mul]

end LargeTrees.Completion

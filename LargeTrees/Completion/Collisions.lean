import LargeTrees.Completion.RankCases

/-! D.3 §2. With no pin, one prescribed interior label, or one
positive internal length, the loss is at most 564 n^(b-1) tuples.
No endpoint exclusions are needed on the unpinned interior labels.
The tagged sites extend Graceful/Pairs.index. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def site (p : Pair n) (x : Inside n) : Pin → Draw n
  | .inl i => (false,x i)
  | .inr e => (true,edge p x e)

def Clean (p : Pair n) (x : Inside n) :=
  Injective (site p x) ∧ ∀ i, 0 < (edge p x i).val

abbrev Fault := (Fin 6 × Fin 6) ⊕ Fin 7 ⊕ (Fin 7 × Fin 7 × Bool)

def fault (p : Pair n) (x : Inside n) : Fault → Prop
  | .inl (i,j) => i ≠ j ∧ onRow p x (coincide i j) = 0
  | .inr (.inl i) => onRow p x (step i) = 0
  | .inr (.inr (i,j,b)) => i ≠ j ∧ onRow p x (equalSteps i j b) = 0

variable {p : Pair n} {x : Inside n} {a : Fin n} {f : Focus}
  {S : Finset (Inside n)}

theorem site_number (p : Pair n) (x : Inside n) (r : Pin) : (site p x r).2 = pinNumber p x r := by cases r <;> rfl

theorem site_inj (p : Pair n) (x : Inside n) :
    Injective (site p x) ↔ Injective x ∧ Injective (edge p x) := by
  constructor
  · intro h
    exact ⟨fun i j he => Sum.inl.inj (h (a₁:=.inl i) (a₂:=.inl j) (by simp [site,he])),
      fun i j he => Sum.inr.inj (h (a₁:=.inr i) (a₂:=.inr j) (by simp [site,he]))⟩
  rintro ⟨hx,hd⟩ (i|i) (j|j) he <;> simp [site] at he ⊢
  · exact hx he
  exact hd he

theorem entry_inj (p : Pair n) (x : Inside n) :
    Injective (entry (p,x)) ↔ Injective (site p x) := by
  rw [site_inj]
  refine ⟨fun h => ⟨positions_injective _ h,edges_injective _ h⟩,?_⟩
  rintro ⟨hx,hd⟩ (_|i|i) (_|j|j) he <;> simp [entry,num] at he ⊢
  · exact hx he
  exact hd he

theorem find_fault (h : ¬ Clean p x) : ∃ j, fault p x j := by
  unfold Clean at h
  rw [site_inj] at h
  by_cases hp : Injective x
  · by_cases hd : Injective (edge p x)
    · have hh : ¬ ∀ i, 0 < (edge p x i).val := fun he => h ⟨⟨hp,hd⟩,he⟩
      push_neg at hh
      obtain ⟨i,hi⟩ := hh
      refine ⟨.inr (.inl i),?_⟩
      have hm := on_form p x (.inr i)
      change (onRow p x (step i)).natAbs = (edge p x i).val at hm
      change onRow p x (step i) = 0
      omega
    unfold Injective at hd
    push_neg at hd
    obtain ⟨i,j,he,hne⟩ := hd
    have hm (k : Fin 7) : (onRow p x (step k)).natAbs = (edge p x k).val :=
      on_form p x (.inr k)
    have hh := (hm i).trans ((congrArg Fin.val he).trans (hm j).symm)
    rcases Int.natAbs_eq_natAbs_iff.mp hh with heq|heq
    · exact ⟨.inr (.inr (i,j,true)),hne,by simp [equalSteps,on_sub,heq]⟩
    exact ⟨.inr (.inr (i,j,false)),hne,by simp [equalSteps,on_add,heq]⟩
  unfold Injective at hp
  push_neg at hp
  obtain ⟨i,j,he,hne⟩ := hp
  exact ⟨.inl (i,j),hne,by simp [coincide,on_sub,on_point,coord,vertices_inside,he]⟩

theorem fault_bound (ha : sane p a f) (hw : ∀ x ∈ S, window f a x) (j : Fault)
    (hf : ∀ x ∈ S, fault p x j) : S.card ≤ 4*n^(dim f-1) := by
  by_cases he : S = ∅
  · simp [he]
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr he
  rcases j with ⟨i,j⟩ | i | ⟨i,j,b⟩
  · exact collision_bound p (rank_labels f i j (hf y hy).1) ha
      (fun x hx => ⟨hw _ hx,(hf x hx).2⟩)
  · exact collision_bound p (rank_zero f i) ha fun x hx => ⟨hw _ hx,hf x hx⟩
  exact collision_bound p (rank_lengths f i j b (hf y hy).1) ha
    (fun x hx => ⟨hw _ hx,(hf x hx).2⟩)

theorem dirty_bound (ha : sane p a f) (hw : ∀ x ∈ S, window f a x)
    (hf : ∀ x ∈ S, ¬ Clean p x) : S.card ≤ 564*n^(dim f-1) := by
  let G := fun j => S.filter fun x => fault p x j
  have hs : S ⊆ univ.biUnion G := by
    intro x hx
    obtain ⟨j,hj⟩ := find_fault (hf x hx)
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
  have hg (j) : (G j).card ≤ 4*n^(dim f-1) :=
    fault_bound ha (fun x hx => hw _ (mem_filter.mp hx).1) j (fun _ hx => (mem_filter.mp hx).2)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ (fun j => (G j).card) _ fun j _ => hg j).trans
  rw [smul_eq_mul,card_univ,show Fintype.card Fault = 141 by rfl]
  exact le_of_eq (by ring)

theorem clean_loss (ha : sane p a f) (hw : ∀ x ∈ S, window f a x) :
    S.card ≤ (S.filter (Clean p)).card + 564*n^(dim f-1) := by
  refine (card_le_card_sdiff_add_card (t:=S.filter (Clean p))).trans ?_
  rw [add_comm]
  apply Nat.add_le_add_left
  apply dirty_bound ha (fun x hx => hw _ (mem_sdiff.mp hx).1)
  intro x hx hc
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hc⟩)

theorem site_bound (p : Pair n) (hw : ∀ x ∈ S, window f a x)
    (i : Draw n) (hf : ∀ x ∈ S, i ∈ ((forced f)ᶜ).image (site p x)) :
    S.card ≤ 52*n^(dim f-1) := by
  let G := fun r => S.filter fun x => r ∉ forced f ∧ site p x r = i
  have hs : S ⊆ univ.biUnion G := by
    intro x hx
    obtain ⟨r,hr,he⟩ := mem_image.mp (hf x hx)
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨hx,mem_compl.mp hr,he⟩⟩
  have hg (r) : (G r).card ≤ 4*n^(dim f-1) := by
    by_cases h : r ∈ forced f
    · simp [G,h]
    apply test_bound (a:=a) (b:=i.2.val) p (free_form f r h)
    intro x hx
    obtain ⟨hx,_,he⟩ := mem_filter.mp hx
    exact ⟨hw _ hx,by rw [← site_number,he]⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ (fun j => (G j).card) _ fun j _ => hg j).trans
  rw [smul_eq_mul,card_univ,show Fintype.card Pin = 13 by rfl]
  exact le_of_eq (by ring)

end LargeTrees.Completion

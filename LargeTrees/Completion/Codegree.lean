import LargeTrees.Completion.Pins

/-! D.3 §2. Counts for arbitrary prescribed pairs with separated endpoints.
The codes remember one endpoint, free labels, and at most two signs.
The bounds include rows with repetitions. Adapted from Dumas,
Graceful/Pairs.pair_bound and Graceful/PathFamily.block_pair. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}

def over (U : Finset (Slot n)) (S : Finset (Row n)) :=
  ∀ z ∈ S, pair z.1 ∈ U
def pins (S : Finset (Row n)) (r : Pin) (a : Slot n) :=
  ∀ z ∈ S, num z r = a
def fixedAt (S : Finset (Row n)) (r : Role) (a : Slot n) :=
  ∀ z ∈ S, entry z r = a

variable {U : Finset (Slot n)} {S : Finset (Row n)} {r s : Pin} {a b : Slot n}

theorem card_code {α β : Type} [Fintype β] {X : Finset α} (f : α → β) (hf : Set.InjOn f ↑X) :
    X.card ≤ Fintype.card β := by
  simpa only [card_univ] using card_le_card_of_injOn f (fun _ _ => mem_univ _) hf

theorem over.mono {V : Finset (Row n)} (h : over U S) (hv : V ⊆ S) : over U V := fun z hz => h z (hv hz)

theorem fixed_pair_pin (hr : pins S r a) (hp : ∀ z ∈ S, ∀ w ∈ S, z.1 = w.1) :
    S.card ≤ 2*n^5 := by
  obtain ⟨i,hi⟩ := feeds_some r
  let f := fun z : Row n => (orientation z r,dropAt i z.2)
  have hf : Set.InjOn f ↑S := by
    intro z hz w hw he
    obtain ⟨ho,hx⟩ := Prod.mk.inj he
    exact decode_single (hp _ hz _ hw) ((hr _ hz).trans (hr _ hw).symm) ho hi hx
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    card_code f hf

theorem one_pin (hu : Separated U) (h : over U S) (hr : pins S r a) :
    S.card ≤ 2*n^6 := by
  obtain ⟨i,hi⟩ := feeds_some r
  let f := fun z : Row n => (z.1.1,orientation z r,dropAt i z.2)
  have hf : Set.InjOn f ↑S := by
    intro z hz w hw he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨ho,hx⟩ := Prod.mk.inj hb
    exact decode_single (hu _ (h z hz) _ (h w hw) (Or.inl ha))
      ((hr _ hz).trans (hr _ hw).symm) ho hi hx
  apply (card_code f hf).trans
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem skew_pins (hu : Separated U) (h : over U S) (hr : pins S r a)
    (hs : pins S s b) (hd : Skew r s) : S.card ≤ 4*n^5 := by
  obtain ⟨i,hi⟩ := feeds_some r
  obtain ⟨j,hj,hx⟩ := hd
  have hne : i ≠ j := by rintro rfl; simp [hi] at hx
  let T := ({i,j} : Finset (Fin 6))ᶜ
  have hc : T.card = 4 := by unfold T; rw [card_compl,card_pair hne]; rfl
  let f := fun z : Row n => (z.1.1,orientation z r,orientation z s,fun k : ↥T => z.2 k.val)
  have hf : Set.InjOn f ↑S := by
    intro z hz w hw he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨o₁,ho⟩ := Prod.mk.inj hb
    obtain ⟨o₂,hk⟩ := Prod.mk.inj ho
    apply decode_skew (hu _ (h z hz) _ (h w hw) (Or.inl ha))
      ((hr _ hz).trans (hr _ hw).symm) ((hs _ hz).trans (hs _ hw).symm) o₁ o₂ hi hj hx
    intro l hli hlj
    exact congrFun hk ⟨l,by simp [T,hli,hlj]⟩
  apply (card_code f hf).trans
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,hc]
  exact le_of_eq (by ring)

theorem boundary_pins (hu : Separated U) (h : over U S) (hr : pins S r a)
    (hs : pins S s b) (hd : Boundary r s) : S.card ≤ 4*n^5 := by
  obtain ⟨i,hi⟩ := feeds_some r
  let f := fun z : Row n => (orientation z r,orientation z s,dropAt i z.2)
  have hf : Set.InjOn f ↑S := by
    intro z hz w hw he
    obtain ⟨o₁,hb⟩ := Prod.mk.inj he
    obtain ⟨o₂,hx⟩ := Prod.mk.inj hb
    have h₁ := (hr _ hz).trans (hr _ hw).symm
    have h₂ := (hs _ hz).trans (hs _ hw).symm
    have hp := recover_boundary hd hu (h _ hz) (h _ hw) h₁ h₂ o₂
    exact decode_single hp h₁ o₁ hi hx
  apply (card_code f hf).trans
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem two_pins (hu : Separated U) (h : over U S) (hr : pins S r a)
    (hs : pins S s b) (hne : a ≠ b) : S.card ≤ 4*n^5 := by
  by_cases hS : S.Nonempty
  · obtain ⟨z,hz⟩ := hS
    have hne' : r ≠ s := by
      rintro rfl
      exact hne ((hr _ hz).symm.trans (hs _ hz))
    rcases two_pin_cases r s hne' with hd|hd|hd|hd
    · exact skew_pins hu h hr hs hd
    · exact skew_pins hu h hs hr hd
    · exact boundary_pins hu h hr hs hd
    exact boundary_pins hu h hs hr hd
  simp [not_nonempty_iff_eq_empty.mp hS]

theorem one_role (hu : Separated U) (h : over U S) {u : Role} (ha : fixedAt S u a) :
    S.card ≤ 2*n^6 := by
  cases u with
  | inl u =>
    have hi : Set.InjOn (Prod.snd : Row n → Inside n) ↑S := by
      intro z hz w hw he
      exact Prod.ext (pair.inj ((ha _ hz).trans (ha _ hw).symm)) he
    apply (card_code _ hi).trans
    simp only [Inside,Fintype.card_fun,Fintype.card_fin]
    omega
  | inr r => exact one_pin hu h (r:=r) ha

theorem two_roles (hu : Separated U) (h : over U S) {u v : Role} (ha : fixedAt S u a)
    (hb : fixedAt S v b) (hne : a ≠ b) : S.card ≤ 4*n^5 := by
  rcases u with u|r <;> rcases v with v|s
  · have hS : ¬S.Nonempty := by
      rintro ⟨z,hz⟩
      exact hne ((ha _ hz).symm.trans (hb _ hz))
    simp [not_nonempty_iff_eq_empty.mp hS]
  · have hc := fixed_pair_pin (r:=s) hb (fun _ hz _ hw =>
      pair.inj ((ha _ hz).trans (ha _ hw).symm))
    omega
  · have hc := fixed_pair_pin (r:=r) ha (fun _ hz _ hw =>
      pair.inj ((hb _ hz).trans (hb _ hw).symm))
    omega
  exact two_pins hu h (r:=r) (s:=s) ha hb hne

theorem through_bound (hu : Separated U) (h : over U S) (ha : ∀ z ∈ S, a ∈ face z) :
    S.card ≤ 28*n^6 := by
  let G := fun r => S.filter fun z => entry z r = a
  have hs : S ⊆ univ.biUnion G := by
    intro z hz
    obtain ⟨i,hi,he⟩ := mem_image.mp (ha z hz)
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hz,he⟩⟩
  have hc (i) : (G i).card ≤ 2*n^6 :=
    one_role hu (h.mono (filter_subset _ _)) (u:=i) (a:=a) (fun _ hz => (mem_filter.mp hz).2)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul univ (fun i => (G i).card) _ fun i _ => hc i).trans
  rw [card_univ,role_card,smul_eq_mul]; exact le_of_eq (by ring)

theorem codegree_bound (hu : Separated U) (h : over U S) (ha : ∀ z ∈ S, a ∈ face z)
    (hb : ∀ z ∈ S, b ∈ face z) (hne : a ≠ b) : S.card ≤ 784*n^5 := by
  let G := fun i : Role × Role => S.filter fun z => entry z i.1 = a ∧ entry z i.2 = b
  have hs : S ⊆ univ.biUnion G := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_image.mp (ha z hz)
    obtain ⟨j,_,hj⟩ := mem_image.mp (hb z hz)
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hz,hi,hj⟩⟩
  have hc (i : Role × Role) : (G i).card ≤ 4*n^5 :=
    two_roles hu (h.mono (filter_subset _ _)) (u:=i.1) (v:=i.2)
      (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2) hne
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul univ (fun i => (G i).card) _ fun i _ => hc i).trans
  rw [card_univ,Fintype.card_prod,role_card,smul_eq_mul]; exact le_of_eq (by ring)

theorem block_pair (hu : Separated U) (i j : ↥U) (hne : i ≠ j) :
    (univ.filter (fun z : PathIn U => i ∈ block U z ∧ j ∈ block U z)).card ≤ 784*n^5 := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  apply codegree_bound (a:=i.val) (b:=j.val) hu _ _ _ (fun h => hne (Subtype.ext h))
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact pair_mem w
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (mem_filter.mp hw).2.1).2
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp (mem_filter.mp hw).2.2).2

end LargeTrees.Completion

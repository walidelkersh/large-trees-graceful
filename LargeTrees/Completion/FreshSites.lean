import LargeTrees.Completion.ActualLoads
import LargeTrees.Completion.LineTests

/-! D.3 §3. A deterministic loss of at most 64 + 16·65 parameter
values covers a partial inventory, the zero distance and exceptional
indices. This is a bounded union count as in Graceful/PathFamily.lean. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def drawSlot : Draw n → Slot n
  | (false,x) => pos x
  | (true,d) => diff d

def drawOf : Slot n → Draw n
  | pair p => (false,p.1)
  | pos x => (false,x)
  | diff d => (true,d)

def FreeAt (U : Finset (Slot n)) (H : Bag n) (s : Slot n) := s ∈ U ∧ H s = 0

def InRange (i : Draw n) := i.1 = true → 5*i.2.val ≤ 4*n

def Filled (L : Scan n) (ω : Colouring n) (a : ℝ) :=
  ∀ (A : Finset (Pair n)) (H : Bag n) (E : Finset (Fin n)), H ≤ bag (poolSlots ω A) →
    amount H ≤ 64 → E.card ≤ 64 →
    Many (a*n) (fun x => x ∈ L.base ∧ x ∉ E ∧
      ∀ i ∈ L.asks x, InRange i → FreeAt (poolSlots ω A) H (drawSlot i))

variable {H : Bag n} {X : Finset (Slot n)} {q a C : ℝ} {L : Scan n}
  {ω : Colouring n} {A : Finset (Pair n)} {i : Draw n}

theorem drawOf_slot (i : Draw n) : drawOf (drawSlot i) = i := by rcases i with ⟨_|_,x⟩ <;> rfl

theorem drawSlot_mem (h : admissible i) (hω : ω i = 1) : drawSlot i ∈ poolSlots ω A := by
  rcases i with ⟨_|_,x⟩
  · simp [drawSlot,poolSlots,resources,initP,hω]
  simp [drawSlot,poolSlots,resources,initD,hω,h rfl]

theorem admissible_of_nonzero (z : Fin n) (hz : z.val = 0) (hne : i ≠ (true,z)) (hi : InRange i) :
    admissible i := by
  intro h
  refine mem_filter.mpr ⟨mem_univ _,?_,hi h⟩
  by_contra! hh
  exact hne (Prod.ext h (Fin.ext (by change i.2.val = z.val; omega)))

theorem Wide.filled (hw : Wide L) (h : Plenty L ω a) (hn : 0 < n) (hb : 1104 ≤ a*n) : Filled L ω a := by
  intro A H E hH hsz he
  obtain ⟨X,_,rfl⟩ := extract_bag hH
  rw [amount_bag] at hsz
  let z : Fin n := ⟨0,hn⟩
  let B := insert (true,z) (X.image drawOf)
  have hB : B.card ≤ 65 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hsz) 1)
  let F := fun i => L.base.filter (fun x => i ∈ L.asks x)
  have hF : (B.biUnion F).card ≤ 65*16 :=
    (card_biUnion_le_card_mul B F 16 (fun i _ => hw.cost i)).trans
      (Nat.mul_le_mul_right 16 hB)
  have he' : ((E ∪ B.biUnion F).card:ℝ) ≤ 1104 := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add he hF)
  unfold Plenty at h
  apply (h.avoid (E ∪ B.biUnion F) (b:=a*n) (by linarith)).mono
  rintro x ⟨⟨hx,hp⟩,hbad⟩
  refine ⟨hx,fun hm => hbad (mem_union_left _ hm),?_⟩
  intro i hi hr
  have hi' : i ∉ B := fun hm => hbad (mem_union_right _
    (mem_biUnion.mpr ⟨i,hm,mem_filter.mpr ⟨hx,hi⟩⟩))
  have had := admissible_of_nonzero z rfl (fun heq => hi' (mem_insert.mpr (Or.inl heq))) hr
  refine ⟨drawSlot_mem had (hp i hi had),?_⟩
  have ho : drawSlot i ∉ X := fun hmem => hi' (mem_insert.mpr
    (Or.inr (mem_image.mpr ⟨drawSlot i,hmem,drawOf_slot _⟩)))
  simp [bag_apply,ho]

theorem secure_filled {I : ℕ → Type} [∀ n, Fintype (I n)]
    (F : ∀ n, I n → Scan n) (d : ℕ) (hq : 0 < q) (hq' : q < 1/10000)
    (ha : 0 < a) (ha' : a ≤ lineRate q)
    (hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ C*(n:ℝ)^d) :
    Secure q (fun n ω => ∀ i, Wide (F n i) → Filled (F n i) ω a) := by
  have hh : ∀ᶠ n : ℕ in atTop, 1104 ≤ a*n :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha).eventually
      (eventually_ge_atTop _)
  apply (secure_lines F d hq hq' ha' hs).mono
  filter_upwards [eventually_ge_atTop 1,hh] with n hn hn'
  exact fun _ h i hw => hw.filled (h i hw) hn hn'

end LargeTrees.Completion

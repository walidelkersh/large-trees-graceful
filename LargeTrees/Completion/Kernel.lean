import LargeTrees.Completion.Reversal

/-! D.3 §2, two-site end tests. Each test is indexed by either a
label or a length. The two queried sites are distinct. Each draw
occurs in at most four summands. Compare Graceful/Ends.ends_exposure. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Colour Filter

def boundaryIndex (p : Pair n) (b : Bool) : Fin n :=
  if b then gap p.1 p.2 else p.2
def partner (t : Draw n) (p : Pair n) : Draw n := (!t.1,boundaryIndex p (!t.1))
def endSite (p : Pair n) : Draw n := (false,p.1)
def links (t : Draw n) : Finset (Pair n) :=
  (centralSet n ×ˢ univ).filter fun p => p.1 ≠ p.2 ∧ boundaryIndex p t.1 = t.2

def kernelTest (q : ℝ) (t : Draw n) : Survey n (Pair n) where
  slots p := {endSite p,partner t p}
  want p i := if i = endSite p then 0 else 1
  weight p := if p ∈ links t then boundaryMass p.2 * invMass q (partner t p) else 0

def Kernels (q ε : ℝ) : Event := fun _ ω =>
  ∀ t, |score (kernelTest q t) ω - forecast (poolLaw q) (kernelTest q t)| ≤ ε

variable {p : Pair n} {t : Draw n} {q ε : ℝ} {ω : Colouring n}

theorem links_spec (h : p ∈ links t) : p.1 ∈ centralSet n ∧ p.1 ≠ p.2 ∧ boundaryIndex p t.1 = t.2 := ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem link_ne (h : p ∈ links t) : endSite p ≠ partner t p := by
  intro he
  have hne := (links_spec h).2.1
  rcases t with ⟨_|_,k⟩ <;> simp [endSite,partner,boundaryIndex,hne] at he

theorem partner_admissible (h : p ∈ links t) : admissible (partner t p) := by
  obtain ⟨hc,hn,_⟩ := links_spec h
  rcases t with ⟨_|_,k⟩
  · intro _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,central_distance hc p.2⟩
    change 0 < (gap p.1 p.2).val
    simp only [gap,RandomTree.Placement.length,RandomTree.distLabel]
    omega
  simp [partner,admissible]

theorem end_fibre (t i : Draw n) :
    ((links t).filter fun p => i = endSite p).card ≤ 2 := by
  let s := fun p : Pair n => decide (p.1 ≤ p.2)
  refine (card_code s ?_).trans (by decide)
  intro x hx y hy hs
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  have h₁ : x.1 = y.1 := congrArg Prod.snd (hi.symm.trans hj)
  have h₂ := (links_spec hx).2.2.trans (links_spec hy).2.2.symm
  refine Prod.ext h₁ ?_
  cases ht : t.1 with
  | false => rw [ht] at h₂; exact h₂
  | true =>
    rw [ht] at h₂
    have hr := RandomTree.Placement.oriented (show gap x.1 x.2 = gap y.1 y.2 from h₂) hs
    exact Fin.ext (by omega)

theorem partner_fibre (t i : Draw n) :
    ((links t).filter fun p => i = partner t p).card ≤ 2 := by
  let s := fun p : Pair n => decide (p.1 ≤ p.2)
  refine (card_code s ?_).trans (by decide)
  intro x hx y hy hs
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  have h₁ : boundaryIndex x (!t.1) = boundaryIndex y (!t.1) :=
    congrArg Prod.snd (hi.symm.trans hj)
  have h₂ := (links_spec hx).2.2.trans (links_spec hy).2.2.symm
  have hh : x.2 = y.2 ∧ gap x.1 x.2 = gap y.1 y.2 := by
    cases ht : t.1 <;> rw [ht] at h₁ h₂
    · exact ⟨h₂,h₁⟩
    exact ⟨h₁,h₂⟩
  have hr := RandomTree.Placement.oriented hh.2 hs
  exact Prod.ext (Fin.ext (by omega)) hh.1

theorem link_fibre (t i : Draw n) :
    ((links t).filter fun p => i ∈ ({endSite p,partner t p} : Finset (Draw n))).card ≤ 4 := by
  have hs : ((links t).filter fun p => i ∈ ({endSite p,partner t p} : Finset (Draw n))) ⊆
      ((links t).filter fun p => i = endSite p) ∪
      ((links t).filter fun p => i = partner t p) := by
    intro p hp
    simp at hp ⊢
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (end_fibre _ _) (partner_fibre _ _)))

theorem kernel_weak (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (t : Draw n) : WeakInfluence (kernelTest q t) (512*cap q) := by
  intro i
  let F := (links t).filter fun p => i ∈ ({endSite p,partner t p} : Finset (Draw n))
  have he : exposure (kernelTest q t) i =
      ∑ p ∈ F, |boundaryMass p.2 * invMass q (partner t p)| := by
    unfold F
    rw [sum_filter]
    conv_rhs => rw [← filter_univ_mem (links t),sum_filter]
    apply sum_congr rfl
    intro p _
    simp only [kernelTest]
    split_ifs <;> simp
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := cap_pos hq
  have hh (p) (hp : p ∈ F) :
      |boundaryMass p.2 * invMass q (partner t p)| ≤ 128/n*cap q := by
    obtain ⟨ha,hb⟩ := prior_label_bounds hn 0 p.2
    obtain ⟨hd,he⟩ := invMass_bounds hn hq hq' (partner_admissible (mem_filter.mp hp).1)
    have hd' := zero_le_one.trans hd
    rw [boundaryMass,abs_of_nonneg (mul_nonneg ha hd')]
    exact mul_le_mul ((le_div_iff₀' hn').mpr hb) he hd' (by positivity)
  rw [he]
  refine (sum_le_card_nsmul F _ _ hh).trans ?_
  rw [nsmul_eq_mul]
  have hf : (F.card:ℝ) ≤ 4 := by exact_mod_cast link_fibre t i
  apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
  exact le_of_eq (by ring)

theorem secure_kernels (hq : 0 < q) (hq' : q < 1/10000) (he : 0 < ε) : Secure q (Kernels q ε) := by
  have hc := cap_pos hq
  apply secure_surveys (I:=Draw) q (fun _ => kernelTest q) 1
    (by positivity : 0 < 512*cap q) he (C:=2)
  · filter_upwards with n
    simp [Draw,RandomTree.Placement.Draw]
  filter_upwards [eventually_ge_atTop 20] with n hn
  exact kernel_weak hn hq hq'

end LargeTrees.Completion

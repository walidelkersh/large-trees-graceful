import LargeTrees.Completion.Collisions
import LargeTrees.Completion.Queries

/-! D.3 §2. Unpinned and singly pinned tests. The endpoints are
deterministic parameters. At a boundary label we omit its adjacent
length as well. All free-site requests lie on the support. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def Central (p : Pair n) := p.1 ∈ centralSet n ∧ p.2 ∈ centralSet n

def choices (f : Focus) (a : Fin n) := (Omega n).filter (window f a)
def pinned (p : Pair n) (f : Focus) (a : Fin n) : Query n (Inside n) where
  domain := (choices f a).filter (Clean p)
  need x := ((forced f)ᶜ).image (site p x)
  degree := dim f

def PinnedEstimates (q δ : ℝ) : Event := fun _ ω =>
  ∀ p, Central p → ∀ f a, Estimate q δ ω (pinned p f a)

variable {q δ : ℝ} {p : Pair n} {a x₀ : Fin n} {x : Inside n}
  {f : Focus} {ω : Colouring n}

theorem inner_edge (p : Pair n) (x : Inside n) (i : Fin 5) :
    edge p x i.castSucc.succ = gap (x i.castSucc) (x i.succ) := by fin_cases i <;> rfl

theorem central_distance (ha : a ∈ centralSet n) (y : Fin n) : 5*(gap a y).val ≤ 4*n := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp ha).2
  simp only [gap,RandomTree.Placement.length,RandomTree.distLabel]
  omega

theorem edge_cutoff (hp : Central p) (hx : x ∈ Omega n) (i : Fin 7) :
    5*(edge p x i).val ≤ 4*n := by
  by_cases h₀ : i = 0
  · subst i
    exact central_distance hp.1 (x 0)
  by_cases h₆ : i = 6
  · subst i
    change 5*(gap (x 5) p.2).val ≤ _
    rw [gap_symm]
    exact central_distance hp.2 _
  let j : Fin 5 := ⟨i.val-1,by omega⟩
  have he : i = j.castSucc.succ := by ext; simp [j];omega
  rw [he,inner_edge]
  exact (mem_filter.mp hx).2 j

theorem site_admissible (hp : Central p) (hx : x ∈ Omega n) (hc : Clean p x) (r : Pin) :
    admissible (site p x r) := by
  rcases r with i|i
  · simp [site,admissible]
  exact fun _ => mem_filter.mpr ⟨mem_univ _,hc.2 i,edge_cutoff hp hx i⟩

theorem pinned_bounded (hp : Central p) (f : Focus) (a : Fin n) : BoundedQuery (pinned p f a) 52 := by
  refine ⟨by change 0 < dim f;cases f <;> simp [dim],?_,?_⟩
  · intro x hx
    obtain ⟨hw,hc⟩ := mem_filter.mp hx
    constructor
    · intro i hi
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      exact site_admissible hp (mem_filter.mp hw).1 hc r
    exact card_image_le.trans ((card_le_univ _).trans (show Fintype.card Pin ≤ 16 by decide))
  intro i
  apply site_bound (a:=a) (f:=f) p _ i
  · exact fun _ hx => (mem_filter.mp hx).2
  exact fun _ hx => (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2

theorem focus_card : Fintype.card Focus = 12 := rfl

theorem secure_pinned (hq : 0 < q) (hq' : q < 1/10000) (hd : 0 < δ) :
    Secure q (PinnedEstimates q δ) := by
  let Q := fun n (v : Pair n × Focus × Fin n) => pinned v.1 v.2.1 v.2.2
  have hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (Pair n × Focus × Fin n):ℝ) ≤ 12*(n:ℝ)^3 := by
    filter_upwards with n
    simp only [Pair,Fintype.card_prod,Fintype.card_fin,focus_card,Nat.cast_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  apply (secure_queries Q 3 hq hq' hd (by decide : 0 < 52) hs).mono
  filter_upwards with n
  exact fun _ he p hp f a => he (p,f,a) (pinned_bounded hp f a)

theorem pinned_loss (p : Pair n) (f : Focus) (a : Fin n) (ha : sane p a f) :
    (choices f a).card ≤ (pinned p f a).domain.card + 564*n^(dim f-1) := clean_loss ha fun _ hx => (mem_filter.mp hx).2

theorem PinnedEstimates.count (h : PinnedEstimates q δ n ω) (hp : Central p) (ha : sane p a f) :
    |observed q ω (pinned p f a) - (choices f a).card| ≤
      δ*(n:ℝ)^dim f + 564*n^(dim f-1) := by
  have hu := pinned_loss p f a ha
  have hu' : ((choices f a).card:ℝ) ≤
      ((pinned p f a).domain.card:ℝ) + 564*(n:ℝ)^(dim f-1) := by exact_mod_cast hu
  have hv : ((pinned p f a).domain.card:ℝ) ≤ (choices f a).card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have hw : 0 ≤ 564*(n:ℝ)^(dim f-1) := by positivity
  have he := h p hp f a
  unfold Estimate at he
  rw [show (pinned p f a).degree = dim f by rfl] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,hu',hv,hw]

end LargeTrees.Completion

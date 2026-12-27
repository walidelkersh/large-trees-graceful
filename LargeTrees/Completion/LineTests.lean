import LargeTrees.Completion.Many
import LargeTrees.Completion.Queries

/-! D.3 §3. One free integral parameter and a bounded number of
label and length requests. As in Graceful/Patterns.hit, every
distinct site is tested once. Zero distances are discarded later. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

structure Scan (n : ℕ) where
  base : Finset (Fin n)
  asks : Fin n → Finset (Draw n)

def Scan.query (L : Scan n) : Query n (Fin n) :=
  ⟨L.base, fun x => (L.asks x).filter admissible, 1⟩

structure Wide (L : Scan n) : Prop where
  size : n ≤ 200*L.base.card
  tests : ∀ x ∈ L.base, (L.asks x).card ≤ 16
  cost : ∀ i, (L.base.filter fun x => i ∈ L.asks x).card ≤ 16

def Scan.passes (L : Scan n) (ω : Colouring n) (x : Fin n) :=
  ∀ i ∈ L.asks x, admissible i → ω i = 1

def Plenty (L : Scan n) (ω : Colouring n) (a : ℝ) :=
  Many (2*(a*n)) (fun x => x ∈ L.base ∧ L.passes ω x)

def lineRate (q : ℝ) := 1/(800*weightCap q)

variable {q a C : ℝ} {L : Scan n} {ω : Colouring n}

theorem lineRate_pos (hq : 0 < q) : 0 < lineRate q := by
  have := weightCap_pos hq
  unfold lineRate
  positivity

theorem Wide.query_ok (h : Wide L) : BoundedQuery L.query 16 := by
  refine ⟨Nat.zero_lt_one,fun x hx => ⟨fun _ hi => (mem_filter.mp hi).2,?_⟩,?_⟩
  · exact (card_filter_le _ _).trans (h.tests x hx)
  intro i
  simp only [Scan.query,Nat.sub_self,pow_zero,mul_one]
  refine (card_le_card ?_).trans (h.cost i)
  intro x hx
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,(mem_filter.mp hi).1⟩

theorem Wide.observed_le (h : Wide L) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (ω : Colouring n) : observed q ω L.query ≤
    ((L.base.filter (L.passes ω)).card:ℝ) * weightCap q := by
  have he : observed q ω L.query = ∑ x ∈ L.base.filter (L.passes ω),
      sampleWeight q ω (L.query.need x) := by
    rw [observed,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · rfl
    next hp =>
      unfold Scan.passes at hp
      push_neg at hp
      obtain ⟨i,hi,ha,hne⟩ := hp
      exact prod_eq_zero (mem_filter.mpr ⟨hi,ha⟩ : i ∈ L.query.need x)
        (by simp [factor,hne])
  rw [he,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  obtain ⟨ha,hs⟩ := h.query_ok.2.1 x (mem_filter.mp hx).1
  exact (sampleWeight_bounds hn hq hq' ha hs).2

theorem Wide.plenty (h : Wide L) (hn : 20 ≤ n) (hq : 0 < q) (hq' : q < 1/10000)
    (ha : a ≤ lineRate q) (he : Estimate q (1/400) ω L.query) : Plenty L ω a := by
  have hw := weightCap_pos hq
  have hi := h.observed_le hn hq hq' ω
  have hsize : (n:ℝ) ≤ 200*(L.base.card:ℝ) := by exact_mod_cast h.size
  have hrate : a*(800*weightCap q) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 800*weightCap q)).mp ha
  have hc := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) n)
  change |observed q ω L.query - (L.base.card:ℝ)| ≤ 1/400 * (n:ℝ)^1 at he
  rw [abs_le,pow_one] at he
  refine ⟨L.base.filter (L.passes ω),?_,fun _ hx => mem_filter.mp hx⟩
  by_contra! hlt
  linarith only [hi,he.1,hsize,hc,mul_lt_mul_of_pos_right hlt hw]

theorem secure_lines {I : ℕ → Type} [∀ n, Fintype (I n)]
    (F : ∀ n, I n → Scan n) (d : ℕ) (hq : 0 < q) (hq' : q < 1/10000)
    (ha : a ≤ lineRate q)
    (hs : ∀ᶠ n : ℕ in atTop, (Fintype.card (I n):ℝ) ≤ C*(n:ℝ)^d) :
    Secure q (fun n ω => ∀ i, Wide (F n i) → Plenty (F n i) ω a) := by
  apply (secure_queries (I:=I) (Y:=Fin) (fun n i => (F n i).query) d hq hq'
    (by norm_num : (0:ℝ) < 1/400) (by decide : 0 < 16) hs).mono
  filter_upwards [eventually_ge_atTop 20] with n hn
  exact fun _ h i hw => hw.plenty hn hq hq' ha (h i hw.query_ok)

end LargeTrees.Completion

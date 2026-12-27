import LargeTrees.Completion.Packets

/-! D.3 §5. Thinning after the edits, adapted from Dumas Graceful/Thinning
(fill, measured.sizes and thinning) and Graceful/ReserveLemma. There
is one test per object, one per active type, and twelve size tests.
The common sample contains both disjoint sets Q and R. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Reserve (thinningLaw errorProb)

abbrev Request (U : Finset (Slot n)) (m : Mode) := ↥U ⊕ {t : Form // active m t}
abbrev Check (U : Finset (Slot n)) (m : Mode) :=
  Request U m ⊕ (Bool × Option Part)

def task (U : Finset (Slot n)) (m : Mode) : Request U m → Finset (Slot n) → Prop
  | .inl s => Companion s.val
  | .inr t => Typed t.val

def monitored (U : Finset (Slot n)) : Option Part → Finset (Slot n)
  | none => U
  | some j => group U j

def measured (U R Q : Finset (Slot n)) (a δ : ℝ) :=
  ∀ j, |((monitored U j ∩ Q).card:ℝ) - (monitored U j).card*a| < δ ∧
    |((monitored U j ∩ R).card:ℝ) - (monitored U j).card*(3*a)| < δ

structure Rich (U : Finset (Slot n)) (m : Mode) (γ : ℝ) : Prop where
  support : Supported m (profile U)
  size : ∀ j, live m j → γ*n ≤ (profile U j:ℝ)

def MarkScale (n k L : ℕ) (γ : ℝ) : Prop :=
  ∃ (M : ℕ) (a δ : ℝ), 0 < a ∧ 4*a ≤ 1 ∧ 0 < δ ∧ 14*M ≤ k ∧
    128*(L:ℝ)+1+δ ≤ M*a^14 ∧ 3*δ+84*L+1 ≤ γ*n*a ∧
    244622*(12*n*a+2*δ) ≤ (k:ℝ) ∧
    (3*(n:ℝ)+16)*errorProb (3*n) δ < 1

variable {m : Mode} {U R Q : Finset (Slot n)} {a δ γ C : ℝ} {k L M : ℕ}

theorem check_card (U : Finset (Slot n)) (m : Mode) : Fintype.card (Check U m) ≤ U.card + 16 := by
  have h := Fintype.card_subtype_le (fun t : Form => active m t)
  have h₁ : Fintype.card Part = 5 := by decide
  have h₂ : Fintype.card Form = 4 := by decide
  simp only [Check, Request, Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,Fintype.card_option,h₁]
  omega

theorem task_size (i : Request U m) {Z : Finset (Slot n)} (h : task U m i Z) :
    1 ≤ Z.card ∧ Z.card ≤ 14 := by
  cases i with
  | inl s =>
    have hc : Z.card = 13 := h.1
    omega
  | inr t =>
    have hc : Z.card = 14 := Typed.card h
    omega

theorem Stock.many (h : Stock U m k) (hk : 14*M ≤ k) (i : Request U m) :
    many U (14*M) (task U m i) := by
  intro B hB
  have hs : Supply U k (task U m i) := by
    cases i with
    | inl s => exact h.through _ s.property
    | inr t => exact h.typed _ t.property
  obtain ⟨Z,hz,ht⟩ := hs B (by omega)
  exact ⟨Z,hz.sdiff,ht⟩

theorem monitored_sub (i : Option Part) : monitored U i ⊆ U := by
  cases i
  · exact Subset.rfl
  exact filter_subset _ _

theorem monitored_inter (h : Q ⊆ U) (j : Part) : monitored U (some j) ∩ Q = group Q j := by
  ext i
  simp only [monitored,group,mem_inter,mem_filter]
  have := @h i
  tauto

theorem measured.cost (h : measured U R Q a δ) (hr : R ⊆ U) (hq : Q ⊆ U)
    (hu : U.card ≤ 3*n) (ha : 0 < a)
    (hk : 244622*(12*n*a+2*δ) ≤ (k:ℝ)) : 244622*(R.card+Q.card) ≤ k := by
  have hh := h none
  rw [monitored,inter_eq_right.mpr hq,inter_eq_right.mpr hr] at hh
  have hu' : (U.card:ℝ) ≤ 3*n := by exact_mod_cast hu
  have hle : (244622:ℝ)*(R.card+Q.card) ≤ k := by
    linarith only [hk,(abs_lt.mp hh.1).2,(abs_lt.mp hh.2).2,
      mul_le_mul_of_nonneg_right hu' ha.le]
  exact_mod_cast hle

theorem measured.sizes (h : measured U R Q a δ) (hr : R ⊆ U) (hq : Q ⊆ U)
    (hd : Disjoint R Q) (hg : Rich U m γ) (ha : 0 < a) (hp : 0 < δ)
    (hs : 3*δ+84*L+1 ≤ γ*n*a) : Sizes U R Q m L := by
  have hh (j) (hj : live m j) : 2*profile Q j ≤ profile R j ∧ 84*L+1 ≤ profile Q j := by
    have he := h (some j)
    rw [monitored_inter hq,monitored_inter hr] at he
    change |(profile Q j:ℝ) - profile U j*a| < δ ∧
      |(profile R j:ℝ) - profile U j*(3*a)| < δ at he
    have hl := hs.trans (mul_le_mul_of_nonneg_right (hg.size j hj) ha.le)
    have h₁ : (2:ℝ)*profile Q j ≤ profile R j := by
      linarith only [(abs_lt.mp he.1).2,(abs_lt.mp he.2).1,hl,Nat.cast_nonneg (α:=ℝ) L]
    have h₂ : 84*(L:ℝ)+1 ≤ (profile Q j:ℝ) := by
      linarith only [(abs_lt.mp he.1).1,hl,hp]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  refine ⟨hd,union_subset hr hq,hg.support,?_,fun j hj => by have := (hh j hj).2; omega,?_⟩
  · intro j
    by_cases hj : live m j
    · exact (hh j hj).1
    rw [hg.support.mono (profile_mono hq) j (by simpa using hj)]
    omega
  intro j
  by_cases hj : live m j
  · have := (hh j hj).2
    have := budget_le m L j
    omega
  rw [budget_supported m L j (by simpa using hj)]
  omega

theorem available_of_many (hh : ∀ i : Request U m, many Q (128*L+1) (task U m i)) :
    Available U Q m L := by
  have h (i : Request U m) : Supply Q (128*L) (task U m i) := by
    intro B hb
    obtain ⟨Z,hz,ht⟩ := hh i B (by omega)
    obtain ⟨hs,hd⟩ := subset_sdiff.mp hz
    exact ⟨Z,⟨hs,hd.symm⟩,ht⟩
  exact ⟨fun s hs => h (.inl ⟨s,hs⟩), fun t ht => h (.inr ⟨t,ht⟩)⟩

theorem Stock.mark (h : Stock U m k) (hg : Rich U m γ) (hn : 0 < n) (hu : U.card ≤ 3*n)
    (hs : MarkScale n k L γ) :
    ∃ R Q, Sizes U R Q m L ∧ Available U Q m L ∧ 244622*(R.card+Q.card) ≤ k := by
  obtain ⟨M,a,δ,ha,hb,hδ,hk,hM,hγ,hcost,hprob⟩ := hs
  let p := thinningLaw a ha.le hb
  choose W hw hcount hf using fun i => pack_of_many (h.many hk i) (fun _ hh => task_size i hh)
  let c : Check U m → Hue := Sum.elim (fun _ => 0) (fun i => if i.1 then 1 else 0)
  let V : Check U m → Finset (Finset (Slot n)) :=
    Sum.elim W (fun i => singles (monitored U i.2))
  have hv : ∀ i, Pack U (V i) := by
    intro i
    cases i with
    | inl j => exact hw j
    | inr z => exact pack_singles (monitored_sub z.2)
  have hp : (Fintype.card (Check U m):ℝ)*errorProb (3*n) δ < 1 := by
    apply lt_of_le_of_lt _ hprob
    apply mul_le_mul_of_nonneg_right _ (by unfold errorProb; positivity)
    exact_mod_cast (check_card U m).trans (Nat.add_le_add_right hu 16)
  obtain ⟨x,hx⟩ := thin_family p c V hv (by omega : 0 < 3*n) hu hδ hp
  let Q := chosen U x 0
  let R := chosen U x 1
  have hq : Q ⊆ U := chosen_sub x 0
  have hr : R ⊆ U := chosen_sub x 1
  have hm : measured U R Q a δ := fun j =>
    ⟨(hx (.inr (false,j))).singles_count,(hx (.inr (true,j))).singles_count⟩
  refine ⟨R,Q,hm.sizes hr hq (chosen_disjoint x (by decide : (1:Hue) ≠ 0)) hg ha hδ hγ,
    available_of_many ?_,hm.cost hr hq hu ha hcost⟩
  intro i
  have hi : close (W i) Q a δ := hx (.inl i)
  apply hi.many (hw i) (hf i) (fun _ hz => (task_size i (hf i _ hz)).2) ⟨ha.le,by linarith⟩
  rw [hcount]
  exact_mod_cast hM

theorem Stock.complete (h : Stock U m k) (hg : Rich U m γ) (hn : 0 < n) (hu : U.card ≤ 3*n)
    (hs : MarkScale n k L γ) (hb : Balanced (profile U)) (hp : Separated U)
    (hc : 0 < C) (hr : RoundScale n L C) (hf : UniformMatching U k C) : Tiled (bag U) := by
  obtain ⟨R,Q,hz,ha,hk⟩ := h.mark hg hn hu hs
  exact h.exact_paths hz ha hb hk hp hn hu hc hr hf

end LargeTrees.Completion

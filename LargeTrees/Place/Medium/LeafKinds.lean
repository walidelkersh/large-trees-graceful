import LargeTrees.Place.BulkGlue
import LargeTrees.Place.CoreTests

/-!
# Leaves by the kind of their parent

`Skel`: core `C` over the start `X₀`. `kd`: `1` completion, `2` reserve, `3` / `4` bulk near `0` / near `m`, `5` start. `Placed`: the core with its labels and test weights.
`Blks`: blocks on bare paths outside the core. `geo_of`: the bulk pieces fit.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph Function Real RandomTree RandomTree.Prune LargeTrees.Rows LargeTrees.Place.Med
open scoped Classical

variable {m T : ℕ} {G : SimpleGraph (Fin (m+1))} {X₀ C : Finset (Fin (m+1))} {kd : Fin (m+1) → ℕ}

/-- Parent of a leaf. -/
def lp (G : SimpleGraph (Fin (m+1))) (l : Fin (m+1)) : Fin (m+1) := if h : ∃ p, G.Adj l p then h.choose else l

theorem lp_spec {l : Fin (m+1)} (h : G.degree l = 1) : G.Adj l (lp G l) ∧ ∀ z, G.Adj l z → z = lp G l := by
  rw [← card_neighborFinset_eq_degree, card_eq_one] at h
  obtain ⟨p, hp⟩ := h
  have h1 (z) : G.Adj l z ↔ z = p := by rw [← mem_neighborFinset, hp, mem_singleton]
  have h2 : ∃ p, G.Adj l p := ⟨p, (h1 p).2 rfl⟩
  have h3 : G.Adj l (lp G l) := by rw [lp, dif_pos h2]; exact h2.choose_spec
  exact ⟨h3, fun z hz => ((h1 z).1 hz).trans ((h1 _).1 h3).symm⟩

/-- Leaves at `y`. -/
def lat (G : SimpleGraph (Fin (m+1))) (y : Fin (m+1)) : Finset (Fin (m+1)) := univ.filter fun l => G.degree l = 1 ∧ lp G l = y
/-- Leaves at parents of kind `k`. -/
def lvs (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) (k : ℕ) : Finset (Fin (m+1)) :=
  univ.filter fun l => G.degree l = 1 ∧ kd (lp G l) = k

theorem mem_lvs {l : Fin (m+1)} {k : ℕ} : l ∈ lvs G kd k ↔ G.degree l = 1 ∧ kd (lp G l) = k := by rw [lvs, mem_filter]; exact and_iff_right (mem_univ _)
theorem mem_lat {l y : Fin (m+1)} : l ∈ lat G y ↔ G.degree l = 1 ∧ lp G l = y := by rw [lat, mem_filter]; exact and_iff_right (mem_univ _)

/-- Leaves of the start. -/
def slv (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) (y : Fin (m+1)) : Finset (Fin (m+1)) := if kd y = 5 then lat G y else ∅

theorem mem_slv {l y : Fin (m+1)} : l ∈ slv G kd y ↔ kd y = 5 ∧ G.degree l = 1 ∧ lp G l = y := by
  unfold slv; split
  · next h => rw [mem_lat]; exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
  · next h => exact ⟨fun h1 => absurd h1 (not_mem_empty _), fun h1 => absurd h1.1 h⟩

structure Skel (G : SimpleGraph (Fin (m+1))) (X₀ C : Finset (Fin (m+1))) : Prop where
  tree : G.IsTree
  sub : X₀ ⊆ C
  leaf : ∀ l, G.degree l = 1 → l ∉ C ∧ lp G l ∈ C
  low : ∀ v, v ∉ C → G.degree v ≤ 2

/-- The placed core. -/
structure Placed (G : SimpleGraph (Fin (m+1))) (X₀ C : Finset (Fin (m+1))) (kd : Fin (m+1) → ℕ) (J₀ : ℕ) (fc : Fin (m+1) → Fin (m+1)) (vt P : Fin T → Fin (m+1)) (wc wr : Fin T → ℝ)
    (cn : Fin T → Finset (Fin 4 × ℤ × ℤ)) (a b Rl M a' b' Rl' M' νm : ℝ) : Prop where
  val : Valid G C fc
  vti : Injective vt
  vts : ∀ y, (y ∈ C ∧ y ∉ X₀) ↔ ∃ j, vt j = y
  kX : ∀ y ∈ X₀, kd y ≠ 1 ∧ kd y ≠ 2
  w1 : ∀ j, wc j = if kd (vt j) = 1 then ((lat G (vt j)).card : ℝ) else 0
  w2 : ∀ j, wr j = if kd (vt j) = 2 then ((lat G (vt j)).card : ℝ) else 0
  res : ∀ j, kd (vt j) = 2 → P j = fc (vt j) ∧ 4 * (fc (vt j)).val ≤ J₀
  s1 : Spr P wc (Uo G C fc) cn a b Rl M
  s2 : Spr P wr (Uo G C fc) cn a' b' Rl' M'
  r1 : 0 ≤ Rl
  r2 : 0 ≤ Rl'
  hx : ∀ x, cen x ∉ Uo G C fc → cen x ≠ ((2 : Fin 3), (0 : Fin (m+1))) → ∀ j, ∀ n ∈ cn j, ∀ l ∈ lns x, ¬ (n.1 = tg (knd x) 1 ∧ n.2.1 = l.1 ∧ n.2.2 = l.2)
  own : ∀ j, ∀ n ∈ cn j, n.1 = 0 → n.2.2 = 0
  rej : ∑ j, wc j * ind (P j ≠ fc (vt j)) ≤ νm

/-- Weights are numbers of leaves. -/
theorem site_w {k : ℕ} {vt : Fin T → Fin (m+1)} (vti : Injective vt) {σ : {l // l ∈ lvs G kd k} → Fin T} (hσ : ∀ c, vt (σ c) = lp G c.1) (j : Fin T) :
    (if kd (vt j) = k then ((lat G (vt j)).card : ℝ) else 0) = ((univ.filter fun c => σ c = j).card : ℝ) := by
  split
  · next h =>
    congr 1
    refine card_bij (fun l hl => ⟨l, mem_lvs.2 ⟨(mem_lat.1 hl).1, by rw [(mem_lat.1 hl).2]; exact h⟩⟩) (fun l hl => mem_filter.2 ⟨mem_univ _, vti ((hσ _).trans (mem_lat.1 hl).2)⟩)
      (fun l _ l' _ h => congrArg Subtype.val h) fun c hc => ⟨c.1, mem_lat.2 ⟨(mem_lvs.1 c.2).1, by rw [← hσ, (mem_filter.1 hc).2]⟩, rfl⟩
  · next h =>
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    rintro c _ rfl
    exact h (by rw [hσ]; exact (mem_lvs.1 c.2).2)

/-- Blocks: `L` consecutive vertices of degree two. -/
structure Blks (G : SimpleGraph (Fin (m+1))) (C : Finset (Fin (m+1))) (L : ℕ) {Bk : Type} (bv : Bk → ℕ → Fin (m+1)) : Prop where
  bvi : ∀ β β' i i', i < L → i' < L → bv β i = bv β' i' → β = β' ∧ i = i'
  bv0 : ∀ β i, i < L → bv β i ∉ C
  deg : ∀ β i, i < L → G.degree (bv β i) = 2
  badj : ∀ β i, i + 1 < L → G.Adj (bv β i) (bv β (i+1))
  bonly : ∀ β i, i < L → ∀ z, G.Adj (bv β i) z → z ∉ C ∧ ∀ β' i', i' < L → z = bv β' i' → β' = β ∧ (i' = i+1 ∨ i = i'+1)

/-- Bulk leaves. -/
abbrev LfT (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) : Type := {l // l ∈ lvs G kd 3 ∪ lvs G kd 4}
def loF (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) (l : LfT G kd) : Bool := decide (kd (lp G l.1) = 3)
def eF (G : SimpleGraph (Fin (m+1))) (kd : Fin (m+1) → ℕ) (fc : Fin (m+1) → Fin (m+1)) (l : LfT G kd) : ℕ :=
  if loF G kd l = true then (fc (lp G l.1)).val else m - (fc (lp G l.1)).val

theorem LfT.leaf (l : LfT G kd) : G.degree l.1 = 1 ∧ (kd (lp G l.1) = 3 ∨ kd (lp G l.1) = 4) := by
  rcases mem_union.1 l.2 with h | h
  · exact ⟨(mem_lvs.1 h).1, .inl (mem_lvs.1 h).2⟩
  · exact ⟨(mem_lvs.1 h).1, .inr (mem_lvs.1 h).2⟩

theorem geo_of (hk : Skel G X₀ C) {Bk : Type} {L : ℕ} {bv : Bk → ℕ → Fin (m+1)} (hb : Blks G C L bv) (fc : Fin (m+1) → Fin (m+1)) {S : Blk (LfT G kd)} (h1 : S.lo = loF G kd) (h2 : S.e = eF G kd fc) :
    Geo G C fc S L (fun l => l.1) (fun l => lp G l.1) bv where
  lvi := Subtype.val_injective
  lv0 l := (hk.leaf _ l.leaf.1).1
  pa0 l := (hk.leaf _ l.leaf.1).2
  adj l := (lp_spec l.leaf.1).1
  only l := (lp_spec l.leaf.1).2
  lab l := by
    rw [h1, h2]
    have := (fc (lp G l.1)).2
    unfold ats eF
    split <;> omega
  bvi := hb.bvi
  bv0 := hb.bv0
  badj := hb.badj
  bonly β i hi z hz := ⟨(hb.bonly β i hi z hz).1, fun l h => hb.bv0 β i hi (by
    have h3 : bv β i = lp G l.1 := (lp_spec l.leaf.1).2 _ (by rw [← h]; exact hz.symm)
    rw [h3]; exact (hk.leaf _ l.leaf.1).2), (hb.bonly β i hi z hz).2⟩

end LargeTrees.Place

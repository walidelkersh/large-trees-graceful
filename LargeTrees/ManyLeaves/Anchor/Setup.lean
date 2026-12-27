import LargeTrees.ManyLeaves.Anchor.Select
import LargeTrees.ManyLeaves.Anchor.Terminal

/-!
# Anchor: shared setup for the orchestration

* `Sel`: the covered core `I` and `R` disjoint downward 20-paths `σ k 0, …, σ k 19`.
  Positions 0–14 are the prefix (labelled in the traversal), 15–19 the block end (labelled in the
  detached phase).
* `Sel.Wd k`: uncovered vertices hanging from positions 15–19 of path `k`; `Sel.Blk k`: those
  positions together with `Wd k`.
* `Mid`: the state between the detached phase and the traversal.
-/

open Finset

namespace LargeTrees.ManyLeaves.Anchor

/-! ### Forest fill without a depth function -/

section
variable {s : ℕ} {par : ℕ → ℕ} {h : ℕ}

/-- The start state: only the root is labelled. -/
def St.init : St := ⟨{0}, fun _ => 0, fun _ => 0, fun _ => (0, 0), ∅⟩

theorem Good.init (hs : 0 < s) : Good s par h St.init := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [St.init, St.att, hs]

theorem nseeds_init : nseeds St.init = 0 := by
  simp [nseeds, St.init, filter_singleton]

end

/-! ### Selection data -/

/-- `I` is parent-closed and contains the root and all its children; `R` disjoint downward
20-paths `σ k` outside `I`, each hanging from `I` or an earlier path; every vertex is at most 20
steps below the covered set. -/
structure Sel (s : ℕ) (par : ℕ → ℕ) where
  I : Finset ℕ
  R : ℕ
  σ : ℕ → ℕ → ℕ
  h0 : 0 ∈ I
  hIs : I ⊆ range s
  hcl : ∀ v ∈ I, v ≠ 0 → par v ∈ I
  hroot : ∀ v < s, par v = 0 → v ∈ I
  hσ : ∀ k < R, ∀ i < 20, σ k i < s ∧ σ k i ∉ I
  hinj : ∀ k < R, ∀ i < 20, ∀ k' < R, ∀ i' < 20, σ k i = σ k' i' → k = k' ∧ i = i'
  hch : ∀ k < R, ∀ i, i + 1 < 20 → par (σ k (i + 1)) = σ k i
  htop : ∀ k < R, par (σ k 0) ∈ I ∨ ∃ k' < k, ∃ i < 20, par (σ k 0) = σ k' i
  hexit : ∀ v < s, v ∉ cov I R 20 σ → ∃ e ≤ 20, par^[e] v ∈ cov I R 20 σ

namespace Sel

variable {s : ℕ} {par : ℕ → ℕ} (S : Sel s par)

/-- The covered set. -/
def Cov : Finset ℕ := cov S.I S.R 20 S.σ

/-- Positions `a ≤ j < b` of path `k`. -/
def pos (k a b : ℕ) : Finset ℕ := (Ico a b).image (S.σ k)

/-- First covered ancestor. -/
noncomputable def tp (v : ℕ) : ℕ := top par S.Cov v

open Classical in
/-- Detached forest of path `k`: uncovered vertices whose first covered ancestor is one of the
positions 15–19. -/
noncomputable def Wd (k : ℕ) : Finset ℕ :=
  (range s).filter fun v => v ∉ S.Cov ∧ S.tp v ∈ S.pos k 15 20

/-- Everything labelled in the detached phase for path `k`. -/
noncomputable def Blk (k : ℕ) : Finset ℕ := S.pos k 15 20 ∪ S.Wd k

variable {S}

theorem mem_Cov {v : ℕ} : v ∈ S.Cov ↔ v ∈ S.I ∨ ∃ k < S.R, ∃ i < 20, S.σ k i = v := mem_cov

theorem mem_pos {k a b x : ℕ} : x ∈ S.pos k a b ↔ ∃ j, a ≤ j ∧ j < b ∧ S.σ k j = x := by
  simp [pos, and_assoc]

theorem I_cov {v : ℕ} (hv : v ∈ S.I) : v ∈ S.Cov := mem_Cov.2 (Or.inl hv)

theorem σ_cov {k i : ℕ} (hk : k < S.R) (hi : i < 20) : S.σ k i ∈ S.Cov :=
  mem_Cov.2 (Or.inr ⟨k, hk, i, hi, rfl⟩)

theorem zero_cov : 0 ∈ S.Cov := I_cov S.h0

theorem σ_ne {k i : ℕ} (hk : k < S.R) (hi : i < 20) : S.σ k i ≠ 0 := fun h' =>
  (S.hσ k hk i hi).2 (h' ▸ S.h0)

theorem pos_cov {k a b x : ℕ} (hk : k < S.R) (hb : b ≤ 20) (hx : x ∈ S.pos k a b) :
    x ∈ S.Cov := by
  obtain ⟨j, -, hj, rfl⟩ := mem_pos.1 hx
  exact σ_cov hk (by omega)

/-- The covered set is parent-closed. -/
theorem par_cov {v : ℕ} (hv : v ∈ S.Cov) (hv0 : v ≠ 0) : par v ∈ S.Cov := by
  rcases mem_Cov.1 hv with hv | ⟨k, hk, i, hi, rfl⟩
  · exact I_cov (S.hcl v hv hv0)
  · rcases i with _ | i
    · rcases S.htop k hk with h' | ⟨k', hk', i, hi', h'⟩
      · exact I_cov h'
      · rw [h']; exact σ_cov (hk'.trans hk) hi'
    · rw [S.hch k hk i hi]; exact σ_cov hk (by omega)

theorem mem_Wd {k v : ℕ} : v ∈ S.Wd k ↔ v < s ∧ v ∉ S.Cov ∧ S.tp v ∈ S.pos k 15 20 := by
  simp [Wd]

theorem ne_zero_of_not_cov {v : ℕ} (hv : v ∉ S.Cov) : v ≠ 0 := fun h' => hv (h' ▸ zero_cov)

theorem tp_cov {v : ℕ} (hv : v ∉ S.Cov) (hp : par v ∈ S.Cov) : S.tp v = par v := by
  refine top_eq (m := 1) hp fun e he => ?_
  obtain rfl : e = 0 := by omega
  exact hv

theorem tp_par (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {v : ℕ} (hvs : v < s) (hv : v ∉ S.Cov) :
    S.tp v = S.tp (par v) := by
  have hv0 := ne_zero_of_not_cov hv
  have hlt := hpar v (by omega) hvs
  obtain ⟨m, h1, h2, h3⟩ := top_spec hpar (zero_cov (S := S)) (hlt.trans hvs)
  show top par S.Cov v = top par S.Cov (par v)
  rw [h1]
  refine top_eq (m := m + 1) h2 fun e he => ?_
  rcases e with _ | e
  · exact hv
  · exact h3 e (by omega)

/-- Parents of detached-forest vertices stay in the block. -/
theorem Wd_par (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {k v : ℕ} (hv : v ∈ S.Wd k) :
    par v ∈ S.Wd k ∨ par v ∈ S.pos k 15 20 := by
  obtain ⟨h1, h2, h3⟩ := mem_Wd.1 hv
  by_cases hp : par v ∈ S.Cov
  · right; rwa [← tp_cov h2 hp]
  · left
    have := hpar v (Nat.pos_of_ne_zero (ne_zero_of_not_cov h2)) h1
    exact mem_Wd.2 ⟨by omega, hp, by rwa [← tp_par hpar h1 h2]⟩

/-- Uncovered children of a block vertex are in the detached forest of that block. -/
theorem Wd_of_par (hpar : ∀ v, 1 ≤ v → v < s → par v < v) {k v : ℕ} (hk : k < S.R) (hvs : v < s)
    (hv : v ∉ S.Cov) (hp : par v ∈ S.Blk k) : v ∈ S.Wd k := by
  rcases mem_union.1 hp with hp | hp
  · exact mem_Wd.2 ⟨hvs, hv, by rwa [tp_cov hv (pos_cov hk le_rfl hp)]⟩
  · exact mem_Wd.2 ⟨hvs, hv, by rw [tp_par hpar hvs hv]; exact (mem_Wd.1 hp).2.2⟩

theorem pos_inj {k k' a b a' b' x : ℕ} (hk : k < S.R) (hk' : k' < S.R) (hb : b ≤ 20)
    (hb' : b' ≤ 20) (hx : x ∈ S.pos k a b) (hx' : x ∈ S.pos k' a' b') : k = k' := by
  obtain ⟨j, -, hj, rfl⟩ := mem_pos.1 hx
  obtain ⟨j', -, hj', he⟩ := mem_pos.1 hx'
  exact (S.hinj k hk j (by omega) k' hk' j' (by omega) he.symm).1

theorem Wd_inj {k k' x : ℕ} (hk : k < S.R) (hk' : k' < S.R) (hx : x ∈ S.Wd k)
    (hx' : x ∈ S.Wd k') : k = k' :=
  pos_inj hk hk' le_rfl le_rfl (mem_Wd.1 hx).2.2 (mem_Wd.1 hx').2.2

theorem Blk_inj {k k' x : ℕ} (hk : k < S.R) (hk' : k' < S.R) (hx : x ∈ S.Blk k)
    (hx' : x ∈ S.Blk k') : k = k' := by
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hx' with hx' | hx'
  · exact pos_inj hk hk' le_rfl le_rfl hx hx'
  · exact absurd (pos_cov hk le_rfl hx) (mem_Wd.1 hx').2.1
  · exact absurd (pos_cov hk' le_rfl hx') (mem_Wd.1 hx).2.1
  · exact Wd_inj hk hk' hx hx'

theorem Blk_lt {k x : ℕ} (hk : k < S.R) (hx : x ∈ S.Blk k) : x < s ∧ x ≠ 0 := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨j, -, hj, rfl⟩ := mem_pos.1 hx
    exact ⟨(S.hσ k hk j hj).1, σ_ne hk hj⟩
  · exact ⟨(mem_Wd.1 hx).1, ne_zero_of_not_cov (mem_Wd.1 hx).2.1⟩

/-- A covered vertex of a block is one of its positions 15–19. -/
theorem Blk_cov {k x : ℕ} (hx : x ∈ S.Blk k) (hc : x ∈ S.Cov) : x ∈ S.pos k 15 20 := by
  rcases mem_union.1 hx with hx | hx
  · exact hx
  · exact absurd hc (mem_Wd.1 hx).2.1

theorem Blk_not_I {k x : ℕ} (hk : k < S.R) (hx : x ∈ S.Blk k) : x ∉ S.I := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨j, -, hj, rfl⟩ := mem_pos.1 hx
    exact (S.hσ k hk j hj).2
  · exact fun h' => (mem_Wd.1 hx).2.1 (I_cov h')

theorem card_Blk_le (k : ℕ) : (S.Blk k).card ≤ 20 + (Tf par s 20 S.R S.I S.σ k).card := by
  refine (card_union_le _ _).trans (add_le_add ?_ (card_le_card fun v hv => ?_))
  · exact card_image_le.trans (by simp)
  · obtain ⟨h1, h2, h3⟩ := mem_Wd.1 hv
    obtain ⟨j, -, hj, he⟩ := mem_pos.1 h3
    exact mem_filter.2 ⟨mem_range.2 h1, h2, j, hj, he.symm⟩

end Sel

/-! ### Interface between the phases -/

/-- The size constant: `F ≥ kap (s + 1)`. -/
def kap : ℤ := 2 ^ 31 * 3 ^ 21

/-- A pending pair ready to be closed in the traversal. -/
def EntOK (F A : ℤ) (st : St) (k : ℕ) : Prop :=
  8 * F < (st.Q k).2 ∧ (st.Q k).2 ≤ 251 * F ∧ (st.Q k).1 ≤ A ∧
  A - 502 * F ≤ (st.Q k).1 - (st.Q k).2 ∧
  (2 : ℤ) ^ 20 ∣ (st.Q k).1 ∧ (2 : ℤ) ^ 20 ∣ (st.Q k).2 ∧ ∃ x ∈ st.Lb, st.f x = (st.Q k).2

/-- State after the detached phase: the part `LI` of `I` and all blocks are labelled. Position 19
of the heaviest path is labelled by the forest fill, so it may be a half: hence `2^20`, and level 0
only on `LI`. -/
structure Mid {s : ℕ} {par : ℕ → ℕ} (S : Sel s par) (F A : ℤ) (LI : Finset ℕ)
    (st : St) : Prop where
  good : Good s par 21 st
  lb : st.Lb = LI ∪ (range S.R).biUnion S.Blk
  zero : 0 ∈ LI
  sub : LI ⊆ S.I
  closed : ∀ v ∈ LI, v ≠ 0 → par v ∈ LI
  rest : ∀ v ∈ S.I, v ∉ LI → par v = 0
  big : ∀ v ∈ LI, v ≠ 0 → F ≤ st.f v
  lv0 : ∀ v ∈ LI, st.lv v = 0
  dvd : ∀ v ∈ st.Lb, v ∈ S.Cov → (2 : ℤ) ^ 20 ∣ st.f v
  ends : ∀ k < S.R, st.f (S.σ k 15) ≤ 61 * F
  le : ∀ v ∈ st.Lb, st.f v ≤ A
  act : st.act = Ico S.R (2 * S.R)
  ent : ∀ k ∈ st.act, EntOK F A st k
  cnt : nseeds st ≤ 3 * s + 3

/-- Positions 10–14 of path `k` carry a six-edge connection from `U` (position 9) to `c` (position 15):
deleting them leaves a hole with end labels `U ≥ A - 900 F` and `0 < c ≤ 61 F`. -/
def HoleOK {s : ℕ} {par : ℕ → ℕ} (S : Sel s par) (F A : ℤ) (f : ℕ → ℤ) (k : ℕ) : Prop :=
  0 < f (S.σ k 15) ∧ f (S.σ k 15) ≤ 61 * F ∧ A - 900 * F ≤ f (S.σ k 9) ∧
  ∃ T Y : ℤ, f (S.σ k 9) = f (S.σ k 15) + 2 * T ∧ T < 3 * Y ∧ 3 * Y < 2 * T ∧
    f (S.σ k 10) = Y ∧ f (S.σ k 11) = f (S.σ k 9) - Y ∧ f (S.σ k 12) = f (S.σ k 9) - 2 * Y ∧
    f (S.σ k 13) = T - Y ∧ f (S.σ k 14) = f (S.σ k 15) + T - Y

end LargeTrees.ManyLeaves.Anchor

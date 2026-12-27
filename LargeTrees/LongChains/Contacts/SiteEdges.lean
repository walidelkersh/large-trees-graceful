import LargeTrees.LongChains.Contacts.SwitchingSites
import LargeTrees.LongChains.Labelling.RowsAndRepairs

/-!
# Class 4: edges to the sites

Labels `σ + (I-1-t)`: candidate of depth `t`. It is served by the site `siteOf s hs t` with label `σ + a j`; the edge has the length `I-1-t-a j`, i.e. the deficit `t + a j` inside the interval of `I` labels.
`branchOf`: the branch used by a candidate, different candidates use different branches (`branch_inj`), a site gives at most `s j` of them (`branch_lt`).
**`contact_join`**: the contact packets join a partial labelling, every contact has its tied length.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

section branch
variable {s : ℕ → ℕ} {hs : ∀ j, 0 < s j}

/-- Number of the branch at its site that is used by the candidate `t`. -/
def branchOf (s : ℕ → ℕ) (hs : ∀ j, 0 < s j) (t : ℕ) : ℕ := t - ∑ i ∈ range (siteOf s hs t), s i

theorem branch_lt (t : ℕ) : branchOf s hs t < s (siteOf s hs t) := by
  have h1 := siteOf_lt (s := s) (hs := hs) t; have h2 := siteOf_ge (s := s) (hs := hs) t
  rw [sum_range_succ] at h1; unfold branchOf; omega

theorem branch_inj {t t' : ℕ} (h : siteOf s hs t = siteOf s hs t') (h' : branchOf s hs t = branchOf s hs t') : t = t' := by
  have h1 := siteOf_ge (s := s) (hs := hs) t; have h2 := siteOf_ge (s := s) (hs := hs) t'
  unfold branchOf at h'; rw [h] at h' h1; omega
end branch

/-- **Contact packets join a partial labelling.** `Y`: their labels, `p y`: the packet with label `y`, `e y`: its edge to a labelled site with label `c y`, `d y`: the length. -/
theorem contact_join {V 𝓛 : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {q : V → ℕ} (hp : Part H a b S q) (Y : Finset ℕ) (hY : ∀ y ∈ Y, y < H) (p : ℕ → V) (e : ℕ → 𝓛) (c : ℕ → ℤ) (d : ℕ → ℕ)
    (pi : Set.InjOn p Y) (pS : ∀ y ∈ Y, p y ∉ S) (new : ∀ y ∈ Y, ∀ v ∈ S, q v ≠ y) (ea : ∀ y ∈ Y, a (e y) = .inl (c y) ∨ ∃ w ∈ S, a (e y) = .inr w ∧ (q w : ℤ) = c y) (eb : ∀ y ∈ Y, b (e y) = p y)
    (hl : ∀ l, Ins a b (S ∪ Y.image p) l → Ins a b S l ∨ ∃ y ∈ Y, l = e y) (hd : ∀ y ∈ Y, (y : ℤ) = c y + d y ∧ 0 < d y ∧ d y < H) (di : Set.InjOn d Y) (dn : ∀ y ∈ Y, ∀ l, Ins a b S l → llen a b q l ≠ d y) :
    ∃ q', Part H a b (S ∪ Y.image p) q' ∧ (∀ v ∈ S, q' v = q v) ∧ (∀ y ∈ Y, q' (p y) = y) ∧ ∀ y ∈ Y, llen a b q' (e y) = d y := by
  obtain ⟨r, hr⟩ : ∃ r : V → ℕ, r = fun v => if h : ∃ y ∈ Y, p y = v then h.choose else q v := ⟨_, rfl⟩
  have r1 : ∀ y ∈ Y, r (p y) = y := fun y hy => by
    have h : ∃ y' ∈ Y, p y' = p y := ⟨y, hy, rfl⟩
    rw [hr]; dsimp only; rw [dif_pos h]
    exact pi (mem_coe.2 h.choose_spec.1) (mem_coe.2 hy) h.choose_spec.2
  have dj : Disjoint S (Y.image p) := disjoint_left.2 fun v hv hv' => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hv'; exact pS y hy hv
  have ct (y : ℕ) (hy : y ∈ Y) : cutA a b S q (e y) = .inl (c y) ∧ cutB a b S (e y) = p y := by
    rcases ea y hy with h1 | ⟨w, hw, h1, h2⟩
    · unfold cutA cutB; rw [h1]; exact ⟨rfl, eb y hy⟩
    have h3 : b (e y) ∉ S := by rw [eb y hy]; exact pS y hy
    constructor
    · unfold cutA; rw [h1]; dsimp only; rw [if_pos hw, if_neg h3, h2]
    · unfold cutB; rw [h1]; dsimp only; rw [if_neg fun h => h.1 hw, eb y hy]
  have ln (y : ℕ) (hy : y ∈ Y) : llen (cutA a b S q) (cutB a b S) r (e y) = d y := by
    unfold llen; rw [(ct y hy).1, (ct y hy).2, r1 y hy]
    have := (hd y hy).1
    show (c y - (y : ℤ)).natAbs = d y
    omega
  have ins (l) (h : Ins (cutA a b S q) (cutB a b S) (Y.image p) l) : ∃ y ∈ Y, l = e y := (hl l (cut_out dj h).1).resolve_left (cut_out dj h).2
  have hq : Part H (cutA a b S q) (cutB a b S) (Y.image p) r := by
    refine ⟨fun v => ?_, fun v hv v' hv' h => ?_, fun l h => ?_, fun l h l' h' he => ?_⟩
    · rw [hr]; dsimp only; split_ifs with h
      exacts [hY _ h.choose_spec.1, hp.lt v]
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hv); obtain ⟨y', hy', rfl⟩ := mem_image.1 (mem_coe.1 hv')
      rw [r1 y hy, r1 y' hy'] at h; rw [h]
    · obtain ⟨y, hy, rfl⟩ := ins l h
      rw [ln y hy]; have := hd y hy; have := hY y hy; omega
    · obtain ⟨y, hy, rfl⟩ := ins l h; obtain ⟨y', hy', rfl⟩ := ins l' h'
      rw [ln y hy, ln y' hy'] at he; rw [di (mem_coe.2 hy) (mem_coe.2 hy') he]
  obtain ⟨q', h1, h2, h3⟩ := hp.joinCut hq dj (fun v hv v' hv' => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hv'; rw [r1 y hy]; exact new y hy v hv)
    (fun l l' h h' => by obtain ⟨y, hy, rfl⟩ := ins l' h'; rw [ln y hy]; exact dn y hy l h)
  have h4 : ∀ y ∈ Y, q' (p y) = y := fun y hy => (h3 _ (mem_image_of_mem p hy)).trans (r1 y hy)
  refine ⟨q', h1, h2, h4, fun y hy => ?_⟩
  have := (hd y hy).1
  rcases ea y hy with h5 | ⟨w, hw, h5, h6⟩
  · unfold llen; rw [h5, eb y hy, h4 y hy]
    show (c y - (y : ℤ)).natAbs = d y
    omega
  unfold llen; rw [h5, eb y hy, h4 y hy]
  show ((q' w : ℕ) - (y : ℤ)).natAbs = d y
  rw [h2 w hw, h6]; omega
end LargeTrees.LongChains

import LargeTrees.ManyLeaves.FillAtZero
import LargeTrees.ManyLeaves.Packing

/-!
# Finishing a tree with labels `0` and `P` at two leaf parents

`u` has label `0`, the root `v` has label `P`, and the core `C` is labelled consistently. The remaining
leaves are packed by `ordered_packing` and the leaves at `u` fill the unused ranks
(`graceful_of_pack`). `exists_fix` spends leaves at `v` to repair classes whose rank and length
disagree (`ports.tex`, end of "Opening the two ports").
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Number of leaves outside the core at `x`. -/
def demand {n : ℕ} (p : Fin n → Fin n) (C : Finset (Fin n)) (x : Fin n) : ℕ :=
  (univ.filter fun y => y ∉ C ∧ p y = x).card

theorem erase_union_val {α : Type*} [DecidableEq α] {C W : Finset α} (hd : Disjoint C W) {w : α}
    (hw : w ∈ C) : ((C ∪ W).erase w).val = (C.erase w).val + W.val := by
  show _ = ((C.erase w).disjUnion W (hd.mono_left (Finset.erase_subset _ _))).val
  rw [Finset.disjUnion_eq_union, Finset.erase_union_distrib,
    Finset.erase_eq_of_not_mem (Finset.disjoint_left.1 hd hw)]

/-- `fill_zero` with the zero vertex `u` different from the root `v`: the vertices outside `D` are
children of `u` and take the unused ranks. -/
theorem fill_at {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (R : Prune.Rooted G v) (u : Fin n)
    (D : Finset (Fin n)) (hu : u ∈ D) (hv : v ∈ D) (hout : ∀ y ∉ D, R.p y = u)
    (hin : ∀ y ∈ D, R.p y ∈ D) (f : Fin n → ℕ) (hfu : f u = 0) (hinj : Set.InjOn f D)
    (hlt : ∀ y ∈ D, f y < n)
    (hbal : (D.erase u).val.map f = (D.erase v).val.map fun y => len s(f y, f (R.p y))) :
    Graceful G := by
  classical
  set U := Finset.range n \ D.image f with hU
  have hsub : D.image f ⊆ Finset.range n := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hlt y hy)
  have hcard : Dᶜ.card = U.card := by
    rw [Finset.card_compl, Fintype.card_fin, hU, Finset.card_sdiff hsub, Finset.card_range,
      Finset.card_image_of_injOn hinj]
  let e := Finset.equivOfCardEq hcard
  let g : Fin n → ℕ := fun y => if hy : y ∈ D then f y else (e ⟨y, Finset.mem_compl.2 hy⟩ : ℕ)
  have gD : ∀ y ∈ D, g y = f y := fun y hy => dif_pos hy
  have gO : ∀ y (hy : y ∉ D), g y = (e ⟨y, Finset.mem_compl.2 hy⟩ : ℕ) := fun y hy => dif_neg hy
  have gU : ∀ y ∉ D, g y < n ∧ g y ∉ D.image f := fun y hy => by
    have : g y ∈ U := by rw [gO y hy]; exact (e _).2
    rwa [hU, Finset.mem_sdiff, Finset.mem_range] at this
  have ginj : Function.Injective g := by
    intro y w h
    by_cases hy : y ∈ D <;> by_cases hw : w ∈ D
    · rw [gD y hy, gD w hw] at h; exact hinj hy hw h
    · exact absurd (Finset.mem_image.2 ⟨y, hy, (gD y hy).symm.trans h⟩) (gU w hw).2
    · exact absurd (Finset.mem_image.2 ⟨w, hw, (gD w hw).symm.trans h.symm⟩) (gU y hy).2
    · rw [gO y hy, gO w hw] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have glt : ∀ y, g y < n := fun y => by
    by_cases hy : y ∈ D
    · rw [gD y hy]; exact hlt y hy
    · exact (gU y hy).1
  have hg : univ.val.map g = Multiset.range n := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (Multiset.Nodup.map ginj univ.nodup)).2 fun x hx => ?_) (by simp)
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.mem_range.2 (glt y)
  have hgu : g u = 0 := by rw [gD u hu, hfu]
  have hval : ∀ w ∈ D, (univ.erase w).val = (D.erase w).val + Dᶜ.val := fun w hw => by
    rw [← Finset.union_compl D]; exact erase_union_val disjoint_compl_right hw
  refine graceful_of_rooted R g hg ?_
  have h1 : ((D.erase v).val.map fun y => len s(g y, g (R.p y))) = (D.erase u).val.map g := by
    rw [show (D.erase u).val.map g = (D.erase u).val.map f from
      Multiset.map_congr rfl fun y hy => gD y (Finset.mem_of_mem_erase hy), hbal]
    refine Multiset.map_congr rfl fun y hy => ?_
    have hy' := Finset.mem_of_mem_erase hy
    rw [gD y hy', gD _ (hin y hy')]
  have h2 : (Dᶜ.val.map fun y => len s(g y, g (R.p y))) = Dᶜ.val.map g :=
    Multiset.map_congr rfl fun y hy => by
      rw [hout y (Finset.mem_compl.1 hy), hgu]; simp [len]
  rw [hval v hv, Multiset.map_add, h1, h2, ← Multiset.map_add, ← hval u hu, Finset.erase_val,
    Multiset.map_erase g ginj, hg, hgu, lens_eq_erase]

/-- The leaves outside `C` with parent label `s`, as naturals. -/
def fib {n : ℕ} (p : Fin n → Fin n) (C : Finset (Fin n)) (φ : Fin n → ℕ) (s : ℕ) : Finset ℕ :=
  (univ.filter fun y => y ∉ C ∧ φ (p y) = s).map Fin.valEmbedding

theorem mem_fib {n : ℕ} {p : Fin n → Fin n} {C : Finset (Fin n)} {φ : Fin n → ℕ} {s : ℕ} {y : Fin n} :
    (y : ℕ) ∈ fib p C φ s ↔ y ∉ C ∧ φ (p y) = s := by
  simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, h, e⟩ => Fin.ext e ▸ h, fun h => ⟨y, h, rfl⟩⟩

theorem card_fib {n : ℕ} {p : Fin n → Fin n} {C : Finset (Fin n)} {φ : Fin n → ℕ}
    (hcl : ∀ y, p y ∈ C) (hinj : Set.InjOn φ C) {x : Fin n} (hx : x ∈ C) :
    (fib p C φ (φ x)).card = demand p C x := by
  rw [fib, Finset.card_map, demand]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => ⟨fun h => hinj (hcl y) hx h, fun h => by rw [h]⟩

/-- Site labels with demand coming from `T ⊆ C`. -/
def sites {n : ℕ} (p : Fin n → Fin n) (C : Finset (Fin n)) (φ : Fin n → ℕ) (T : Finset (Fin n)) :
    Finset ℕ := (T.filter fun x => demand p C x ≠ 0).image φ

theorem sum_sites {n : ℕ} {p : Fin n → Fin n} {C T : Finset (Fin n)} {φ : Fin n → ℕ}
    (hcl : ∀ y, p y ∈ C) (hinj : Set.InjOn φ C) (hT : T ⊆ C) :
    ∑ s ∈ sites p C φ T, (fib p C φ s).card = ∑ x ∈ T, demand p C x := by
  have hi : Set.InjOn φ (T.filter fun x => demand p C x ≠ 0) :=
    hinj.mono ((Finset.filter_subset _ _).trans hT)
  rw [sites, Finset.sum_image hi, ← Finset.sum_filter_ne_zero (s := T)]
  exact Finset.sum_congr rfl fun x hx => card_fib hcl hinj (hT (Finset.mem_filter.1 hx).1)

theorem sum_half {A : Finset ℕ} {c : ℕ → ℕ} (h : ∀ s ∈ A, Even (c s)) :
    2 * ∑ s ∈ A, c s / 2 = ∑ s ∈ A, c s := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => Nat.two_mul_div_two_of_even (h s hs)

theorem graceful_of_pack {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (R : Prune.Rooted G v)
    (u : Fin n) (C : Finset (Fin n)) (hu : u ∈ C) (hv : v ∈ C)
    (hcl : ∀ y, R.p y ∈ C) (φ : Fin n → ℕ) {P : ℕ} (hφu : φ u = 0) (hφv : φ v = P)
    (hinj : Set.InjOn φ C) (hlt : ∀ y ∈ C, φ y < n)
    (hbal : (C.erase u).val.map φ = (C.erase v).val.map fun y => len s(φ y, φ (R.p y)))
    (heven : ∀ x ∈ C, x ≠ u → Even (demand R.p C x))
    {L B S J : ℕ} (Fs : Finset ℕ) (hL : 1 ≤ L) (hLP : L ∣ P) (hB : L ≤ B) (hJ : 1 ≤ J)
    (hFs : ∀ r ∈ Fs, r < L) (hsymm : ∀ r ∈ Fs, (L - r) % L ∈ Fs)
    (hO : (C.filter fun y => φ y % L ∈ Fs).card ≤ S)
    (hsite : ∀ x ∈ C, x ≠ u → demand R.p C x ≠ 0 →
      L ∣ φ x ∧ (φ x ≤ B ∨ (P ≤ φ x + B ∧ φ x ≤ P + B)))
    (havg : ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ B), demand R.p C x ≤
      J * ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ B), demand R.p C x)
    (hslack : (∑ x ∈ C.erase u, demand R.p C x) + 20 * (J + 1) ^ 3 * (B + S + L) ≤
      Fs.card * (P / L)) : Graceful G := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ s, c s = (fib R.p C φ s).card := ⟨_, fun _ => rfl⟩
  have hcx : ∀ x ∈ C, c (φ x) = demand R.p C x := fun x hx => by rw [hc, card_fib hcl hinj hx]
  set TL := (C.erase u).filter fun x => φ x ≤ B with hTL
  set TH := (C.erase u).filter fun x => ¬ φ x ≤ B with hTH
  have hTLC : TL ⊆ C := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hTHC : TH ⊆ C := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  set lows := sites R.p C φ TL with hlows
  set highs := sites R.p C φ TH with hhighs
  have mlow : ∀ s ∈ lows, ∃ x ∈ C, x ≠ u ∧ demand R.p C x ≠ 0 ∧ φ x ≤ B ∧ φ x = s := fun s hs => by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hs
    obtain ⟨hx, hd⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx, hb⟩ := Finset.mem_filter.1 hx
    exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx, hd, hb, e⟩
  have mhigh : ∀ s ∈ highs, ∃ x ∈ C, x ≠ u ∧ demand R.p C x ≠ 0 ∧ ¬ φ x ≤ B ∧ φ x = s := fun s hs => by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hs
    obtain ⟨hx, hd⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx, hb⟩ := Finset.mem_filter.1 hx
    exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx, hd, hb, e⟩
  have mall : ∀ s ∈ lows ∪ highs, ∃ x ∈ C, x ≠ u ∧ demand R.p C x ≠ 0 ∧ φ x = s := fun s hs => by
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨x, h1, h2, h3, -, h4⟩ := mlow s h; exact ⟨x, h1, h2, h3, h4⟩
    · obtain ⟨x, h1, h2, h3, -, h4⟩ := mhigh s h; exact ⟨x, h1, h2, h3, h4⟩
  have hdisj : Disjoint lows highs := Finset.disjoint_left.2 fun s h h' => by
    obtain ⟨x, -, -, -, h1, h2⟩ := mlow s h
    obtain ⟨x', -, -, -, h1', h2'⟩ := mhigh s h'
    omega
  have hev : ∀ s ∈ lows ∪ highs, Even (c s) := fun s hs => by
    obtain ⟨x, h1, h2, -, rfl⟩ := mall s hs
    rw [hcx x h1]; exact heven x h1 h2
  have sL : ∑ s ∈ lows, c s = ∑ x ∈ TL, demand R.p C x := by
    simp only [hc]; exact sum_sites hcl hinj hTLC
  have sH : ∑ s ∈ highs, c s = ∑ x ∈ TH, demand R.p C x := by
    simp only [hc]; exact sum_sites hcl hinj hTHC
  have hL2 := sum_half fun s hs => hev s (Finset.mem_union_left _ hs)
  have hH2 := sum_half fun s hs => hev s (Finset.mem_union_right _ hs)
  obtain ⟨lab, labinj, labp, labbal⟩ := Packing.ordered_packing (S := S) Fs (C.image φ) lows highs c
    hL hLP hB hJ hFs hsymm
    (by
      rw [Finset.filter_image]; exact Finset.card_image_le.trans hO)
    hdisj
    (fun s hs => by
      obtain ⟨x, h1, h2, h3, rfl⟩ := mall s hs
      exact ⟨Nat.pos_of_ne_zero fun h => h2 (hinj h1 hu (h.trans hφu.symm)), (hsite x h1 h2 h3).1⟩)
    (fun s hs => by obtain ⟨x, -, -, -, h, rfl⟩ := mlow s hs; exact h)
    (fun s hs => by
      obtain ⟨x, h1, h2, h3, h, rfl⟩ := mhigh s hs
      exact (hsite x h1 h2 h3).2.resolve_left h)
    hev
    (by
      rw [← sL, ← sH, ← hL2, ← hH2, mul_left_comm] at havg
      exact Nat.le_of_mul_le_mul_left havg two_pos)
    (by
      rw [Finset.sum_union hdisj, sL, sH, hTL, hTH, Finset.sum_filter_add_sum_filter_not]
      exact hslack)
  set I := (lows ∪ highs).sigma fun s => range (c s) with hI
  -- the leaves outside `C` not at `u`, matched with the slots
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), ∀ y, y ∈ W ↔ y ∉ C ∧ R.p y ≠ u :=
    ⟨univ.filter fun y => y ∉ C ∧ R.p y ≠ u, fun y => by simp⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n → (Σ _ : ℕ, ℕ), ∀ y, σ y =
      ⟨φ (R.p y), Packing.idx (fib R.p C φ (φ (R.p y))) y⟩ := ⟨_, fun _ => rfl⟩
  have memf : ∀ y ∈ W, (y : ℕ) ∈ fib R.p C φ (φ (R.p y)) := fun y hy =>
    mem_fib.2 ⟨((hW y).1 hy).1, rfl⟩
  have σinj : Set.InjOn σ W := fun y hy w hw h => by
    rw [hσ, hσ] at h
    injection h with h1 h2
    have e1 := Packing.enc_idx (memf y hy)
    rw [h2, h1, Packing.enc_idx (memf w hw)] at e1
    exact Fin.ext e1.symm
  have σimg : W.image σ = I := by
    ext ⟨s, i⟩
    rw [Finset.mem_image, hI, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, h⟩
      rw [hσ] at h
      injection h with h1 h2
      have hd : demand R.p C (R.p y) ≠ 0 := by
        rw [← hcx _ (hcl y), hc]; exact Finset.card_ne_zero_of_mem (memf y hy)
      have hx : R.p y ∈ C.erase u := Finset.mem_erase.2 ⟨((hW y).1 hy).2, hcl y⟩
      refine ⟨?_, ?_⟩
      · show s ∈ lows ∪ highs
        rw [← h1]
        by_cases hb : φ (R.p y) ≤ B
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, hb⟩, hd⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx, hb⟩, hd⟩))
      · show i < c s
        rw [← h1, ← h2, hc]; exact Packing.idx_lt (memf y hy)
    · rintro ⟨hs, hi⟩
      obtain ⟨x, hx, hxu, -, hxs⟩ := mall s hs
      replace hi : i < (fib R.p C φ s).card := by rw [← hc]; exact hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 (Packing.enc_mem hi)
      have hy : (y : ℕ) = Packing.enc (fib R.p C φ s) i := hy
      obtain ⟨hyC, hys⟩ := mem_fib.1 (hy ▸ Packing.enc_mem hi)
      refine ⟨y, (hW y).2 ⟨hyC, fun h => hxu (hinj hx hu ?_)⟩, ?_⟩
      · rw [hxs, ← hys, h]
      · rw [hσ, hys, hy, Packing.idx_enc hi]
  have σval : W.val.map σ = I.val := by rw [← σimg, Finset.image_val_of_injOn σinj]
  have σI : ∀ y ∈ W, σ y ∈ I := fun y hy => σimg ▸ Finset.mem_image_of_mem σ hy
  -- the labelling of `C ∪ W`
  obtain ⟨f, fC, fW⟩ : ∃ f : Fin n → ℕ, (∀ y ∈ C, f y = φ y) ∧ ∀ y ∈ W, f y = lab (σ y) :=
    ⟨fun y => if y ∈ C then φ y else lab (σ y), fun y hy => if_pos hy,
      fun y hy => if_neg ((hW y).1 hy).1⟩
  have hCW : Disjoint C W := Finset.disjoint_right.2 fun y h => ((hW y).1 h).1
  have fne : ∀ y ∈ C, ∀ w ∈ W, f y ≠ f w := fun y hy w hw h => by
    rw [fC y hy, fW w hw] at h
    exact (labp _ (σI w hw)).2.2.2 (h ▸ Finset.mem_image_of_mem φ hy)
  refine fill_at R u (C ∪ W) (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv)
    (fun y hy => ?_) (fun y _ => Finset.mem_union_left _ (hcl y)) f (by rw [fC u hu, hφu]) ?_ ?_ ?_
  · by_contra h
    exact hy (Finset.mem_union.2 (or_iff_not_imp_left.2 fun h' => (hW y).2 ⟨h', h⟩))
  · intro y hy w hw h
    rcases Finset.mem_union.1 hy with hy | hy <;> rcases Finset.mem_union.1 hw with hw | hw
    · rw [fC y hy, fC w hw] at h; exact hinj hy hw h
    · exact absurd h (fne y hy w hw)
    · exact absurd h.symm (fne w hw y hy)
    · rw [fW y hy, fW w hw] at h
      exact σinj hy hw (labinj (σI y hy) (σI w hw) h)
  · intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rw [fC y hy]; exact hlt y hy
    · rw [fW y hy]
      exact (labp _ (σI y hy)).2.1.trans (hφv ▸ hlt v hv)
  · rw [erase_union_val hCW hu, erase_union_val hCW hv, Multiset.map_add, Multiset.map_add]
    congr 1
    · rw [show (C.erase u).val.map f = (C.erase u).val.map φ from
        Multiset.map_congr rfl fun y hy => fC y (Finset.mem_of_mem_erase hy), hbal]
      refine Multiset.map_congr rfl fun y hy => ?_
      rw [fC y (Finset.mem_of_mem_erase hy), fC _ (hcl y)]
    · rw [show W.val.map f = (W.val.map σ).map lab by
        rw [Multiset.map_map]; exact Multiset.map_congr rfl fun y hy => fW y hy, σval, labbal, ← σval,
        Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      show len s(lab (σ y), (σ y).1) = _
      rw [fW y hy, fC _ (hcl y), hσ]

/-- Labels of the leaves at `v` that repair one class: rank `l`, length `g`. -/
theorem fix_class {P d l g : ℕ} (hd : 0 < d ∧ 2 * d < P) (hl : l = d ∨ l = P - d)
    (hg : g = d ∨ g = P - d ∨ g = P + d) : ∃ A : Finset ℕ, A.card ≤ 2 ∧
      (∀ x ∈ A, x ≠ l ∧ (x = d ∨ x = P - d ∨ (g = P + d ∧ x = P + d))) ∧
      ∑ x ∈ A, ({x} : Multiset ℕ) + {l} = ∑ x ∈ A, ({len s(x, P)} : Multiset ℕ) + {g} := by
  by_cases hlg : g = l
  · exact ⟨∅, by simp, by simp, by simp [hlg]⟩
  by_cases hgP : g = P + d
  · have e1 : len s(P + d, P) = d := by rw [len_mk]; omega
    rcases hl with rfl | rfl
    · refine ⟨{P + l}, by simp, fun x hx => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hx; omega
      · rw [Finset.sum_singleton, Finset.sum_singleton, e1, hgP, add_comm]
    · have e2 : len s(d, P) = P - d := by rw [len_mk]; omega
      have hne : d ≠ P + d := by omega
      refine ⟨{d, P + d}, Finset.card_le_two, fun x hx => ?_, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx; omega
      · rw [Finset.sum_pair hne, Finset.sum_pair hne, e1, e2, hgP]
        abel
  · refine ⟨{g}, by simp, fun x hx => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hx; omega
    · rw [Finset.sum_singleton, Finset.sum_singleton, show len s(g, P) = l by rw [len_mk]; omega,
        add_comm]

/-- Leaves of `E` take the labels `X`, all unused on `C`. -/
theorem label_leaves {n : ℕ} {C E : Finset (Fin n)} (hE : Disjoint C E) {φ : Fin n → ℕ}
    (hinj : Set.InjOn φ C) {X : Finset ℕ} (hX : ∀ y ∈ C, φ y ∉ X) (hc : X.card ≤ E.card) :
    ∃ E' ⊆ E, E'.card = X.card ∧ ∃ φ' : Fin n → ℕ, (∀ y ∈ C, φ' y = φ y) ∧
      Set.InjOn φ' (C ∪ E' : Finset (Fin n)) ∧ E'.val.map φ' = X.val := by
  obtain ⟨E', hE', hcard⟩ := Finset.exists_subset_card_eq hc
  let e := Finset.equivOfCardEq hcard
  obtain ⟨φ', h1, h2⟩ : ∃ φ' : Fin n → ℕ, (∀ y ∈ C, φ' y = φ y) ∧
      ∀ y (h : y ∈ E'), φ' y = e ⟨y, h⟩ :=
    ⟨fun y => if h : y ∈ E' then e ⟨y, h⟩ else φ y,
      fun y hy => dif_neg fun h => Finset.disjoint_left.1 hE hy (hE' h), fun y h => dif_pos h⟩
  have h3 : ∀ y ∈ E', φ' y ∈ X := fun y h => by rw [h2 y h]; exact (e _).2
  have h4 : Set.InjOn φ' E' := fun y hy w hw h => by
    rw [h2 y hy, h2 w hw] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  refine ⟨E', hE', hcard, φ', h1, ?_, ?_⟩
  · intro y hy w hw h
    rcases Finset.mem_union.1 hy with hy | hy <;> rcases Finset.mem_union.1 hw with hw | hw
    · rw [h1 y hy, h1 w hw] at h; exact hinj hy hw h
    · exact absurd (h3 w hw) (by rw [← h, h1 y hy]; exact hX y hy)
    · exact absurd (h3 y hy) (by rw [h, h1 w hw]; exact hX w hw)
    · exact h4 hy hw h
  · rw [← Finset.image_val_of_injOn h4, Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 h3) (by rw [Finset.card_image_of_injOn h4, hcard])]

theorem exists_fix {n : ℕ} {v u : Fin n} (p : Fin n → Fin n) (C : Finset (Fin n))
    (hu : u ∈ C) (hv : v ∈ C) (hin : ∀ y ∈ C, y ≠ v → p y ∈ C) (φ : Fin n → ℕ) {P : ℕ} (hP : Even P) (hP0 : 0 < P)
    (hφv : φ v = P) (hinj : Set.InjOn φ C)
    -- classes `d` with one rank `lab d` and one length `lg d`
    (Δ : Finset ℕ) (lab lg : ℕ → ℕ) (H : Multiset ℕ) (hΔ : ∀ d ∈ Δ, 0 < d ∧ 2 * d < P)
    (hlab : ∀ d ∈ Δ, lab d = d ∨ lab d = P - d)
    (hlg : ∀ d ∈ Δ, lg d = d ∨ lg d = P - d ∨ lg d = P + d)
    (hbal1 : (C.erase u).val.map φ = H + Δ.val.map lab)
    (hbal2 : ((C.erase v).val.map fun y => len s(φ y, φ (p y))) = H + Δ.val.map lg)
    (hfree : ∀ d ∈ Δ, ∀ y ∈ C, (φ y = d ∨ φ y = P - d) → φ y = lab d)
    (hspill : ∀ d ∈ Δ, lg d = P + d → ∀ y ∈ C, φ y ≠ P + d) (hmid : ∀ y ∈ C, 2 * φ y ≠ P)
    (E : Finset (Fin n)) (hE : ∀ y ∈ E, y ∉ C ∧ p y = v) (hcard : 2 * Δ.card + 1 ≤ E.card) :
    ∃ E' ⊆ E, ∃ φ' : Fin n → ℕ, (∀ y ∈ C, φ' y = φ y) ∧ Set.InjOn φ' (C ∪ E' : Finset (Fin n)) ∧
      (((C ∪ E').erase u).val.map φ' =
        ((C ∪ E').erase v).val.map fun y => len s(φ' y, φ' (p y))) ∧
      E'.card ≤ 2 * Δ.card + 1 ∧ Even (E.card - E'.card) ∧
      ∀ y ∈ E', φ' y ≤ P ∨ ∃ d ∈ Δ, lg d = P + d ∧ φ' y = P + d := by
  classical
  choose! A hA2 hAx hAb using fun d hd => fix_class (hΔ d hd) (hlab d hd) (hlg d hd)
  have hdis : (Δ : Set ℕ).PairwiseDisjoint A := fun d hd d' hd' hne =>
    Finset.disjoint_left.2 fun x hx hx' => by
      have h1 := (hAx d hd x hx).2
      have h2 := (hAx d' hd' x hx').2
      have h3 := hΔ d hd
      have h4 := hΔ d' hd'
      omega
  -- the labels `X`, with the middle one when the parity asks for it
  obtain ⟨X, hXc, hXe, hXn, hXp, hXb⟩ : ∃ X : Finset ℕ, X.card ≤ 2 * Δ.card + 1 ∧
      Even (E.card - X.card) ∧ (∀ y ∈ C, φ y ∉ X) ∧
      (∀ x ∈ X, x ≤ P ∨ ∃ d ∈ Δ, lg d = P + d ∧ x = P + d) ∧
      ∑ x ∈ X, ({x} : Multiset ℕ) + ∑ d ∈ Δ, {lab d} =
        ∑ x ∈ X, ({len s(x, P)} : Multiset ℕ) + ∑ d ∈ Δ, {lg d} := by
    have c0 : (Δ.biUnion A).card ≤ 2 * Δ.card := by
      rw [mul_comm]; exact Finset.card_biUnion_le_card_mul _ _ _ hA2
    have n0 : ∀ y ∈ C, φ y ∉ Δ.biUnion A := fun y hy h => by
      obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 h
      obtain ⟨h1, h2⟩ := hAx d hd _ hx
      rcases h2 with h2 | h2 | ⟨h2, h3⟩
      · exact h1 (hfree d hd y hy (Or.inl h2))
      · exact h1 (hfree d hd y hy (Or.inr h2))
      · exact hspill d hd h2 y hy h3
    have p0 : ∀ x ∈ Δ.biUnion A, x ≤ P ∨ ∃ d ∈ Δ, lg d = P + d ∧ x = P + d := fun x h => by
      obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 h
      have h3 := hΔ d hd
      rcases (hAx d hd _ hx).2 with h2 | h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨d, hd, h2⟩
    have b0 : ∑ x ∈ Δ.biUnion A, ({x} : Multiset ℕ) + ∑ d ∈ Δ, {lab d} =
        ∑ x ∈ Δ.biUnion A, ({len s(x, P)} : Multiset ℕ) + ∑ d ∈ Δ, {lg d} := by
      rw [Finset.sum_biUnion hdis, Finset.sum_biUnion hdis, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hAb
    by_cases hev : Even (E.card - (Δ.biUnion A).card)
    · exact ⟨_, by omega, hev, n0, p0, b0⟩
    obtain ⟨m, hm⟩ := hP
    have hmX : m ∉ Δ.biUnion A := fun h => by
      obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 h
      have h3 := hΔ d hd
      have h4 := (hAx d hd _ hx).2
      omega
    refine ⟨insert m (Δ.biUnion A), ?_, ?_, fun y hy h => ?_, fun x h => ?_, ?_⟩
    · rw [Finset.card_insert_of_not_mem hmX]; omega
    · rw [Finset.card_insert_of_not_mem hmX]
      rw [Nat.even_iff] at hev ⊢; omega
    · rcases Finset.mem_insert.1 h with h | h
      · exact hmid y hy (by omega)
      · exact n0 y hy h
    · rcases Finset.mem_insert.1 h with h | h
      · exact Or.inl (by omega)
      · exact p0 x h
    · rw [Finset.sum_insert hmX, Finset.sum_insert hmX, add_assoc, b0, ← add_assoc,
        show len s(m, P) = m by rw [len_mk]; omega]
  have hCE : Disjoint C E := Finset.disjoint_right.2 fun y hy => (hE y hy).1
  obtain ⟨E', hE', hc', φ', h1, h2, h3⟩ := label_leaves hCE hinj hXn (hXc.trans hcard)
  have hd := hCE.mono_right hE'
  refine ⟨E', hE', φ', h1, h2, ?_, hc' ▸ hXc, hc' ▸ hXe, fun y hy => hXp _ ?_⟩
  · rw [erase_union_val hd hu, erase_union_val hd hv, Multiset.map_add, Multiset.map_add, h3]
    have e1 : (C.erase u).val.map φ' = (C.erase u).val.map φ :=
      Multiset.map_congr rfl fun y hy => h1 y (Finset.mem_of_mem_erase hy)
    have e2 : ((C.erase v).val.map fun y => len s(φ' y, φ' (p y))) =
        (C.erase v).val.map fun y => len s(φ y, φ (p y)) := Multiset.map_congr rfl fun y hy => by
      obtain ⟨hyv, hy⟩ := Finset.mem_erase.1 hy
      rw [h1 y hy, h1 _ (hin y hy hyv)]
    have e3 : (E'.val.map fun y => len s(φ' y, φ' (p y))) = X.val.map fun x => len s(x, P) := by
      rw [← h3, Multiset.map_map]
      refine Multiset.map_congr rfl fun y hy => ?_
      rw [(hE y (hE' hy)).2, h1 v hv, hφv]; rfl
    rw [e1, e2, e3, hbal1, hbal2, ← Multiset.map_id' X.val, Multiset.map_map]
    rw [← val_map_eq_sum, ← val_map_eq_sum, ← val_map_eq_sum, ← val_map_eq_sum] at hXb
    rw [add_assoc, add_assoc, add_comm (Δ.val.map lab), add_comm (Δ.val.map lg)]
    exact congrArg (H + ·) hXb
  · have := Multiset.mem_map_of_mem φ' hy
    rwa [h3] at this

end LargeTrees.ManyLeaves

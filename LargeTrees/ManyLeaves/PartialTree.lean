import LargeTrees.ManyLeaves.Attach
import LargeTrees.ManyLeaves.TwoSites

/-!
# A partly filled tree

`State p u v C P φ Δ lab lg H`: the core `C` is labelled, `u` has label `0`, `v` label `P`; ranks and lengths agree up to the
classes `d ∈ Δ`, which have rank `lab d` and length `lg d`. **`State.fill`**: leaves with ranks in a set `W` are added at their sites.
**`State.graceful`**: repair of the classes at `v`, then `graceful_of_pack`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

structure State (p : Fin n → Fin n) (u v : Fin n) (C : Finset (Fin n)) (P : ℕ) (φ : Fin n → ℕ) (Δ : Finset ℕ)
    (lab lg : ℕ → ℕ) (H : Multiset ℕ) : Prop where
  hu : u ∈ C
  hv : v ∈ C
  cl : ∀ x, p x ∈ C
  φu : φ u = 0
  φv : φ v = P
  inj : Set.InjOn φ C
  pos : ∀ d ∈ Δ, 0 < d ∧ 2 * d < P
  hlab : ∀ d ∈ Δ, lab d = d ∨ lab d = P - d
  hlg : ∀ d ∈ Δ, lg d = d ∨ lg d = P - d ∨ lg d = P + d
  b1 : (C.erase u).val.map φ = H + Δ.val.map lab
  b2 : ((C.erase v).val.map fun y => len s(φ y, φ (p y))) = H + Δ.val.map lg
  free : ∀ d ∈ Δ, ∀ y ∈ C, (φ y = d ∨ φ y = P - d) → φ y = lab d
  spill : ∀ d ∈ Δ, lg d = P + d → ∀ y ∈ C, φ y ≠ P + d
  mid : ∀ y ∈ C, 2 * φ y ≠ P

variable {p : Fin n → Fin n} {u v : Fin n} {C : Finset (Fin n)} {P : ℕ} {φ : Fin n → ℕ} {Δ : Finset ℕ} {lab lg : ℕ → ℕ}
  {H : Multiset ℕ}

/-- The ranks of `W` that the core leaves free. -/
def frees (C : Finset (Fin n)) (φ : Fin n → ℕ) (W : Finset ℕ) : Finset ℕ := W.filter fun y => ∀ x ∈ C, φ x ≠ y

theorem filter_split {W : Finset ℕ} {A : Multiset ℕ} (hA : (A.filter (· ∈ W)).Nodup) :
    A + (W.filter (· ∉ A)).val = A.filter (· ∉ W) + W.val := by
  have h1 : A.filter (· ∈ W) = (W.filter (· ∈ A)).val := by
    refine (Multiset.Nodup.ext hA (nodup _)).2 fun y => ?_
    rw [Multiset.mem_filter, mem_val, mem_filter, and_comm]
  have h2 : (W.filter (· ∈ A)).val + (W.filter (· ∉ A)).val = W.val := by
    rw [filter_val, filter_val]; exact Multiset.filter_add_not _ _
  calc A + (W.filter (· ∉ A)).val = (A.filter (· ∈ W) + A.filter (· ∉ W)) + (W.filter (· ∉ A)).val := by rw [Multiset.filter_add_not]
    _ = A.filter (· ∉ W) + ((W.filter (· ∈ A)).val + (W.filter (· ∉ A)).val) := by rw [h1]; abel
    _ = _ := by rw [h2]

theorem State.fill (h : State p u v C P φ Δ lab lg H) (W : Finset ℕ) (g : ℕ → ℕ) (hW : ∀ y ∈ W, 0 < y ∧ y < P ∧ 2 * y ≠ P)
    (hsum : (frees C φ W).val.map (fun y => len s(y, g y)) =
      (W.filter (· ∉ (C.erase v).val.map fun y => len s(φ y, φ (p y)))).val)
    (hML : (((C.erase v).val.map fun y => len s(φ y, φ (p y))).filter (· ∈ W)).Nodup)
    (hΔW : ∀ d ∈ Δ, (lab d ∈ W ↔ lg d ∈ W) ∧ (lab d ∉ W → d ∉ W ∧ P - d ∉ W))
    (hg : ∀ y ∈ frees C φ W, ∃ x ∈ C, φ x = g y)
    (hcap : ∀ x ∈ C, ((frees C φ W).filter fun y => g y = φ x).card ≤ demand p C x) :
    ∃ (F : Finset (Fin n)) (φ' : Fin n → ℕ), Disjoint C F ∧ (∀ x ∈ C, φ' x = φ x) ∧ (∀ y ∈ F, φ' y ∈ W) ∧
      (∀ y ∈ W, ∃ x ∈ C ∪ F, φ' x = y) ∧
      State p u v (C ∪ F) P φ' (Δ.filter fun d => lab d ∉ W) lab lg (H.filter (· ∉ W) + W.val) ∧
      (∀ x ∈ C, demand p (C ∪ F) x + ((frees C φ W).filter fun y => g y = φ x).card = demand p C x) ∧
      ∀ x ∈ F, demand p (C ∪ F) x = 0 := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = frees C φ W := ⟨_, rfl⟩
  rw [← hV] at hsum hg hcap ⊢
  have mV : ∀ y, y ∈ V ↔ y ∈ W ∧ ∀ x ∈ C, φ x ≠ y := fun y => by rw [hV]; exact mem_filter
  haveI : Nonempty (Fin n) := ⟨u⟩
  choose! st hs1 hs2 using hg
  obtain ⟨e, e1, e2⟩ := exists_leaves V st (fun x => univ.filter fun y => y ∉ C ∧ p y = x) (fun m m' hne =>
    disjoint_left.2 fun y hy hy' => hne ((mem_filter.1 hy).2.2.symm.trans (mem_filter.1 hy').2.2)) fun m => by
      by_cases hm : m ∈ C
      · refine le_trans (le_of_eq ?_) (hcap m hm)
        congr 1; refine filter_congr fun y hy => ?_
        rw [← hs2 y hy]
        exact ⟨fun e => by rw [e], fun e => h.inj (hs1 y hy) hm e⟩
      · rw [filter_eq_empty_iff.2 fun y hy (e' : st y = m) => hm (e' ▸ hs1 y hy)]; exact Nat.zero_le _
  have he : ∀ y ∈ V, e y ∉ C ∧ p (e y) = st y := fun y hy => (mem_filter.1 (e2 y hy)).2
  obtain ⟨l, hl⟩ := exists_factor V e id e1
  obtain ⟨φ', f1, f2⟩ : ∃ φ' : Fin n → ℕ, (∀ x ∈ C, φ' x = φ x) ∧ ∀ y ∈ V, φ' (e y) = y :=
    ⟨fun x => if x ∈ C then φ x else l x, fun x hx => if_pos hx, fun y hy => by
      simp only; rw [if_neg (he y hy).1, hl y hy]; rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = V.image e := ⟨_, rfl⟩
  have mF : ∀ x ∈ F, ∃ y ∈ V, e y = x := fun x hx => by rw [hF] at hx; exact mem_image.1 hx
  have hd : Disjoint C F := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := mF x hx'; exact (he y hy).1 hx
  have hFW : ∀ x ∈ F, φ' x ∈ W := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mF x hx; rw [f2 y hy]; exact ((mV y).1 hy).1
  have hFv : ∀ ψ : Fin n → ℕ, F.val.map ψ = V.val.map fun y => ψ (e y) := fun ψ => by
    rw [hF, image_val_of_injOn e1, Multiset.map_map]; rfl
  have hinj' : Set.InjOn φ' (C ∪ F : Finset (Fin n)) := fun a ha b hb e' => by
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · rw [f1 a ha, f1 b hb] at e'; exact h.inj ha hb e'
    · obtain ⟨y, hy, rfl⟩ := mF b hb
      rw [f1 a ha, f2 y hy] at e'; exact absurd e' (((mV y).1 hy).2 a ha)
    · obtain ⟨y, hy, rfl⟩ := mF a ha
      rw [f1 b hb, f2 y hy] at e'; exact absurd e'.symm (((mV y).1 hy).2 b hb)
    · obtain ⟨y, hy, rfl⟩ := mF a ha
      obtain ⟨z, hz, rfl⟩ := mF b hb
      rw [f2 y hy, f2 z hz] at e'; rw [e']
  -- ranks
  have mMR : ∀ y ∈ W, y ∉ (C.erase u).val.map φ ↔ ∀ x ∈ C, φ x ≠ y := fun y hy => by
    rw [Multiset.mem_map]
    constructor
    · intro h1 x hx e'
      refine h1 ⟨x, mem_erase.2 ⟨fun e'' => ?_, hx⟩, e'⟩
      rw [e'', h.φu] at e'; exact absurd e' (hW y hy).1.ne
    · rintro h1 ⟨x, hx, e'⟩; exact h1 x (mem_of_mem_erase hx) e'
  have hVr : V = W.filter (· ∉ (C.erase u).val.map φ) := by
    ext y; rw [mV, mem_filter]; exact and_congr_right fun hy => (mMR y hy).symm
  have hMR : (((C.erase u).val.map φ).filter (· ∈ W)).Nodup := by
    refine Multiset.Nodup.filter _ ((Multiset.nodup_map_iff_inj_on (nodup _)).2 fun a ha b hb e' => ?_)
    exact h.inj (mem_of_mem_erase ha) (mem_of_mem_erase hb) e'
  have hr := filter_split hMR
  have hln := filter_split hML
  rw [← hVr] at hr
  rw [← hsum] at hln
  have fm : ∀ (l : ℕ → ℕ), (∀ d ∈ Δ, l d ∈ W ↔ lab d ∈ W) →
      (H + Δ.val.map l).filter (· ∉ W) = H.filter (· ∉ W) + (Δ.filter fun d => lab d ∉ W).val.map l := fun l hl => by
    rw [Multiset.filter_add, Multiset.filter_map, filter_val]
    congr 2
    exact Multiset.filter_congr fun d hd => not_congr (hl d hd)
  have huF : u ∉ F := fun h' => disjoint_left.1 hd h.hu h'
  have hvF : v ∉ F := fun h' => disjoint_left.1 hd h.hv h'
  refine ⟨F, φ', hd, f1, hFW, fun y hy => ?_, ⟨mem_union_left _ h.hu, mem_union_left _ h.hv, fun x => mem_union_left _ (h.cl x),
    by rw [f1 u h.hu, h.φu], by rw [f1 v h.hv, h.φv], hinj', fun d hd => h.pos d (mem_filter.1 hd).1,
    fun d hd => h.hlab d (mem_filter.1 hd).1, fun d hd => h.hlg d (mem_filter.1 hd).1, ?_, ?_, fun d hd' y hy e' => ?_,
    fun d hd' e' y hy => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h1 : y ∈ V
    · exact ⟨e y, mem_union_right _ (by rw [hF]; exact mem_image_of_mem _ h1), f2 y h1⟩
    · rw [mV, not_and] at h1
      have h2 := h1 hy
      push_neg at h2
      obtain ⟨x, hx, e'⟩ := h2
      exact ⟨x, mem_union_left _ hx, by rw [f1 x hx, e']⟩
  · rw [erase_union_val hd h.hu, Multiset.map_add, hFv, Multiset.map_congr rfl fun x hx => f1 x (mem_of_mem_erase (mem_def.2 hx)),
      Multiset.map_congr (s := V.val) rfl fun y hy => f2 y (mem_def.2 hy), Multiset.map_id', hr, h.b1, fm lab fun _ _ => Iff.rfl]
    abel
  · rw [erase_union_val hd h.hv, Multiset.map_add, hFv,
      Multiset.map_congr rfl fun x hx => by rw [f1 x (mem_of_mem_erase (mem_def.2 hx)), f1 _ (h.cl x)],
      Multiset.map_congr (s := V.val) rfl fun y hy => by
        rw [f2 y (mem_def.2 hy), f1 _ (h.cl _), (he y (mem_def.2 hy)).2, hs2 y (mem_def.2 hy)], hln, h.b2,
      fm lg fun d hd => (hΔW d hd).1.symm]
    abel
  · obtain ⟨h1, h2⟩ := mem_filter.1 hd'
    rcases mem_union.1 hy with hy | hy
    · rw [f1 y hy] at e' ⊢; exact h.free d h1 y hy e'
    · have h3 := hFW y hy
      have h4 := (hΔW d h1).2 h2
      rcases e' with e' | e' <;> rw [e'] at h3
      · exact absurd h3 h4.1
      · exact absurd h3 h4.2
  · rcases mem_union.1 hy with hy | hy
    · rw [f1 y hy]; exact h.spill d (mem_filter.1 hd').1 e' y hy
    · have := (hW _ (hFW y hy)).2.1; omega
  · rcases mem_union.1 hy with hy | hy
    · rw [f1 y hy]; exact h.mid y hy
    · exact (hW _ (hFW y hy)).2.2
  · have h1 : (V.filter fun y => g y = φ x).card = (F.filter fun z => p z = x).card := by
      rw [hF, filter_image, card_image_of_injOn (e1.mono (filter_subset _ _))]
      congr 1; refine filter_congr fun y hy => ?_
      rw [(he y hy).2, ← hs2 y hy]
      exact ⟨fun e' => h.inj (hs1 y hy) hx e', fun e' => by rw [e']⟩
    rw [h1]; unfold demand
    rw [← card_union_of_disjoint]
    · congr 1; ext z
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or]
      constructor
      · rintro (⟨⟨h2, -⟩, h3⟩ | ⟨h2, h3⟩)
        · exact ⟨h2, h3⟩
        · exact ⟨fun h4 => disjoint_left.1 hd h4 h2, h3⟩
      · rintro ⟨h2, h3⟩
        by_cases h4 : z ∈ F
        · exact Or.inr ⟨h4, h3⟩
        · exact Or.inl ⟨⟨h2, h4⟩, h3⟩
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact (mem_filter.1 hz).2.1 (mem_union_right _ (mem_filter.1 hz').1)
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h' => disjoint_left.1 hd (h'.2 ▸ h.cl z) hx)

theorem State.graceful {G : SimpleGraph (Fin n)} (T₀ : Prune.Rooted G v) (h : State T₀.p u v C P φ Δ lab lg H) (huv : u ≠ v)
    (hPe : Even P) (hP0 : 0 < P) (hPn : P < n) (hlt : ∀ y ∈ C, φ y < n) (hlt' : ∀ d ∈ Δ, lg d = P + d → P + d < n)
    (heven : ∀ x ∈ C, x ≠ u → x ≠ v → Even (demand T₀.p C x)) {L B S J : ℕ} (Fs : Finset ℕ) (hL : 1 ≤ L) (hLP : L ∣ P)
    (hB : L ≤ B) (hJ : 1 ≤ J) (hFs : ∀ r ∈ Fs, r < L) (hsymm : ∀ r ∈ Fs, (L - r) % L ∈ Fs)
    (hO : (C.filter fun y => φ y % L ∈ Fs).card + (2 * Δ.card + 1) ≤ S)
    (hsite : ∀ x ∈ C, x ≠ u → demand T₀.p C x ≠ 0 → L ∣ φ x ∧ (φ x ≤ B ∨ (P ≤ φ x + B ∧ φ x ≤ P + B)))
    (hBP : B < P) (hdv : 2 * Δ.card + 1 ≤ demand T₀.p C v)
    (havg : ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ B), demand T₀.p C x + J * (2 * Δ.card + 1) ≤
      J * ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ B), demand T₀.p C x)
    (hslack : (∑ x ∈ C.erase u, demand T₀.p C x) + 20 * (J + 1) ^ 3 * (B + S + L) ≤ Fs.card * (P / L)) : Graceful G := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, E = univ.filter fun x => x ∉ C ∧ T₀.p x = v := ⟨_, rfl⟩
  have hEc : E.card = demand T₀.p C v := by rw [hE]; rfl
  have mE : ∀ x ∈ E, x ∉ C ∧ T₀.p x = v := fun x hx => by rw [hE] at hx; exact (mem_filter.1 hx).2
  obtain ⟨E', hE'E, φ', f1, f2, f3, f4, f5, f6⟩ := exists_fix T₀.p C h.hu h.hv (fun x _ _ => h.cl x) φ hPe hP0 h.φv h.inj Δ
    lab lg H h.pos h.hlab h.hlg h.b1 h.b2 h.free h.spill h.mid E mE (by omega)
  have hE'C : ∀ x ∈ E', x ∉ C := fun x hx => (mE x (hE'E hx)).1
  have dem1 : ∀ x ∈ C, x ≠ v → demand T₀.p (C ∪ E') x = demand T₀.p C x := fun x hx hxv => by
    unfold demand; congr 1
    refine filter_congr fun z _ => ?_
    rw [mem_union, not_or]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hxv (h.2.symm.trans (mE z (hE'E h')).2)⟩, h.2⟩⟩
  have dem2 : ∀ x ∈ E', demand T₀.p (C ∪ E') x = 0 := fun x hx =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h' => hE'C x hx (h'.2 ▸ h.cl z))
  have dem3 : demand T₀.p (C ∪ E') v = E.card - E'.card := by
    rw [← card_sdiff hE'E]; unfold demand; congr 1
    ext z
    rw [mem_filter, mem_sdiff, hE, mem_filter, mem_union, not_or]
    simp only [mem_univ, true_and]; tauto
  have hvE' : v ∉ E' := fun h' => hE'C v h' h.hv
  have hφ'v : φ' v = P := by rw [f1 v h.hv, h.φv]
  -- sums over `C ∪ E'`
  have sm : ∀ q : ℕ → Prop, ∀ _ : DecidablePred q, ∑ x ∈ ((C ∪ E').erase u).filter (fun x => q (φ' x)), demand T₀.p (C ∪ E') x =
      ∑ x ∈ (C.erase u).filter (fun x => q (φ x)), demand T₀.p (C ∪ E') x := fun q _ => by
    symm
    refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_erase.1 h1
      exact mem_filter.2 ⟨mem_erase.2 ⟨h3, mem_union_left _ h4⟩, by rw [f1 x h4]; exact h2⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      obtain ⟨h5, h6⟩ := mem_erase.1 h3
      rcases mem_union.1 h6 with h7 | h7
      · exact absurd (mem_filter.2 ⟨mem_erase.2 ⟨h5, h7⟩, by rw [← f1 x h7]; exact h4⟩) h2
      · exact dem2 x h7
  have dle : ∀ x ∈ C, demand T₀.p (C ∪ E') x ≤ demand T₀.p C x := fun x hx => by
    by_cases hxv : x = v
    · rw [hxv, dem3, ← hEc]; exact Nat.sub_le _ _
    · rw [dem1 x hx hxv]
  refine graceful_of_pack T₀ u (C ∪ E') (mem_union_left _ h.hu) (mem_union_left _ h.hv) (fun x => mem_union_left _ (h.cl x)) φ'
    (by rw [f1 u h.hu, h.φu]) hφ'v f2 (fun x hx => ?_) f3 (fun x hx hxu => ?_) (B := B) (S := S) (J := J) Fs hL hLP hB hJ hFs hsymm
    ?_ (fun x hx hxu h0 => ?_) ?_ ?_
  · rcases mem_union.1 hx with h1 | h1
    · rw [f1 x h1]; exact hlt x h1
    · rcases f6 x h1 with h2 | ⟨d, hd, h2, h3⟩
      · omega
      · rw [h3]; exact hlt' d hd h2
  · rcases mem_union.1 hx with h1 | h1
    · by_cases hxv : x = v
      · rw [hxv, dem3]; exact f5
      · rw [dem1 x h1 hxv]; exact heven x h1 hxu hxv
    · rw [dem2 x h1]; exact Even.zero
  · refine le_trans (le_trans (card_le_card (t := (C.filter fun y => φ y % L ∈ Fs) ∪ E') fun x hx => ?_) (card_union_le _ _))
      ((Nat.add_le_add_left f4 _).trans hO)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rcases mem_union.1 h1 with h3 | h3
    · exact mem_union_left _ (mem_filter.2 ⟨h3, by rw [← f1 x h3]; exact h2⟩)
    · exact mem_union_right _ h3
  · rcases mem_union.1 hx with h1 | h1
    · rw [f1 x h1]
      by_cases hxv : x = v
      · rw [hxv, h.φv]; exact ⟨hLP, Or.inr ⟨by omega, by omega⟩⟩
      · rw [dem1 x h1 hxv] at h0; exact hsite x h1 hxu h0
    · exact absurd (dem2 x h1) h0
  · rw [sm (· ≤ B) inferInstance, sm (fun m => ¬ m ≤ B) inferInstance]
    have hvH : v ∈ (C.erase u).filter (fun x => ¬ φ x ≤ B) := mem_filter.2 ⟨mem_erase.2 ⟨huv.symm, h.hv⟩, by rw [h.φv]; omega⟩
    have h1 : ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ B), demand T₀.p C x ≤
        ∑ x ∈ (C.erase u).filter (fun x => ¬ φ x ≤ B), demand T₀.p (C ∪ E') x + (2 * Δ.card + 1) := by
      have h9 : E.card ≤ E.card - E'.card + (2 * Δ.card + 1) := by omega
      rw [← add_sum_erase _ _ hvH, ← add_sum_erase _ _ hvH, dem3, ← hEc,
        sum_congr rfl fun x hx => dem1 x (mem_of_mem_erase (mem_filter.1 (mem_of_mem_erase hx)).1) (ne_of_mem_erase hx)]
      exact (Nat.add_le_add_right h9 _).trans (le_of_eq (by ring))
    have h2 : ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ B), demand T₀.p (C ∪ E') x ≤
        ∑ x ∈ (C.erase u).filter (fun x => φ x ≤ B), demand T₀.p C x :=
      sum_le_sum fun x hx => dle x (mem_of_mem_erase (mem_filter.1 hx).1)
    have h3 := Nat.mul_le_mul_left J h1
    rw [Nat.mul_add] at h3
    omega
  · have h1 := sm (fun _ => True) inferInstance
    rw [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial] at h1
    rw [h1]
    exact (Nat.add_le_add_right (sum_le_sum fun x hx => dle x (mem_of_mem_erase hx)) _).trans hslack

end LargeTrees.ManyLeaves

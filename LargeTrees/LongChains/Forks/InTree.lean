import LargeTrees.LongChains.Tree.RepeatedStripping

/-! Forks (three-arm trees) in the actual tree. -/

noncomputable section

namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- `f 0, …, f r` is a walk that never turns back. -/
def Arm (G : SimpleGraph (Fin n)) (r : ℕ) (f : ℕ → Fin n) : Prop := (∀ i < r, G.Adj (f i) (f (i+1))) ∧ ∀ i, i + 2 ≤ r → f i ≠ f (i+2)

private def armWalk (f : ℕ → Fin n) :
    ∀ r : ℕ, (∀ i < r, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f r)
  | 0, _ => .nil
  | r + 1, h =>
    (armWalk f r (fun i hi => h i (Nat.lt_succ_of_lt hi))).concat (h r (Nat.lt_succ_self r))

private lemma armWalk_length (f : ℕ → Fin n) :
    ∀ (r : ℕ) (h : ∀ i < r, G.Adj (f i) (f (i + 1))), (armWalk f r h).length = r
  | 0, _ => rfl
  | r + 1, h => by
    change ((armWalk f r (fun i hi => h i (Nat.lt_succ_of_lt hi))).concat
      (h r (Nat.lt_succ_self r))).length = r + 1
    rw [SimpleGraph.Walk.length_concat, armWalk_length]

private lemma armWalk_getVert (f : ℕ → Fin n) :
    ∀ (r : ℕ) (h : ∀ i < r, G.Adj (f i) (f (i + 1))) {i : ℕ}, i ≤ r →
      (armWalk f r h).getVert i = f i
  | 0, _, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | r + 1, h, i, hi => by
    rcases eq_or_lt_of_le hi with rfl | hi'
    · have hlen := armWalk_length f (r + 1) h
      have hgv := SimpleGraph.Walk.getVert_length (armWalk f (r + 1) h)
      rw [hlen] at hgv
      exact hgv
    · have hir : i ≤ r := Nat.lt_succ_iff.1 hi'
      change ((armWalk f r (fun j hj => h j (Nat.lt_succ_of_lt hj))).concat
        (h r (Nat.lt_succ_self r))).getVert i = f i
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append, armWalk_length]
      split_ifs with hlt
      · exact armWalk_getVert f r _ hir
      · have heq : i = r := by omega
        subst heq
        rw [Nat.sub_self, SimpleGraph.Walk.getVert_zero]

private lemma arm_prepend {r : ℕ} {a : Fin n} {h : ℕ → Fin n}
    (hh : Arm G r h) (hadj : G.Adj a (h 0)) (hne : 1 ≤ r → a ≠ h 1) :
    Arm G (r + 1) (fun k => match k with | 0 => a | j + 1 => h j) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · cases i with
    | zero => exact hadj
    | succ k => exact hh.1 k (by omega)
  · cases i with
    | zero => exact hne (by omega)
    | succ k => exact hh.2 k (by omega)

private lemma armWalk_isPath (hG : G.IsTree) (f : ℕ → Fin n) :
    ∀ (r : ℕ) (h : Arm G r f), (armWalk f r h.1).IsPath
  | 0, _ => SimpleGraph.Walk.IsPath.nil
  | 1, h => by
    have h1 : armWalk f 1 h.1 =
        SimpleGraph.Walk.cons (h.1 0 (Nat.zero_lt_succ 0)) SimpleGraph.Walk.nil := rfl
    rw [h1]
    exact SimpleGraph.Walk.IsPath.of_adj (h.1 0 (Nat.zero_lt_succ 0))
  | k + 2, h => by
    have hr1 : Arm G (k + 1) f :=
      ⟨fun i hi => h.1 i (Nat.lt_succ_of_lt hi), fun i hi => h.2 i (Nat.le_succ_of_le hi)⟩
    have ih := armWalk_isPath hG f (k + 1) hr1
    have hadj : G.Adj (f (k + 1)) (f (k + 2)) := h.1 (k + 1) (Nat.lt_succ_self (k + 1))
    change ((armWalk f (k + 1) hr1.1).concat hadj).IsPath
    rw [← SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.reverse_concat,
      SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_reverse_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse]
    refine ⟨ih, fun hmem => ?_⟩
    let q := (armWalk f (k + 1) hr1.1).dropUntil (f (k + 2)) hmem
    have hq : q.IsPath := ih.dropUntil hmem
    have hq_eq : q = SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil :=
      Subtype.ext_iff.1 (hG.IsAcyclic.path_unique ⟨q, hq⟩
        ⟨SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil,
          SimpleGraph.Walk.IsPath.of_adj hadj.symm⟩)
    have hp_pen1 : (armWalk f (k + 1) hr1.1).penultimate = f k := by
      change ((armWalk f k (fun j hj => hr1.1 j (Nat.lt_succ_of_lt hj))).concat
        (hr1.1 k (Nat.lt_succ_self k))).penultimate = f k
      exact SimpleGraph.Walk.penultimate_concat _ _
    have hp_pen2 : (armWalk f (k + 1) hr1.1).penultimate = f (k + 2) := by
      have hp_spec : armWalk f (k + 1) hr1.1 =
          ((armWalk f (k + 1) hr1.1).takeUntil (f (k + 2)) hmem).concat hadj.symm := by
        rw [SimpleGraph.Walk.concat_eq_append, ← hq_eq]
        exact ((armWalk f (k + 1) hr1.1).take_spec hmem).symm
      rw [hp_spec]
      exact SimpleGraph.Walk.penultimate_concat _ _
    exact h.2 k (by omega) (hp_pen1.symm.trans hp_pen2)

theorem Arm.inj (hG : G.IsTree) {r : ℕ} {f : ℕ → Fin n} (h : Arm G r f) : ∀ i ≤ r, ∀ j ≤ r, f i = f j → i = j := by
  intro i hi j hj hij
  have hp := armWalk_isPath hG f r h
  have hlen := armWalk_length f r h.1
  have hvi := armWalk_getVert f r h.1 hi
  have hvj := armWalk_getVert f r h.1 hj
  exact hp.getVert_injOn (by simp [hlen, hi]) (by simp [hlen, hj]) (hvi.trans (hij.trans hvj.symm))

private lemma arm_concat {ℓ r : ℕ} {h g : ℕ → Fin n} (hℓ : 1 ≤ ℓ)
    (hh : Arm G ℓ h) (hg : Arm G r g) (hjoin : h ℓ = g 0)
    (hnb : 1 ≤ r → g 1 ≠ h (ℓ - 1)) :
    Arm G (ℓ + r) (fun k => if k ≤ ℓ then h k else g (k - ℓ)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    split_ifs with h1 h2
    · exact hh.1 i (by omega)
    · have heq : i = ℓ := by omega
      subst heq
      rw [hjoin, show i + 1 - i = 1 by omega]
      exact hg.1 0 (by omega)
    · omega
    · rw [show i + 1 - ℓ = (i - ℓ) + 1 by omega]
      exact hg.1 (i - ℓ) (by omega)
  · dsimp only
    split_ifs with h1 h2
    · exact hh.2 i (by omega)
    · by_cases hiℓ : i = ℓ
      · subst hiℓ
        rw [hjoin, show i + 2 - i = 2 by omega]
        exact hg.2 0 (by omega)
      · have hi1 : i = ℓ - 1 := by omega
        rw [hi1, show ℓ - 1 + 2 - ℓ = 1 by omega]
        exact (hnb (by omega)).symm
    · omega
    · rw [show i + 2 - ℓ = (i - ℓ) + 2 by omega]
      exact hg.2 (i - ℓ) (by omega)

theorem Arm.two (hG : G.IsTree) {r : ℕ} {f g : ℕ → Fin n} (hf : Arm G r f) (hg : Arm G r g) (h0 : f 0 = g 0) (h1 : f 1 ≠ g 1) :
    ∀ i ≤ r, ∀ j ≤ r, f i = g j → i = 0 ∧ j = 0 := by
  intro i hi j hj hij
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · omega
  · let f' : ℕ → Fin n := fun k => f (r - k)
    have hf' : Arm G r f' := by
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · dsimp only [f']
        rw [show r - k = (r - (k + 1)) + 1 by omega]
        exact (hf.1 (r - (k + 1)) (by omega)).symm
      · dsimp only [f']
        rw [show r - k = (r - (k + 2)) + 2 by omega]
        exact (hf.2 (r - (k + 2)) (by omega)).symm
    have hjoin : f' r = g 0 := by
      dsimp only [f']
      rw [Nat.sub_self, h0]
    have hnb : 1 ≤ r → g 1 ≠ f' (r - 1) := fun _ => by
      dsimp only [f']
      rw [show r - (r - 1) = 1 by omega]
      exact h1.symm
    have harm := arm_concat (Nat.succ_le_of_lt hr) hf' hg hjoin hnb
    have ha : (fun k => if k ≤ r then f' k else g (k - r)) (r - i) = f i := by
      dsimp only
      rw [if_pos (Nat.sub_le r i)]
      dsimp only [f']
      rw [show r - (r - i) = i by omega]
    have hb : (fun k => if k ≤ r then f' k else g (k - r)) (r + j) = g j := by
      dsimp only
      split_ifs with hle
      · have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [f']
        rw [show r - (r + 0) = 0 by omega, h0]
      · rw [show r + j - r = j by omega]
    have heq := Arm.inj hG harm (r - i) (by omega) (r + j) (by omega) (ha.trans (hij.trans hb.symm))
    omega

private lemma arm_mono {r s : ℕ} {f : ℕ → Fin n} (hrs : r ≤ s) (h : Arm G s f) : Arm G r f :=
  ⟨fun i hi => h.1 i (lt_of_lt_of_le hi hrs), fun i hi => h.2 i (le_trans hi hrs)⟩

private lemma run_arm {a b u : Fin n} (hr : Run G a b u) :
    G.Adj a b → ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ h : ℕ → Fin n, h 0 = a ∧ h 1 = b ∧ h ℓ = u ∧ Arm G ℓ h := by
  induction hr with
  | @here a b hdeg =>
    intro hab
    refine ⟨1, le_rfl, fun k => match k with | 0 => a | _ + 1 => b, rfl, rfl, rfl, ?_⟩
    refine ⟨fun i hi => ?_, fun i hi => by omega⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact hab
  | @next a b c u _ hbc hca _ ih =>
    intro hab
    obtain ⟨ℓ, hℓ, h, hh0, hh1, hhℓ, harm⟩ := ih hbc
    refine ⟨ℓ + 1, by omega, fun k => match k with | 0 => a | j + 1 => h j, rfl, hh0, hhℓ, ?_⟩
    exact arm_prepend harm (by rw [hh0]; exact hab) (fun _ => by rw [hh1]; exact hca.symm)

theorem strip_arm (r : ℕ) {v : Fin n} (hv : v ∈ (strip G)^[r] (skel G)) (a : Fin n) :
    ∃ f : ℕ → Fin n, f 0 = v ∧ Arm G r f ∧ (1 ≤ r → f 1 ≠ a) := by
  induction r generalizing v a with
  | zero =>
    exact ⟨fun _ => v, rfl, ⟨fun _ hi => by omega, fun _ hi => by omega⟩, fun hr => by omega⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at hv
    set T := (strip G)^[r] (skel G)
    unfold LargeTrees.LongChains.strip at hv
    simp only [mem_filter] at hv
    obtain ⟨_, hcard⟩ := hv
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
      Finset.one_lt_card.1 (by omega : 1 < (nbs G v ∩ T).card)
    rw [mem_inter] at hu₁ hu₂
    obtain ⟨w₁, hvw₁, hrun₁⟩ := mem_nbs.1 hu₁.1
    obtain ⟨w₂, hvw₂, hrun₂⟩ := mem_nbs.1 hu₂.1
    have hwne : w₁ ≠ w₂ := fun hweq => by
      subst hweq
      exact hu₁₂ (hrun₁.det hvw₁ hrun₂)
    obtain ⟨u, huT, w, hvw, hrun, hwa⟩ :
        ∃ u ∈ T, ∃ w, G.Adj v w ∧ Run G v w u ∧ w ≠ a := by
      by_cases hw1a : w₁ = a
      · exact ⟨u₂, hu₂.2, w₂, hvw₂, hrun₂, fun h => hwne (hw1a.trans h.symm)⟩
      · exact ⟨u₁, hu₁.2, w₁, hvw₁, hrun₁, hw1a⟩
    obtain ⟨ℓ, hℓ, h, hh0, hh1, hhℓ, harm⟩ := run_arm hrun hvw
    obtain ⟨g, hg0, hgram, hg1⟩ := ih huT (h (ℓ - 1))
    refine ⟨fun k => if k ≤ ℓ then h k else g (k - ℓ), ?_, ?_, ?_⟩
    · dsimp only
      rw [if_pos (Nat.zero_le ℓ), hh0]
    · exact arm_mono (by omega : r + 1 ≤ ℓ + r) (arm_concat hℓ harm hgram (hhℓ.trans hg0.symm) hg1)
    · intro _
      dsimp only
      rw [if_pos hℓ, hh1]
      exact hwa

/-- A centre `v` with two arms of `r` edges and a third neighbour. -/
structure IsFork (G : SimpleGraph (Fin n)) (r : ℕ) (v : Fin n) (f g : ℕ → Fin n) (t : Fin n) : Prop where
  f0 : f 0 = v
  g0 : g 0 = v
  armf : Arm G r f
  armg : Arm G r g
  sep : ∀ i ≤ r, ∀ j ≤ r, f i = g j → i = 0 ∧ j = 0
  adj : G.Adj v t
  tf : ∀ i ≤ r, f i ≠ t
  tg : ∀ i ≤ r, g i ≠ t

private lemma arm_avoid (hG : G.IsTree) {r : ℕ} {f : ℕ → Fin n}
    (hf : Arm G r f) {t : Fin n} (hadj : G.Adj t (f 0)) (hne : t ≠ f 1) :
    ∀ i ≤ r, f i ≠ t := by
  have harm := arm_prepend hf hadj (fun _ => hne)
  intro i hi hit
  have heq := Arm.inj hG harm (i + 1) (by omega) 0 (by omega) hit
  omega

theorem exists_fork (hG : G.IsTree) {r : ℕ} (hr : 1 ≤ r) {v : Fin n} (hv : v ∈ (strip G)^[r] (skel G)) : ∃ f g t, IsFork G r v f g t := by
  obtain ⟨f, hf0, harmf, _⟩ := strip_arm r hv v
  obtain ⟨g, hg0, harmg, hg1⟩ := strip_arm r hv (f 1)
  have hfg1 : f 1 ≠ g 1 := (hg1 hr).symm
  have hsep : ∀ i ≤ r, ∀ j ≤ r, f i = g j → i = 0 ∧ j = 0 :=
    Arm.two hG harmf harmg (hf0.trans hg0.symm) hfg1
  have hv_skel : v ∈ skel G := (strip_iter hG r).1 hv
  have hv_deg : G.degree v ≠ 2 := (mem_filter.1 hv_skel).2
  have hadjf1 : G.Adj v (f 1) := by
    have h := harmf.1 0 (by omega)
    rwa [hf0] at h
  have hadjg1 : G.Adj v (g 1) := by
    have h := harmg.1 0 (by omega)
    rwa [hg0] at h
  have hsub : ({f 1, g 1} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    exacts [hadjf1, hadjg1]
  have h2le : 2 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hfg1]
    exact card_le_card hsub
  have hlt : ({f 1, g 1} : Finset (Fin n)).card < (G.neighborFinset v).card := by
    rw [card_pair hfg1, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨t, ht_nbr, ht_not⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
  have hadjt : G.Adj v t := (G.mem_neighborFinset v t).1 ht_nbr
  simp only [mem_insert, mem_singleton, not_or] at ht_not
  have htf : ∀ i ≤ r, f i ≠ t :=
    arm_avoid hG harmf (by rw [hf0]; exact hadjt.symm) ht_not.1
  have htg : ∀ i ≤ r, g i ≠ t :=
    arm_avoid hG harmg (by rw [hg0]; exact hadjt.symm) ht_not.2
  exact ⟨f, g, t, ⟨hf0, hg0, harmf, harmg, hsep, hadjt, htf, htg⟩⟩

end LargeTrees.LongChains

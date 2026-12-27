import LargeTrees.LongChains.Tree.LightCut

/-!
# Class 4: the cut and its components

`par i`: unit above `i` (`none`: on the start). `att i`: `i` hangs on the first site `x`, a vertex of the start. `res`: whole branches of `x`, kept out of the cut.
**`cut4`**: `cut_close` with `x` as a further cut point and without `res`. **`top_ex`**: `tp i`, the top of the component of `i`; outside `res` a component has at most `M` units.
**`pick_sites`**: a minimal family of sites with enough contacts. **`pick4`**: contacts and greedy units.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {ι : Type}

/-- Tops of components. -/
theorem top_ex (par : ι → Option ι) (rk : ι → ℕ) (hr : ∀ i j, par i = some j → rk j < rk i) (cut : Finset ι) :
    ∃ tp : ι → ι, (∀ i, (∀ j, par i = some j → j ∈ cut) → tp i = i) ∧ ∀ i j, par i = some j → j ∉ cut → tp i = tp j := by
  let R : ∀ i : ι, (∀ j, rk j < rk i → ι) → ι := fun i ih => if h : ∃ j, par i = some j ∧ j ∉ cut then ih h.choose (hr _ _ h.choose_spec.1) else i
  let c : ι → ι := (measure rk).wf.fix R
  have hc : ∀ i, c i = R i fun j _ => c j := fun i => (measure rk).wf.fix_eq R i
  refine ⟨c, fun i h => ?_, fun i j h h' => ?_⟩
  · rw [hc]; exact dif_neg fun ⟨j, h1, h2⟩ => h2 (h j h1)
  · have ex : ∃ j, par i = some j ∧ j ∉ cut := ⟨j, h, h'⟩
    have e : ex.choose = j := Option.some.inj (ex.choose_spec.1.symm.trans h)
    rw [hc]; show (if h : ∃ j, par i = some j ∧ j ∉ cut then c h.choose else i) = _
    rw [dif_pos ex, e]

section tops
variable {par : ι → Option ι} {rk : ι → ℕ} (hr : ∀ i j, par i = some j → rk j < rk i) {cut : Finset ι} {tp : ι → ι} (h1 : ∀ i, (∀ j, par i = some j → j ∈ cut) → tp i = i) (h2 : ∀ i j, par i = some j → j ∉ cut → tp i = tp j)
include hr h1 h2

/-- What holds at the top and goes down inside the component holds everywhere in it; `P` relates a unit and its top. -/
theorem tp_ind {P : ι → ι → Prop} (h0 : ∀ i, (∀ j, par i = some j → j ∈ cut) → P i i) (hs : ∀ i j t, par i = some j → j ∉ cut → P j t → P i t) : ∀ i, P i (tp i) := by
  suffices h : ∀ n i, rk i = n → P i (tp i) from fun i => h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    by_cases h : ∃ j, par i = some j ∧ j ∉ cut
    · obtain ⟨j, h3, h4⟩ := h
      rw [h2 i j h3 h4]; exact hs i j _ h3 h4 (ih _ (hi ▸ hr i j h3) j rfl)
    · have h3 : ∀ j, par i = some j → j ∈ cut := fun j hj => by_contra fun h4 => h ⟨j, hj, h4⟩
      rw [h1 i h3]; exact h0 i h3

theorem tp_par (i : ι) : ∀ j, par (tp i) = some j → j ∈ cut := tp_ind hr h1 h2 (P := fun _ t => ∀ j, par t = some j → j ∈ cut) (fun _ h => h) (fun _ _ _ _ _ h => h) i
theorem tp_tp (i : ι) : tp (tp i) = tp i := h1 _ (tp_par hr h1 h2 i)
theorem tp_not {i : ι} (hi : i ∉ cut) : tp i ∉ cut := tp_ind hr h1 h2 (P := fun i t => i ∉ cut → t ∉ cut) (fun _ _ h => h) (fun _ _ _ _ h h' _ => h' h) i hi
end tops

/-- **The cut.** -/
theorem cut4 {β : ℝ} (hβ : 0 < β) : ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] (par : ι → Option ι) (rk : ι → ℕ), (∀ i j, par i = some j → rk j < rk i) → ∀ (att : ι → Prop), (∀ i, att i → par i = none) →
    ∀ (seed res : Finset ι), (∀ i j, par i = some j → (i ∈ res ↔ j ∈ res)) → Disjoint seed res →
      ∃ cut : Finset ι, seed ⊆ cut ∧ Disjoint cut res ∧ (cut.card : ℝ) ≤ 2*(seed.card + 1) + β*(Fintype.card ι + 1) + 1 ∧
        (∀ i ∉ cut, ∀ j ∈ cut, ∀ j' ∈ cut, (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j') ∧ (∀ i ∉ cut, att i → ∀ j ∈ cut, par j ≠ some i) ∧
        ∀ tp : ι → ι, (∀ i, (∀ j, par i = some j → j ∈ cut) → tp i = i) → (∀ i j, par i = some j → j ∉ cut → tp i = tp j) → ∀ t, (univ.filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = t).card ≤ M := by
  obtain ⟨M, hM⟩ := cut_close hβ
  refine ⟨M, fun {ι} _ par rk hr att ha seed res hres hd => ?_⟩
  let par' : Option {i // i ∉ res} → Option (Option {i // i ∉ res}) := fun a => a.elim none fun i => if att i.1 then some none else (par i.1).bind fun j => if h : j ∉ res then some (some ⟨j, h⟩) else none
  have p1 : ∀ i (hi : i ∉ res), att i → par' (some ⟨i, hi⟩) = some none := fun i hi h => if_pos h
  have p2 : ∀ i (hi : i ∉ res) j (hj : j ∉ res), par i = some j → par' (some ⟨i, hi⟩) = some (some ⟨j, hj⟩) := fun i hi j hj h => by
    show (if att i then some none else (par i).bind fun j => if h : j ∉ res then some (some (⟨j, h⟩ : {i // i ∉ res})) else none) = _
    rw [if_neg (fun h' => by rw [ha i h'] at h; cases h), h]
    show (if h : j ∉ res then some (some (⟨j, h⟩ : {i // i ∉ res})) else none) = _
    exact dif_pos hj
  have p3 : ∀ a b, par' a = some b → ∃ i, ∃ hi : i ∉ res, a = some ⟨i, hi⟩ ∧ (b = none ∨ ∃ j, ∃ hj : j ∉ res, b = some ⟨j, hj⟩ ∧ par i = some j) := fun a b h => by
    rcases a with _ | ⟨i, hi⟩
    · cases h
    refine ⟨i, hi, rfl, ?_⟩
    have h : (if att i then some none else (par i).bind fun j => if h : j ∉ res then some (some ⟨j, h⟩) else none) = some b := h
    split_ifs at h with h1
    · exact .inl (Option.some.inj h).symm
    · obtain ⟨j, h2, h3⟩ := Option.bind_eq_some.1 h
      split_ifs at h3 with h4
      exact .inr ⟨j, h4, (Option.some.inj h3).symm, h2⟩
  obtain ⟨X, x1, x2, x3, pc, x4, x5⟩ := hM par' (fun a => a.elim 0 fun i => rk i.1 + 1) (fun a b h => by
    obtain ⟨i, hi, rfl, rfl | ⟨j, hj, rfl, h2⟩⟩ := p3 a b h
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (hr i j h2)) (insert none (univ.filter fun a => ∃ i, ∃ hi : i ∉ res, a = some ⟨i, hi⟩ ∧ i ∈ seed))
  have x0 : none ∈ X := x1 (mem_insert_self _ _)
  have x5' : ∀ p, (univ.filter fun i => i ∉ X ∧ pc i = p).card ≤ M := fun p => by convert x5 p
  obtain ⟨cut, hcut⟩ : ∃ cut : Finset ι, cut = univ.filter fun i => ∃ hi : i ∉ res, some ⟨i, hi⟩ ∈ X := ⟨_, rfl⟩
  have mc : ∀ {i}, i ∈ cut ↔ ∃ hi : i ∉ res, some ⟨i, hi⟩ ∈ X := fun {i} => by rw [hcut]; simp
  have mn : ∀ {i} (hi : i ∉ res), i ∉ cut → some ⟨i, hi⟩ ∉ X := fun hi h h' => h (mc.2 ⟨hi, h'⟩)
  have nb : ∀ {i j} (hi : i ∉ res) (hj : j ∉ res), (par i = some j ∨ par j = some i) → (par' (some ⟨i, hi⟩) = some (some ⟨j, hj⟩) ∨ par' (some ⟨j, hj⟩) = some (some ⟨i, hi⟩)) := fun hi hj h => h.imp (p2 _ hi _ hj) (p2 _ hj _ hi)
  have rr : ∀ {i j}, (par i = some j ∨ par j = some i) → j ∉ res → i ∉ res := fun {i j} h hj hi => hj (h.elim (fun h => (hres i j h).1 hi) fun h => (hres j i h).2 hi)
  refine ⟨cut, fun i hi => ?_, disjoint_left.2 fun i hi hi' => (mc.1 hi).1 hi', ?_, fun i hi j hj j' hj' h h' => ?_, fun i hi h j hj h' => ?_, fun tp t1 t2 t => ?_⟩
  · have hr' := disjoint_left.1 hd hi
    exact mc.2 ⟨hr', x1 (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, i, hr', rfl, hi⟩))⟩
  · have c1 : cut.card ≤ X.card := card_le_card_of_injOn (fun i => if h : i ∉ res then some ⟨i, h⟩ else none) (fun i hi => by
        obtain ⟨g1, g2⟩ := mc.1 hi; dsimp only; rw [dif_pos g1]; exact g2) fun i hi j hj h => by
        dsimp only at h; rw [dif_pos (mc.1 (mem_coe.1 hi)).1, dif_pos (mc.1 (mem_coe.1 hj)).1] at h
        exact congrArg Subtype.val (Option.some.inj h)
    have c2 : (insert none (univ.filter fun a : Option {i // i ∉ res} => ∃ i, ∃ hi : i ∉ res, a = some ⟨i, hi⟩ ∧ i ∈ seed)).card ≤ seed.card + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_le_card (t := seed.image fun i => if h : i ∉ res then some ⟨i, h⟩ else none) fun a h => ?_).trans card_image_le
      obtain ⟨-, i, hi, rfl, h1⟩ := mem_filter.1 h
      exact mem_image.2 ⟨i, h1, dif_pos hi⟩
    have c3 : Fintype.card (Option {i // i ∉ res}) ≤ Fintype.card ι + 1 := by rw [Fintype.card_option]; exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
    have c1 : (cut.card : ℝ) ≤ X.card := by exact_mod_cast c1
    have c2 : ((insert none (univ.filter fun a : Option {i // i ∉ res} => ∃ i, ∃ hi : i ∉ res, a = some ⟨i, hi⟩ ∧ i ∈ seed)).card : ℝ) ≤ seed.card + 1 := by exact_mod_cast c2
    have c3 : β*(Fintype.card (Option {i // i ∉ res}) : ℝ) ≤ β*(Fintype.card ι + 1) := mul_le_mul_of_nonneg_left (by exact_mod_cast c3) hβ.le
    linarith
  · obtain ⟨g1, g2⟩ := mc.1 hj; obtain ⟨g3, g4⟩ := mc.1 hj'
    have g5 := rr h g1
    have := x3 _ (mn g5 hi) _ g2 _ g4 (nb g5 g1 h) (nb g5 g3 h')
    exact congrArg Subtype.val (Option.some.inj this)
  · obtain ⟨g1, g2⟩ := mc.1 hj
    have g5 := rr (.inr h') g1
    have := x3 _ (mn g5 hi) _ g2 _ x0 (nb g5 g1 (.inr h')) (.inl (p1 i g5 h))
    cases this
  · -- components
    have key : ∀ i, i ∉ cut → ∀ hi : i ∉ res, ∃ ht : tp i ∉ res, pc (some ⟨i, hi⟩) = pc (some ⟨tp i, ht⟩) :=
      tp_ind hr t1 t2 (P := fun i t => i ∉ cut → ∀ hi : i ∉ res, ∃ ht : t ∉ res, pc (some ⟨i, hi⟩) = pc (some ⟨t, ht⟩)) (fun _ _ _ hi => ⟨hi, rfl⟩) fun i j t h h' ih hi hi' => by
        have hj : j ∉ res := fun h'' => hi' ((hres i j h).2 h'')
        obtain ⟨g1, g2⟩ := ih h' hj
        exact ⟨g1, (x4 _ (mn hi' hi) _ (mn hj h') (p2 i hi' j hj h)).trans g2⟩
    by_cases ht : t ∉ res
    · refine le_trans (card_le_card_of_injOn (fun i => if h : i ∉ res then some ⟨i, h⟩ else none) (fun i hi => ?_) fun i hi j hj h => ?_) (x5' (pc (some ⟨t, ht⟩)))
      · obtain ⟨g1, g2, rfl⟩ := (mem_filter.1 hi).2
        obtain ⟨g3, g4⟩ := key i g1 g2
        dsimp only; rw [dif_pos g2]; exact mem_filter.2 ⟨mem_univ _, mn g2 g1, g4⟩
      · dsimp only at h
        rw [dif_pos (mem_filter.1 (mem_coe.1 hi)).2.2.1, dif_pos (mem_filter.1 (mem_coe.1 hj)).2.2.1] at h
        exact congrArg Subtype.val (Option.some.inj h)
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ ⟨g1, g2, g3⟩ => ht (g3 ▸ (key i g1 g2).1))]; exact Nat.zero_le _

/-- **Sites.** A minimal family with at least `T` contacts, at most `T` counted at each site. -/
theorem pick_sites {α : Type} (l : α → ℕ) (Q : Finset α) {T : ℕ} (h : T ≤ ∑ s ∈ Q, l s) : ∃ P ⊆ Q, T ≤ ∑ s ∈ P, min (l s) T ∧ ∀ s ∈ P, ∑ s ∈ P, min (l s) T ≤ T + min (l s) T := by
  have h0 : T ≤ ∑ s ∈ Q, min (l s) T := by
    by_cases h1 : ∃ s ∈ Q, T ≤ l s
    · obtain ⟨s, h1, h2⟩ := h1
      exact (le_of_eq (min_eq_right h2).symm).trans (single_le_sum (f := fun s => min (l s) T) (fun _ _ => Nat.zero_le _) h1)
    · push_neg at h1
      rwa [sum_congr rfl fun s hs => min_eq_left (h1 s hs).le]
  obtain ⟨P, hP, hm⟩ := exists_min_image (Q.powerset.filter fun P => T ≤ ∑ s ∈ P, min (l s) T) card ⟨Q, mem_filter.2 ⟨mem_powerset_self _, h0⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  refine ⟨P, mem_powerset.1 h1, h2, fun s hs => ?_⟩
  have h3 : ∑ s ∈ P.erase s, min (l s) T < T := by
    by_contra h4
    have h5 := hm (P.erase s) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 h1)), not_lt.1 h4⟩)
    have := card_erase_lt_of_mem hs; omega
  rw [← sum_erase_add _ _ hs]; omega

section pick
variable [Fintype ι] (par : ι → Option ι) (att : ι → Prop) (cut res : Finset ι) (tp : ι → ι)

/-- The site above the component of `i`: `some none` is the vertex `x` of the start, `some (some y)` the cut unit `y`. -/
def cSite (i : ι) : Option (Option ι) := if att (tp i) then some none else (par (tp i)).map some
/-- Units below the site `s`. -/
def cWt (s : Option ι) : ℕ := (univ.filter fun i => i ∉ cut ∧ cSite par att tp i = some s).card
/-- Tops of the small components below `s`: possible contacts. -/
def cLight (Δ : ℕ) (s : Option ι) : Finset ι := univ.filter fun t => t ∉ cut ∧ tp t = t ∧ cSite par att tp t = some s ∧ (t ∈ res ∨ (univ.filter fun i => i ∉ cut ∧ tp i = t).card ≤ Δ)

variable {par att cut res tp}

theorem cLight_wt {Δ : ℕ} (s : Option ι) : (cLight par att cut res tp Δ s).card ≤ cWt par att cut tp s :=
  card_le_card fun t ht => by obtain ⟨-, h1, -, h2, -⟩ := mem_filter.1 ht; exact mem_filter.2 ⟨mem_univ _, h1, h2⟩

theorem cWt_sum : ∑ s, cWt par att cut tp s ≤ Fintype.card ι := by
  unfold cWt
  rw [← card_biUnion fun s _ s' _ hne => disjoint_left.2 fun i hi hi' => hne (Option.some.inj ((mem_filter.1 hi).2.2.symm.trans (mem_filter.1 hi').2.2))]
  exact card_le_univ _

/-- **Contacts and greedy units.** `Q`: possible sites; `s₀`: first site. `K s`: contacts at `s`. `Na`: greedy units: components of the contacts, all components below the sites in `Mid` and below and above the chosen sites that are not in `Big`. -/
theorem pick4 {rk : ι → ℕ} (hr : ∀ i j, par i = some j → rk j < rk i) (h1 : ∀ i, (∀ j, par i = some j → j ∈ cut) → tp i = i) (h2 : ∀ i j, par i = some j → j ∉ cut → tp i = tp j)
    (hres : ∀ i j, par i = some j → (i ∈ res ↔ j ∈ res)) {M Δ B T D₀ : ℕ} {ρ : ℝ} (hM : ∀ t, (univ.filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = t).card ≤ M)
    (Big Mid : Option ι → Prop) (Q : Finset (Option ι)) (s₀ : Option ι) (B0 : 1 ≤ B) (hBT : B ≤ T) (hQ : T ≤ ∑ s ∈ Q, (cLight par att cut res tp Δ s).card) (hQB : ∀ s ∈ Q, B ≤ (cLight par att cut res tp Δ s).card)
    (hQρ : ∀ s ∈ Q, ρ*cWt par att cut tp s ≤ (cLight par att cut res tp Δ s).card) (hB : ∀ s, ¬ Big s → cWt par att cut tp s ≤ D₀) (hD : D₀ ≤ T) :
    ∃ (P : Finset (Option ι)) (K : Option ι → Finset ι) (Na : Finset ι), P ⊆ Q ∧ s₀ ∉ P ∧ (∀ s, K s ⊆ cLight par att cut res tp Δ s) ∧ (∀ s, (K s).card = min (cLight par att cut res tp Δ s).card T) ∧ T ≤ ∑ s ∈ insert s₀ P, (K s).card ∧ P.card*B ≤ 2*T ∧
      ρ*(∑ s ∈ P.filter (fun s => ¬ Big s), cWt par att cut tp s : ℕ) ≤ 2*T ∧ (∀ i ∈ Na, i ∉ cut) ∧ (∀ i ∉ cut, (i ∈ Na ↔ tp i ∈ Na)) ∧ (∀ s ∈ insert s₀ P, ∀ t ∈ K s, t ∈ Na) ∧ (∀ s, Mid s → ∀ i ∉ cut, cSite par att tp i = some s → i ∈ Na) ∧
      (∀ s ∈ P, ¬ Big s → ∀ i ∉ cut, cSite par att tp i = some s → i ∈ Na) ∧ (∀ y, some y ∈ P → ¬ Big (some y) → ∀ j ∉ cut, par y = some j → j ∈ Na) ∧
      Na.card ≤ res.card + 3*T*Δ + ∑ s ∈ univ.filter Mid, cWt par att cut tp s + ∑ s ∈ P.filter (fun s => ¬ Big s), cWt par att cut tp s + P.card*M := by
  obtain ⟨l, hl⟩ : ∃ l : Option ι → ℕ, l = fun s => (cLight par att cut res tp Δ s).card := ⟨_, rfl⟩
  have hl' : ∀ s, (cLight par att cut res tp Δ s).card = l s := fun s => by rw [hl]
  simp only [hl'] at hQ hQB hQρ ⊢
  obtain ⟨P', p1, p2, p3⟩ := pick_sites l Q hQ
  have p4 : ∑ s ∈ P', min (l s) T ≤ 2*T := by
    rcases P'.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp
    · have := p3 s hs; have := min_le_right (l s) T; omega
  obtain ⟨P, hP⟩ : ∃ P, P = P'.erase s₀ := ⟨_, rfl⟩
  have PP : P ⊆ P' := hP ▸ erase_subset _ _
  have p5 : ∑ s ∈ P, min (l s) T ≤ 2*T := (sum_le_sum_of_subset PP).trans p4
  choose K k1 k2 using fun s => exists_subset_card_eq (s := cLight par att cut res tp Δ s) (n := min (l s) T) (by rw [hl']; exact min_le_left _ _)
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = (insert s₀ P).biUnion K := ⟨_, rfl⟩
  have s0P : s₀ ∉ P := hP ▸ not_mem_erase _ _
  have cK : KK.card ≤ 3*T := by
    rw [hKK]
    refine card_biUnion_le.trans ?_
    rw [sum_insert s0P, k2, sum_congr rfl fun s _ => k2 s]
    have := min_le_right (l s₀) T; omega
  have tt := tp_tp hr h1 h2
  have sT : ∀ i, cSite par att tp (tp i) = cSite par att tp i := fun i => by unfold cSite; rw [tt]
  have tR : ∀ i, (i ∈ res ↔ tp i ∈ res) := tp_ind hr h1 h2 (P := fun i t => (i ∈ res ↔ t ∈ res)) (fun _ _ => Iff.rfl) fun i j t h _ h' => (hres i j h).trans h'
  obtain ⟨Na, hNa⟩ : ∃ Na : Finset ι, Na = univ.filter fun i => i ∉ cut ∧ (tp i ∈ KK ∨ (∃ s, Mid s ∧ cSite par att tp i = some s) ∨ (∃ s ∈ P, ¬ Big s ∧ cSite par att tp i = some s) ∨ ∃ y j, some y ∈ P ∧ ¬ Big (some y) ∧ par y = some j ∧ j ∉ cut ∧ tp j = tp i) := ⟨_, rfl⟩
  have mN : ∀ {i}, i ∈ Na ↔ i ∉ cut ∧ (tp i ∈ KK ∨ (∃ s, Mid s ∧ cSite par att tp i = some s) ∨ (∃ s ∈ P, ¬ Big s ∧ cSite par att tp i = some s) ∨ ∃ y j, some y ∈ P ∧ ¬ Big (some y) ∧ par y = some j ∧ j ∉ cut ∧ tp j = tp i) := fun {i} => by
    rw [hNa]; exact mem_filter.trans (and_iff_right (mem_univ _))
  have tK : ∀ s, ∀ t ∈ K s, t ∉ cut ∧ tp t = t ∧ cSite par att tp t = some s ∧ (t ∈ res ∨ (univ.filter fun i => i ∉ cut ∧ tp i = t).card ≤ Δ) := fun s t ht => (mem_filter.1 (k1 s ht)).2
  have cutP : ∀ y, some y ∈ P → y ∈ cut := fun y hy => by
    have h3 : 0 < (cLight par att cut res tp Δ (some y)).card := lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one B0) ((hQB _ (p1 (PP hy))).trans_eq (hl' _).symm)
    obtain ⟨t, ht⟩ := card_pos.1 h3
    obtain ⟨-, -, -, h4, -⟩ := mem_filter.1 ht
    unfold cSite at h4
    split_ifs at h4 with h5
    · cases h4
    · obtain ⟨y', h6, h7⟩ := Option.map_eq_some'.1 h4
      cases h7; exact tp_par hr h1 h2 t y h6
  refine ⟨P, K, Na, PP.trans p1, s0P, k1, k2, ?_, ?_, ?_, fun i hi => (mN.1 hi).1, fun i hi => ?_, fun s hs t ht => ?_, fun s hs i hi h => mN.2 ⟨hi, .inr (.inl ⟨s, hs, h⟩)⟩, fun s hs hb i hi h => mN.2 ⟨hi, .inr (.inr (.inl ⟨s, hs, hb, h⟩))⟩,
    fun y hy hb j hj h => mN.2 ⟨hj, .inr (.inr (.inr ⟨y, j, hy, hb, h, hj, rfl⟩))⟩, ?_⟩
  · rw [sum_congr rfl fun s _ => k2 s]
    refine p2.trans (sum_le_sum_of_subset fun s hs => ?_)
    by_cases h : s = s₀
    · exact h ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (hP ▸ mem_erase.2 ⟨h, hs⟩)
  · refine le_trans ?_ p5
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun s hs => le_min (hQB s (p1 (PP hs))) hBT
  · have h3 : ∀ s ∈ P.filter (fun s => ¬ Big s), ρ*(cWt par att cut tp s : ℝ) ≤ (min (l s) T : ℕ) := fun s hs => by
      obtain ⟨g1, g2⟩ := mem_filter.1 hs
      have g3 : l s ≤ T := ((hl' s).symm.le.trans (cLight_wt s)).trans ((hB s g2).trans hD)
      rw [min_eq_left g3]; exact hQρ s (p1 (PP g1))
    rw [Nat.cast_sum, mul_sum]
    refine (sum_le_sum h3).trans ?_
    exact_mod_cast (sum_le_sum_of_subset (filter_subset _ _)).trans p5
  · rw [mN, mN, tt, sT]
    exact and_congr_left fun _ => ⟨fun _ => tp_not hr h1 h2 hi, fun _ => hi⟩
  · obtain ⟨g1, g2, -⟩ := tK s t ht
    exact mN.2 ⟨g1, .inl (by rw [g2, hKK]; exact mem_biUnion.2 ⟨s, hs, ht⟩)⟩
  · -- number of greedy units
    have sub : Na ⊆ res ∪ ((KK.filter (· ∉ res)).biUnion fun t => univ.filter fun i => i ∉ cut ∧ tp i = t) ∪ ((univ.filter Mid).biUnion fun s => univ.filter fun i => i ∉ cut ∧ cSite par att tp i = some s) ∪
        ((P.filter fun s => ¬ Big s).biUnion fun s => univ.filter fun i => i ∉ cut ∧ cSite par att tp i = some s) ∪ (P.biUnion fun s => univ.filter fun i => ∃ y j, s = some y ∧ par y = some j ∧ i ∉ cut ∧ i ∉ res ∧ tp i = tp j) := fun i hi => by
      obtain ⟨g1, g2⟩ := mN.1 hi
      simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
      by_cases g3 : i ∈ res
      · exact .inl (.inl (.inl (.inl g3)))
      rcases g2 with g | ⟨s, g, g'⟩ | ⟨s, g, g', g''⟩ | ⟨y, j, g4, -, g5, -, g6⟩
      · exact .inl (.inl (.inl (.inr ⟨tp i, ⟨g, fun h => g3 ((tR i).2 h)⟩, g1, rfl⟩)))
      · exact .inl (.inl (.inr ⟨s, g, g1, g'⟩))
      · exact .inl (.inr ⟨s, ⟨g, g'⟩, g1, g''⟩)
      · exact .inr ⟨some y, g4, y, j, rfl, g5, g1, g3, g6.symm⟩
    have c1 : ((KK.filter (· ∉ res)).biUnion fun t => univ.filter fun i => i ∉ cut ∧ tp i = t).card ≤ 3*T*Δ := by
      refine (card_biUnion_le_card_mul _ _ Δ fun t ht => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans cK))
      obtain ⟨g1, g2⟩ := mem_filter.1 ht
      rw [hKK] at g1; obtain ⟨s, -, g3⟩ := mem_biUnion.1 g1
      exact (tK s t g3).2.2.2.resolve_left g2
    have c2 : (P.biUnion fun s => univ.filter fun i => ∃ y j, s = some y ∧ par y = some j ∧ i ∉ cut ∧ i ∉ res ∧ tp i = tp j).card ≤ P.card*M := card_biUnion_le_card_mul _ _ M fun s _ => by
      by_cases g : ∃ y j, s = some y ∧ par y = some j
      · obtain ⟨y, j, rfl, g⟩ := g
        refine (card_le_card fun i hi => ?_).trans (hM (tp j))
        obtain ⟨-, y', j', e1, e2, e3⟩ := mem_filter.1 hi
        cases e1; rw [g] at e2; cases e2; exact mem_filter.2 ⟨mem_univ _, e3⟩
      · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ ⟨y, j, e1, e2, _⟩ => g ⟨y, j, e1, e2⟩)]; exact Nat.zero_le _
    have c3 : ((univ.filter Mid).biUnion fun s => univ.filter fun i => i ∉ cut ∧ cSite par att tp i = some s).card ≤ ∑ s ∈ univ.filter Mid, cWt par att cut tp s := card_biUnion_le
    have c4 : ((P.filter fun s => ¬ Big s).biUnion fun s => univ.filter fun i => i ∉ cut ∧ cSite par att tp i = some s).card ≤ ∑ s ∈ P.filter (fun s => ¬ Big s), cWt par att cut tp s := card_biUnion_le
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left c1 _)) c3)) c4)) c2))
end pick

/-- A greedy unit has at most one child that is not greedy: such a child is in the cut. -/
theorem na_deg {ι : Type} [Fintype ι] {par : ι → Option ι} {cut Na : Finset ι} {tp : ι → ι} (tight : ∀ i ∉ cut, ∀ j ∈ cut, ∀ j' ∈ cut, (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j')
    (h2 : ∀ i j, par i = some j → j ∉ cut → tp i = tp j) (h3 : ∀ i ∈ Na, i ∉ cut) (h4 : ∀ i ∉ cut, (i ∈ Na ↔ tp i ∈ Na)) {y : ι} (hy : y ∈ Na) : (univ.filter fun i => par i = some y ∧ i ∉ Na).card ≤ 1 := by
  have key : ∀ i, par i = some y → i ∉ Na → i ∈ cut := fun i hi hn => by_contra fun hc => hn ((h4 i hc).2 (h2 i y hi (h3 y hy) ▸ (h4 y (h3 y hy)).1 hy))
  refine card_le_one.2 fun i hi j hj => ?_
  obtain ⟨-, i1, i2⟩ := mem_filter.1 hi; obtain ⟨-, j1, j2⟩ := mem_filter.1 hj
  exact tight y (h3 y hy) i (key i i1 i2) j (key j j1 j2) (.inr i1) (.inr j1)

end LargeTrees.LongChains

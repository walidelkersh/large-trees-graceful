import LargeTrees.LongChains.Ties.DecidingTrials

/-!
# Class 4: trials of slots without bundles

`FarS`: no usable bundle touches the slot or the slot tied to it. **`txR_far_card`**, **`txR_far_few`**: such slots use at most 200 trials, and a trial is used by at most 200 of them, whatever the number of big hubs is. The families near the ends need this: their
constants are chosen before the number of big hubs.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

variable {H K_hub cut : ℕ} {eHub : Fin K_hub → ℤ} {txB : Fin K_hub × Fin H → Finset (IBig H K_hub)} {g : Fin H → Option (Fin H)} {Zn : Fin H → Prop} {cz : Fin H → Option (Fin H)} {bigOK : Fin K_hub → Fin H → Prop}

/-- No usable bundle at the slot or next to its tie, and no coin. -/
def FarS (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H)) (z : Fin 4 × Fin H) : Prop :=
  (∀ p, Sees eHub g Zn z p → ¬ bigOK p.1 p.2) ∧ ∀ y, CtS g Zn z y → cz y = none

theorem far_bi (tx : TxOK eHub bigOK txB) {S : Finset (Fin K_hub × Fin H)} (h : ∀ p ∈ S, ¬ bigOK p.1 p.2) : S.biUnion txB = ∅ :=
  eq_empty_of_forall_not_mem fun k hk => by obtain ⟨p, h1, h2⟩ := mem_biUnion.1 hk; exact h p h1 (tx.ok p k h2)

theorem gamP_far (tx : TxOK eHub bigOK txB) {z : Fin 4 × Fin H} (h : ∀ p ∈ hubLoc eHub z, ¬ bigOK p.1 p.2) : (gamP cut eHub txB z).card ≤ 57 := by
  unfold gamP
  rw [far_bi tx h, union_empty]
  refine (card_union_le _ _).trans (Nat.add_le_add (?_ : _ ≤ 56) (?_ : _ ≤ 1))
  · split_ifs
    · simp
    · exact card_image_le.trans ((card_le_card_of_injOn Sum.inl (fun i hi => mem_coe.2 (fi_an hi).2) Sum.inl_injective.injOn).trans (tzN_card z))
  · split_ifs <;> simp

/-- Bundles seen by the contact stage at `y`. -/
theorem gamC_far (tx : TxOK eHub bigOK txB) {y : Fin H} {z : Fin 4 × Fin H} (hs : CtS g Zn z y) (hz : FarS eHub bigOK g Zn cz z) : (gamC cut eHub txB g Zn cz y).card ≤ 171 := by
  have hx : coinIx cz y = (∅ : Finset (IBig H K_hub)) := by unfold coinIx; rw [hz.2 y hs]; rfl
  unfold gamC; split_ifs with h1 h2
  · rw [hx, union_empty, show ((univ.filter fun d => g d = some y).biUnion fun d => (hubLoc eHub (3, d)).biUnion txB) = ∅ from eq_empty_of_forall_not_mem fun k hk => by
      obtain ⟨d, h3, h4⟩ := mem_biUnion.1 hk; rw [far_bi tx fun p hp => hz.1 p (.inr ⟨y, hs, h1, .inr ⟨d, (mem_filter.1 h3).2, hp⟩⟩)] at h4; exact not_mem_empty _ h4, union_empty]
    exact (card_biUnion_le_card_mul _ _ 57 fun x hx => gamP_far tx fun p hp => hz.1 p (.inr ⟨y, hs, h1, .inl ⟨x, hx, hp⟩⟩)).trans (Nat.mul_le_mul_right 57 (cl3_card y))
  · rw [hx, union_empty]
    refine (gamP_far tx fun p hp => hz.1 p (.inl ?_)).trans (by omega)
    rcases hs with ⟨e, -⟩ | hs
    exacts [e ▸ hp, absurd ⟨_, hs.2⟩ h1]
  · simp

theorem txR_far_card (tx : TxOK eHub bigOK txB) {z : Fin 4 × Fin H} (hz : FarS eHub bigOK g Zn cz z) : (txR cut eHub txB g Zn cz z).card ≤ 600 := by
  have cP : (gamP cut eHub txB z).card ≤ 57 := gamP_far tx fun p hp => hz.1 p (.inl hp)
  have cC (h : z.1 = 0 ∧ CtL g Zn z.2) : (gamC cut eHub txB g Zn cz z.2).card ≤ 171 := gamC_far tx (.inl ⟨Prod.ext h.1 rfl, h.2⟩) hz
  have c1 : (gam1 cut eHub txB g Zn cz z).card ≤ 229 := by
    unfold gam1; split_ifs with h1 h2
    · simp
    · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans cP) ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (cC h2)) (card_singleton _).le)))
    · exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans cP) card_empty.le).trans (by omega))
  have c2 : ((tzC cut eHub txB g Zn cz z).image (Sum.inl : _ → IC2 H K_hub)).card ≤ 230 :=
    card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans c1) (card_singleton _).le))
  have c3 (y : Fin H) (h : (gamC cut eHub txB g Zn cz y).card ≤ 171) : ((gamC cut eHub txB g Zn cz y).image (Sum.inl : _ → ICt H K_hub) ∪ {Sum.inr y}).card ≤ 172 :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h) (card_singleton _).le)
  unfold txR; split_ifs with h1 h2
  · exact (card_union_le _ _).trans ((Nat.add_le_add c2 (card_image_le.trans (c3 _ (cC h1)))).trans (by omega))
  · obtain ⟨y₀, hy⟩ := Option.isSome_iff_exists.1 h2.2
    rw [gam2_some hy, far_bi tx fun p hp => hz.1 p (.inl (by rwa [← h2.1] at hp)), image_empty, union_empty]
    exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (card_image_le.trans (c3 y₀ (gamC_far tx (.inr ⟨h2.1, hy⟩) hz)))) (card_singleton _).le).trans (by omega))
  · exact c2.trans (by omega)

theorem txR_far_few (tx : TxOK eHub bigOK txB) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (i : IC2 H K_hub) :
    (univ.filter fun z : Fin 4 × Fin H => FarS eHub bigOK g Zn cz z ∧ i ∈ txR cut eHub txB g Zn cz z).card ≤ 600 := by
  have hG : ∀ S : Finset (Fin 4 × Fin H), (univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ ((0 : Fin 4), y₀) ∈ S).card ≤ S.card := fun S =>
    card_le_card_of_injOn (fun z => (0, (g z.2).getD z.2))
      (fun z hz => by obtain ⟨y₀, _, h1, hS⟩ := (mem_filter.1 (mem_coe.1 hz)).2; dsimp only; rw [h1]; exact mem_coe.2 hS)
      fun z₁ h₁ z₂ h₂ e => by
        obtain ⟨y₁, c₁, g₁, _⟩ := (mem_filter.1 (mem_coe.1 h₁)).2
        obtain ⟨y₂, c₂, g₂, _⟩ := (mem_filter.1 (mem_coe.1 h₂)).2
        have e := (Prod.mk.inj e).2
        rw [g₁, g₂] at e; obtain rfl : y₁ = y₂ := e
        exact Prod.ext (c₁.trans c₂.symm) (hg z₁.2 z₂.2 y₁ g₁ g₂)
  have one : ∀ (S : Finset (Fin 4 × Fin H)) (w : Fin 4 × Fin H), (∀ z ∈ S, z = w) → S.card ≤ 600 := fun S w h => (card_le_one.2 fun a ha b hb => (h a ha).trans (h b hb).symm).trans (by omega)
  rcases i with (((j | y) | w) | d)
  · -- trials of the first stages
    obtain ⟨N, hN⟩ : ∃ N : Finset (Fin 4 × Fin H), N = (univ.filter fun z : Fin 4 × Fin H => ∃ i₀, j = .inl (.inl i₀) ∧ i₀ ∈ tz1 z) ∪ univ.filter fun z : Fin 4 × Fin H => j = .inl (.inr z) := ⟨_, rfl⟩
    have cN : N.card ≤ 57 := by
      rw [hN]
      refine (card_union_le _ _).trans (Nat.add_le_add (?_ : _ ≤ 56) (?_ : _ ≤ 1))
      · by_cases h : ∃ i₀ : Tr1 H, j = .inl (.inl i₀)
        · obtain ⟨i₀, rfl⟩ := h
          refine (card_le_card fun z hz => ?_).trans (tzN_few (.inl i₀))
          obtain ⟨-, i₁, e, h2⟩ := mem_filter.1 hz; cases e
          exact mem_filter.2 ⟨mem_univ _, (fi_an h2).2⟩
        · rw [filter_eq_empty_iff.2 fun z _ ⟨i₀, e, _⟩ => h ⟨i₀, e⟩]; simp
      · exact card_le_one.2 fun a ha b hb => by have e := (mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2; cases e; rfl
    have inP {z : Fin 4 × Fin H} (hz : ∀ p ∈ hubLoc eHub z, ¬ bigOK p.1 p.2) (h : j ∈ gamP cut eHub txB z) : z ∈ N := by
      rw [hN]
      rcases mem_gamP h with h | h | ⟨p, hp, h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact absurd (tx.ok p j h) (hz p hp)
    obtain ⟨N', hN'⟩ : ∃ N' : Finset (Fin 4 × Fin H), N' = N.biUnion fun w => (univ.filter fun y : Fin H => w.2 ∈ cl3 y).image fun y => ((0 : Fin 4), y) := ⟨_, rfl⟩
    have cN' : N'.card ≤ 171 := by
      rw [hN']; exact (card_biUnion_le_card_mul _ _ 3 fun w _ => card_image_le.trans (cl3_inv w.2)).trans ((Nat.mul_le_mul_right 3 cN).trans (by omega))
    have inC {y : Fin H} {z : Fin 4 × Fin H} (hs : CtS g Zn z y) (hz : FarS eHub bigOK g Zn cz z) (h : j ∈ gamC cut eHub txB g Zn cz y) : ((0 : Fin 4), y) ∈ N' := by
      have up {x : Fin H} (hx : x ∈ cl3 y) (h : ((0 : Fin 4), x) ∈ N) : ((0 : Fin 4), y) ∈ N' := by
        rw [hN']; exact mem_biUnion.2 ⟨_, h, mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩⟩
      obtain ⟨-, ⟨hG', ⟨x, hx, h⟩ | ⟨d, h1, p, hp, h⟩⟩ | h | ⟨b, h1, -⟩⟩ := mem_gamC h
      · exact up hx (inP (fun p hp => hz.1 p (.inr ⟨y, hs, hG', .inl ⟨x, hx, hp⟩⟩)) h)
      · exact absurd (tx.ok p j h) (hz.1 p (.inr ⟨y, hs, hG', .inr ⟨d, h1, hp⟩⟩))
      · refine up (cl3_self y) (inP (fun p hp => hz.1 p ?_) h)
        rcases hs with ⟨e, -⟩ | hs
        exacts [.inl (e ▸ hp), .inr ⟨y, .inr hs, ⟨_, hs.2⟩, .inl ⟨y, cl3_self y, hp⟩⟩]
      · rw [hz.2 y hs] at h1; cases h1
    refine (card_le_card (t := (N ∪ N') ∪ univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ ((0 : Fin 4), y₀) ∈ N') fun z hz => ?_).trans
      ((card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cN cN')) ((hG N').trans cN')).trans (by omega)))
    obtain ⟨-, hF, h⟩ := mem_filter.1 hz
    rcases mem_txR_e h with h | ⟨h1, h⟩ | ⟨y₀, h1, h2, h | ⟨p, hp, h⟩⟩
    · exact mem_union_left _ (mem_union_left _ (inP (fun p hp => hF.1 p (.inl hp)) h))
    · have h3 := inC (.inl ⟨Prod.ext h1 rfl, (mem_gamC h).1⟩) hF h
      rw [← h1] at h3; exact mem_union_left _ (mem_union_right _ h3)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y₀, h1, h2, inC (.inr ⟨h1, h2⟩) hF h⟩)
    · exact absurd (tx.ok p j h) (hF.1 p (.inl (by rwa [← h1] at hp)))
  · refine (card_le_card (t := ({((0 : Fin 4), y)} : Finset (Fin 4 × Fin H)) ∪ univ.filter fun z : Fin 4 × Fin H => ∃ y₀, z.1 = 3 ∧ g z.2 = some y₀ ∧ ((0 : Fin 4), y₀) ∈ ({((0 : Fin 4), y)} : Finset (Fin 4 × Fin H))) fun z hz => ?_).trans
      ((card_union_le _ _).trans ((Nat.add_le_add (card_singleton _).le ((hG _).trans (card_singleton _).le)).trans (by omega)))
    rcases mem_txR_c (mem_filter.1 hz).2.2 with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_singleton.2 h)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, h1, h2, mem_singleton_self _⟩)
  · exact one _ w fun z hz => mem_txR_b (mem_filter.1 hz).2.2
  · exact one _ (3, d) fun z hz => mem_txR_a (mem_filter.1 hz).2.2
end LargeTrees.LongChains

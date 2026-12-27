import LargeTrees.LongChains.Hubs.StageDefs

/-!
# Class 4: colouring the slots after the hub stage

Three uses of `exists_alloc` with abstract outcome types: public colours `C` shared by a tied pair, together with the main colour at the low labels `Zn` next to tied labels (`CtSt`), all other slots (`C1St`), the rest of the tied lengths (`C2St`).
A coin with bias `π b` (label `b = cz y`, one for a block of labels) decides which of the two may occur in a block, so next to a tied label with a public colour no label has the main colour (`CtSt.ex`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- Extra coins: a function of the old outcomes and one coin are independent. -/
theorem mean_coins {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : I → Law A) (Q : I → Law Bool) (i₀ : I) (F : (I → A) → ℝ) (g : Bool → ℝ) :
    mean (product fun i => Place.both (P i) (Q i)) (fun ω => F (fun i => (ω i).1) * g (ω i₀).2) = mean (product P) F * mean (Q i₀) g := by
  rw [← mean_coord Q i₀ g]
  unfold mean product
  dsimp only
  rw [← (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  show (∏ i, (P i).mass (x i) * (Q i).mass (y i)) * (F x * g (y i₀)) = _
  rw [prod_mul_distrib]; ring

/-- `exists_alloc` with a set `ok` of allowed colours. -/
theorem exists_alloc_ok {I A Z K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype Z] [DecidableEq Z] [Fintype K] [Nonempty A] (P : I → Law A) (E : Z → (I → A) → Prop) (β : Z → Finset I)
    (hE : ∀ z, Depends (β z) fun ω => ch (E z ω)) (a : Z → K → ℝ) (a0 : ∀ z k, 0 ≤ a z k) (ha : ∀ z, ∑ k, a z k ≤ mean (product P) fun ω => ch (E z ω))
    (ok : Z → K → Prop) (hok : ∀ z k, ¬ ok z k → a z k = 0) :
    ∃ (P' : I ⊕ Z → Law (A × Option K)) (col : Z → (I ⊕ Z → A × Option K) → Option K),
      (∀ F : (I → A) → ℝ, mean (product P') (fun ω => F fun i => (ω (Sum.inl i)).1) = mean (product P) F) ∧
      (∀ z ω k, col z ω = some k → ok z k ∧ E z fun i => (ω (Sum.inl i)).1) ∧
      (∀ z k, Depends ((β z).image Sum.inl ∪ {Sum.inr z}) fun ω => ch (col z ω = some k)) ∧
      ∀ z k, mean (product P') (fun ω => ch (col z ω = some k)) = a z k := by
  obtain ⟨P', col, h1, h2, h3, h4⟩ := exists_alloc P E β hE a a0 ha
  have key (z ω k) : (if ∃ k, ok z k ∧ col z ω = some k then col z ω else none) = some k ↔ ok z k ∧ col z ω = some k := by
    split_ifs with h
    · refine ⟨fun e => ⟨?_, e⟩, And.right⟩
      obtain ⟨k', hk, e'⟩ := h; rw [e'] at e; exact Option.some.inj e ▸ hk
    · exact ⟨fun e => (by cases e), fun e => absurd ⟨k, e⟩ h⟩
  refine ⟨P', fun z ω => if ∃ k, ok z k ∧ col z ω = some k then col z ω else none, h1, fun z ω k h => ⟨((key z ω k).1 h).1, h2 z ω k ((key z ω k).1 h).2⟩, fun z k ω ω' h => ?_, fun z k => ?_⟩
  · refine congrArg ch (propext ?_)
    rw [key, key]; exact and_congr_right fun _ => ch_iff (h3 z k ω ω' h)
  · rw [show (fun ω => ch ((if ∃ k, ok z k ∧ col z ω = some k then col z ω else none) = some k)) = fun ω => ch (ok z k ∧ col z ω = some k) from funext fun ω => congrArg ch (propext (key z ω k))]
    by_cases hk : ok z k
    · rw [show (fun ω => ch (ok z k ∧ col z ω = some k)) = fun ω => ch (col z ω = some k) from funext fun ω => congrArg ch (propext (and_iff_right hk))]; exact h4 z k
    · rw [hok z k hk, show (fun ω => ch (ok z k ∧ col z ω = some k)) = fun _ => 0 from funext fun ω => ch_not fun h => hk h.1]; exact constant _ _

/-- Probability that `E` holds and no colour was given. -/
theorem mean_rest {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype K] (P : I → Law A) (E : (I → A) → Prop) (col : (I → A) → Option K) (h : ∀ ω k, col ω = some k → E ω) :
    mean (product P) (fun ω => ch (E ω ∧ col ω = none)) = mean (product P) (fun ω => ch (E ω)) - ∑ k, mean (product P) (fun ω => ch (col ω = some k)) := by
  rw [← mean_sum, ← RandomTree.Colour.sub]
  refine congrArg _ (funext fun ω => ?_)
  cases hc : col ω with
  | none =>
    rw [sum_eq_zero fun k _ => ch_not (by simp), sub_zero]; exact congrArg ch (propext (and_iff_left rfl))
  | some k₀ =>
    rw [sum_eq_single k₀ (fun k _ hk => ch_not fun e => hk (Option.some.inj e).symm) fun h => absurd (mem_univ _) h, ch_of rfl, ch_of (h ω k₀ hc), sub_self]
    exact ch_not fun e => by cases e.2

theorem sum_elim' {K : Type} [Fintype K] (φ : K → ℝ) (m : ℝ) : ∑ k : K ⊕ Unit, Sum.elim φ (fun _ => m) k = ∑ k, φ k + m := by
  rw [Fintype.sum_sum_type]; simp

variable {H K_hub : ℕ} {cut : ℕ} {q : ℝ} {t : ℕ → ℝ} {rsvP : Fin H → ℝ} {eHub : Fin K_hub → ℤ} {bigOK : Fin K_hub → Fin H → Prop}
  {tBig : Fin K_hub × Fin H → ℝ} {s0 s3 : Fin H → ℝ} {A0 A : Type} [Fintype A0] [Fintype A] {P0 : Tr2 H → Law A0} {base : (Tr2 H → A0) → Completion.Draw H → Hue}
  {rsv : Fin 4 × Fin H → (Tr2 H → A0) → Option Unit} {P : IBig H K_hub → Law A} {f : A → A0} {sel : Fin K_hub × Fin H → (IBig H K_hub → A) → Prop}
  {txB : Fin K_hub × Fin H → Finset (IBig H K_hub)} {Fr : Fin 4 × Fin H → (Tr2 H → A0) → Prop} {Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop}
  {K : Type} [Fintype K] {C : K → Prop} {g : Fin H → Option (Fin H)} {Zn : Fin H → Prop} {cz : Fin H → Option (Fin H)} {aPub : Fin 4 × Fin H → K → ℝ} {aMain : Fin 4 × Fin H → ℝ}

/-- Label `y`, the labels next to it in depth and its tied length are all available. -/
def EvT (g : Fin H → Option (Fin H)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (y : Fin H) (ω : IBig H K_hub → A) : Prop :=
  HasG g y ∧ (∀ x ∈ cl3 y, Ev (0, x) ω) ∧ ∀ d, g d = some y → Ev (3, d) ω

theorem evT_congr (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (hc : ∀ d y, g d = some y → cut < d.1) {y : Fin H} {ω ω' : IBig H K_hub → A}
    (h : ∀ i ∈ gamC cut eHub txB g Zn cz y, ω i = ω' i) : EvT g Ev y ω ↔ EvT g Ev y ω' := by
  by_cases hy : HasG g y
  · unfold gamC at h; rw [if_pos hy] at h
    refine and_congr_right fun _ => and_congr (forall_congr' fun x => imp_congr_right fun hx => ch_iff (S.edep (0, x) ω ω' fun i hi => h i (mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨x, hx, hi⟩))))) (forall_congr' fun d => imp_congr_right fun hd => ?_)
    have e : ∀ p ∈ hubLoc eHub (3, d), (sel p ω ↔ sel p ω') := fun p hp => ch_iff (S.sdep p ω ω' fun i hi => h i (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨d, mem_filter.2 ⟨mem_univ _, hd⟩, mem_biUnion.2 ⟨p, hp, hi⟩⟩))))
    exact ⟨fun h1 => S.etied d (hc d y hd) _ fun p hp h2 => S.esel _ _ h1 p hp ((e p hp).2 h2), fun h1 => S.etied d (hc d y hd) _ fun p hp h2 => S.esel _ _ h1 p hp ((e p hp).1 h2)⟩
  · exact iff_of_false (fun h => hy h.1) fun h => hy h.1

theorem hub_sum3 (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev)
    (hs3 : ∀ d, s3 d = ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBig p else 0) (d : Fin H) :
    ∑ p ∈ hubLoc eHub (3, d), mean (product P) (fun ω => ch (sel p ω)) = s3 d := by
  rw [sum_congr rfl fun p _ => S.smn p, hs3 d, ← sum_filter]
  exact sum_congr (by ext p; simp [hubLoc]) fun _ _ => rfl

theorem evT_fit (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hc : ∀ d y, g d = some y → cut < d.1)
    (hs3 : ∀ d, s3 d = ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBig p else 0) {d y : Fin H} (hd : g d = some y) :
    1 - ∑ x ∈ cl3 y, (1 - mean (product P) fun ω => ch (Ev (0, x) ω)) - s3 d ≤ mean (product P) fun ω => ch (EvT g Ev y ω) := by
  have e1 : ∀ x : Fin H, 1 - mean (product P) (fun ω => ch (Ev (0, x) ω)) = mean (product P) fun ω => 1 - ch (Ev (0, x) ω) := fun x => by rw [RandomTree.Colour.sub, constant]
  rw [← hub_sum3 S hs3 d, ← mean_sum, sum_congr rfl fun x _ => e1 x, ← mean_sum]
  nth_rw 1 [← constant (product P) 1]
  rw [← RandomTree.Colour.sub, ← RandomTree.Colour.sub]
  refine mono (product P) fun ω => ?_
  have n1 : ∀ E : Prop, 0 ≤ 1 - ch E := fun E => by have := ch_le E; linarith
  have p1 : 0 ≤ ∑ x ∈ cl3 y, (1 - ch (Ev (0, x) ω)) := sum_nonneg fun _ _ => n1 _
  have p2 : 0 ≤ ∑ p ∈ hubLoc eHub (3, d), ch (sel p ω) := sum_nonneg fun _ _ => ch_nn _
  by_cases h1 : ∀ x ∈ cl3 y, Ev (0, x) ω
  · by_cases h2 : ∀ p ∈ hubLoc eHub (3, d), ¬ sel p ω
    · rw [ch_of (show EvT g Ev y ω from ⟨⟨d, hd⟩, h1, fun d' h' => by rw [hg d' d y h' hd]; exact S.etied d (hc d y hd) ω h2⟩)]; linarith
    · push_neg at h2; obtain ⟨p, hp, hpw⟩ := h2
      have hge : 1 ≤ ∑ p' ∈ hubLoc eHub (3, d), ch (sel p' ω) := (ch_of hpw).symm.le.trans (single_le_sum (f := fun p' => ch (sel p' ω)) (fun _ _ => ch_nn _) hp)
      linarith [ch_nn (EvT g Ev y ω)]
  · push_neg at h1; obtain ⟨x, hx, hn⟩ := h1
    have hge : 1 - ch (Ev (0, x) ω) ≤ ∑ x ∈ cl3 y, (1 - ch (Ev (0, x) ω)) := single_le_sum (f := fun x => 1 - ch (Ev (0, x) ω)) (fun _ _ => n1 _) hx
    rw [ch_not hn] at hge; linarith [ch_nn (EvT g Ev y ω)]

/-- Public colours of `C`, given to a label and to its tied length together (`inl k`), and the main colour at the labels `Zn` (`inr ()`). -/
structure CtSt (cut : ℕ) (eHub : Fin K_hub → ℤ) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (P : IBig H K_hub → Law A) (C : K → Prop) (g : Fin H → Option (Fin H))
    (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H)) (aPub : Fin 4 × Fin H → K → ℝ) (aMain : Fin 4 × Fin H → ℝ) {A1 : Type} [Fintype A1] (P1 : ICt H K_hub → Law A1) (f1 : A1 → A) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) : Prop where
  zg : ∀ y, Zn y → ¬ HasG g y
  mn : ∀ F : (IBig H K_hub → A) → ℝ, mean (product P1) (fun ω => F fun i => f1 (ω (.inl i))) = mean (product P) F
  ev : ∀ y ω k, ct y ω = some (.inl k) → C k ∧ EvT g Ev y fun i => f1 (ω (.inl i))
  evm : ∀ y ω, ct y ω = some (.inr ()) → Zn y ∧ Ev (0, y) fun i => f1 (ω (.inl i))
  ex : ∀ y ω k x, ct y ω = some (.inl k) → x ∈ cl3 y → cz x = cz y → ct x ω ≠ some (.inr ())
  dep : ∀ y k, Depends ((gamC cut eHub txB g Zn cz y).image Sum.inl ∪ {Sum.inr y}) fun ω => ch (ct y ω = some k)
  cmn : ∀ y k, mean (product P1) (fun ω => ch (ct y ω = some k)) = Sum.elim (fun k' => if HasG g y ∧ C k' then aPub (0, y) k' else 0) (fun _ => if Zn y then aMain (0, y) else 0) k

theorem ct_stage [Nonempty A] (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (hc : ∀ d y, g d = some y → cut < d.1) (a0 : ∀ z k, 0 ≤ aPub z k) (m0 : ∀ z, 0 ≤ aMain z)
    (hZg : ∀ y, Zn y → ¬ HasG g y) {π : Fin H → ℝ} (π0 : ∀ b, 0 ≤ π b) (π1 : ∀ b, π b ≤ 1)
    (cap : ∀ d y, g d = some y → ∑ k ∈ univ.filter C, aPub (0, y) k ≤ (cz y).elim 1 π * mean (product P) fun ω => ch (EvT g Ev y ω))
    (capm : ∀ y, Zn y → aMain (0, y) ≤ (cz y).elim 0 (fun b => 1 - π b) * mean (product P) fun ω => ch (Ev (0, y) ω)) :
    ∃ (P1 : ICt H K_hub → Law ((A × Bool) × Option (K ⊕ Unit))) (ct : Fin H → (ICt H K_hub → (A × Bool) × Option (K ⊕ Unit)) → Option (K ⊕ Unit)), CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 (fun a => a.1.1) ct := by
  let cI : Fin H → IBig H K_hub := fun b => .inl (.inr (0, b))
  let bi : IBig H K_hub → ℝ := fun i => match i with
    | .inl (.inr z) => π z.2
    | _ => 0
  have bi0 (i) : 0 ≤ bi i := by dsimp only [bi]; split; exacts [π0 _, le_rfl]
  have bi1 (i) : bi i ≤ 1 := by dsimp only [bi]; split; exacts [π1 _, zero_le_one]
  let Q : IBig H K_hub → Law Bool := fun i => LargeTrees.Rows.coin (bi i) (bi0 i) (bi1 i)
  have cT (b) : mean (Q (cI b)) (fun z => ch (z = true)) = π b := coin_mean _ _ _
  have cF (b) : mean (Q (cI b)) (fun z => ch (z = false)) = 1 - π b := by
    rw [show (fun z : Bool => ch (z = false)) = fun z => 1 - ch (z = true) from funext fun z => by cases z <;> simp [ch], RandomTree.Colour.sub, constant, cT]
  let E : Fin H → (IBig H K_hub → A × Bool) → Prop := fun y ω => (EvT g Ev y (fun i => (ω i).1) ∧ ∀ b, cz y = some b → (ω (cI b)).2 = true) ∨ (Zn y ∧ Ev (0, y) (fun i => (ω i).1) ∧ ∃ b, cz y = some b ∧ (ω (cI b)).2 = false)
  have hE (y) : Depends (gamC cut eHub txB g Zn cz y) fun ω => ch (E y ω) := fun ω ω' h => by
    refine congrArg ch (propext ?_)
    have hb {b} (hb : cz y = some b) (hy : CtL g Zn y) : ω (cI b) = ω' (cI b) := h _ (by
      have : cI b ∈ coinIx (K_hub := K_hub) cz y := by unfold coinIx; rw [hb]; exact mem_singleton_self _
      unfold gamC; split_ifs with h1 h2
      exacts [mem_union_right _ this, mem_union_right _ this, absurd hy (not_or.2 ⟨h1, h2⟩)])
    have h1 := evT_congr S hc (ω := fun i => (ω i).1) (ω' := fun i => (ω' i).1) fun i hi => congrArg Prod.fst (h i hi)
    refine or_congr ?_ (and_congr_right fun hz => ?_)
    · by_cases hy : HasG g y
      · exact and_congr h1 (forall_congr' fun b => imp_congr_right fun hb' => by rw [hb hb' (.inl hy)])
      · exact iff_of_false (fun h => hy h.1.1) fun h => hy h.1.1
    · refine and_congr (ch_iff (S.edep (0, y) _ _ fun i hi => congrArg Prod.fst (h i ?_))) (exists_congr fun b => and_congr_right fun hb' => by rw [hb hb' (.inr hz)])
      unfold gamC; rw [if_neg (hZg y hz), if_pos hz]; exact mem_union_left _ hi
  obtain ⟨P1, ct, h1, h2, h3, h4⟩ := exists_alloc_ok (fun i => Place.both (P i) (Q i)) E (gamC cut eHub txB g Zn cz) hE
    (fun y k => Sum.elim (fun k' => if HasG g y ∧ C k' then aPub (0, y) k' else 0) (fun _ => if Zn y then aMain (0, y) else 0) k)
    (fun y k => by cases k <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs; exacts [a0 _ _, le_rfl, m0 _, le_rfl])
    (fun y => by
      rw [sum_elim']
      by_cases hy : HasG g y
      · obtain ⟨d, hd⟩ := hy
        have nz : ¬ Zn y := fun h => hZg y h ⟨d, hd⟩
        rw [if_neg nz, add_zero, show ∑ k, (if HasG g y ∧ C k then aPub (0, y) k else 0) = ∑ k ∈ univ.filter C, aPub (0, y) k from by
          rw [sum_filter]; exact sum_congr rfl fun k _ => by simp only [show HasG g y from ⟨d, hd⟩, true_and]]
        refine (cap d y hd).trans (le_of_eq ?_)
        cases hb : cz y with
        | none =>
          have e : (fun ω => ch (E y ω)) = fun ω => ch (EvT g Ev y fun i => (ω i).1) * (fun _ : Bool => (1:ℝ)) (ω (cI y)).2 := funext fun ω => by
            dsimp only; rw [mul_one]; exact congrArg ch (propext ⟨fun h => h.elim And.left fun h => absurd h.1 nz, fun h => .inl ⟨h, fun b hb' => by rw [hb] at hb'; cases hb'⟩⟩)
          refine (one_mul _).trans (((congrArg _ e).trans (mean_coins P Q (cI y) (fun ω => ch (EvT g Ev y ω)) fun _ => 1)).trans ?_).symm; rw [constant, mul_one]
        | some b =>
          have e : (fun ω => ch (E y ω)) = fun ω => ch (EvT g Ev y fun i => (ω i).1) * (fun z : Bool => ch (z = true)) (ω (cI b)).2 := funext fun ω => by
            dsimp only; rw [ch_and]; exact congrArg ch (propext ⟨fun h => h.elim (fun h => ⟨h.1, h.2 b hb⟩) fun h => absurd h.1 nz, fun h => .inl ⟨h.1, fun b' hb' => by rw [hb] at hb'; cases hb'; exact h.2⟩⟩)
          refine (((congrArg _ e).trans (mean_coins P Q (cI b) (fun ω => ch (EvT g Ev y ω)) fun z => ch (z = true))).trans ?_).symm; rw [cT]; exact mul_comm _ _
      · rw [sum_eq_zero fun k _ => if_neg fun h => hy h.1, zero_add]
        split_ifs with hz
        swap
        · exact mean_nn _ fun _ => ch_nn _
        refine (capm y hz).trans ?_
        cases hb : cz y with
        | none => show 0 * _ ≤ _; rw [zero_mul]; exact mean_nn _ fun _ => ch_nn _
        | some b =>
          have e : (fun ω => ch (E y ω)) = fun ω => ch (Ev (0, y) fun i => (ω i).1) * (fun z : Bool => ch (z = false)) (ω (cI b)).2 := funext fun ω => by
            dsimp only; rw [ch_and]; exact congrArg ch (propext ⟨fun h => h.elim (fun h => absurd h.1.1 hy) fun ⟨_, h, b', hb', h'⟩ => by rw [hb] at hb'; cases hb'; exact ⟨h, h'⟩, fun h => .inr ⟨hz, h.1, b, hb, h.2⟩⟩)
          refine le_of_eq (((congrArg _ e).trans (mean_coins P Q (cI b) (fun ω => ch (Ev (0, y) ω)) fun z => ch (z = false))).trans ?_).symm; rw [cF]; exact mul_comm _ _)
    (fun y k => (∀ k', k = .inl k' → HasG g y ∧ C k') ∧ (k = .inr () → Zn y))
    (fun y k hk => by
      cases k with
      | inl k' => exact if_neg fun h => hk ⟨fun k'' e => by cases e; exact h, fun e => by cases e⟩
      | inr u => exact if_neg fun h => hk ⟨fun k'' e => (by cases e), fun _ => h⟩)
  have on {y ω k} (h : ct y ω = some (.inl k)) : C k ∧ EvT g Ev y (fun i => (ω (.inl i)).1.1) ∧ ∀ b, cz y = some b → (ω (.inl (cI b))).1.2 = true := by
    obtain ⟨⟨h5, -⟩, h6⟩ := h2 y ω _ h
    rcases h6 with h6 | h6
    exacts [⟨(h5 k rfl).2, h6⟩, absurd (h5 k rfl).1 (hZg y h6.1)]
  have off {y ω} (h : ct y ω = some (.inr ())) : Zn y ∧ Ev (0, y) (fun i => (ω (.inl i)).1.1) ∧ ∃ b, cz y = some b ∧ (ω (.inl (cI b))).1.2 = false := by
    obtain ⟨⟨-, h5⟩, h6⟩ := h2 y ω _ h
    rcases h6 with h6 | h6
    exacts [absurd h6.1.1 (hZg y (h5 rfl)), h6]
  refine ⟨P1, ct, hZg, fun F => (h1 fun ω => F fun i => (ω i).1).trans ?_, fun y ω k h => ⟨(on h).1, (on h).2.1⟩, fun y ω h => ⟨(off h).1, (off h).2.1⟩, fun y ω k x h _ hc h' => ?_, h3, h4⟩
  · by_cases hI : Nonempty (IBig H K_hub)
    · obtain ⟨i₀⟩ := hI
      have := mean_coins P Q i₀ F fun _ => 1
      rw [constant, mul_one] at this; simpa only [mul_one] using this
    · haveI := not_nonempty_iff.1 hI
      unfold mean product; dsimp only
      simp only [univ_eq_empty, prod_empty, one_mul]
      rw [Fintype.sum_unique, Fintype.sum_unique]; exact congrArg F (Subsingleton.elim _ _)
  · obtain ⟨hz, -, b, hb, h5⟩ := off h'
    rw [(on h).2.2 b (hc.symm.trans hb)] at h5; cases h5

variable {A1 : Type} [Fintype A1] {P1 : ICt H K_hub → Law A1} {f1 : A1 → A} {ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)}

omit [Fintype K] in
theorem CtSt.eq (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct) {y : Fin H} {ω ω' : ICt H K_hub → A1} (h : ∀ i ∈ (gamC cut eHub txB g Zn cz y).image Sum.inl ∪ {Sum.inr y}, ω i = ω' i) : ct y ω = ct y ω' :=
  Option.ext fun k => ch_iff (T.dep y k ω ω' h)

/-- Untied slots still available. -/
def EvM (g : Fin H → Option (Fin H)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (f1 : A1 → A) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) (z : Fin 4 × Fin H) (ω : ICt H K_hub → A1) : Prop :=
  ¬ (z.1 = 3 ∧ (g z.2).isSome) ∧ Ev z (fun i => f1 (ω (.inl i))) ∧ (z.1 = 0 → ct z.2 ω = none)

omit [Fintype K] in
theorem evM_dep (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct) (z : Fin 4 × Fin H) :
    Depends (gam1 cut eHub txB g Zn cz z) fun ω => ch (EvM g Ev f1 ct z ω) := fun ω ω' h => by
  refine congrArg ch (propext ?_)
  by_cases ht : z.1 = 3 ∧ (g z.2).isSome
  · exact iff_of_false (fun h => h.1 ht) fun h => h.1 ht
  · unfold gam1 at h; rw [if_neg ht] at h
    refine and_congr_right fun _ => and_congr (ch_iff (S.edep z _ _ fun i hi => congrArg f1 (h _ (mem_union_left _ (mem_image_of_mem _ hi))))) (imp_congr_right fun h0 => ?_)
    by_cases hy : CtL g Zn z.2
    · rw [if_pos ⟨h0, hy⟩] at h; rw [T.eq fun i hi => h i (mem_union_right _ hi)]
    · have no : ∀ ω, ct z.2 ω = none := fun ω => Option.eq_none_iff_forall_not_mem.2 fun k hk => hy (by
        rcases k with k | ⟨⟩
        exacts [.inl (T.ev _ _ k hk).2.1, .inr (T.evm _ _ hk).1])
      exact iff_of_true (no _) (no _)

/-- Colours of the untied slots; `inr ()` is the main colour. -/
structure C1St (cut : ℕ) (eHub : Fin K_hub → ℤ) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (C : K → Prop) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H))
    (aPub : Fin 4 × Fin H → K → ℝ) (aMain : Fin 4 × Fin H → ℝ) (P1 : ICt H K_hub → Law A1) (f1 : A1 → A) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit))
    {A2 : Type} [Fintype A2] (P2 : IC1 H K_hub → Law A2) (f2 : A2 → A1) (c1 : Fin 4 × Fin H → (IC1 H K_hub → A2) → Option (K ⊕ Unit)) : Prop where
  mn : ∀ F : (ICt H K_hub → A1) → ℝ, mean (product P2) (fun ω => F fun i => f2 (ω (.inl i))) = mean (product P1) F
  ev : ∀ z ω k, c1 z ω = some k → EvM g Ev f1 ct z fun i => f2 (ω (.inl i))
  ok : ∀ z ω k, c1 z ω = some (.inl k) → ¬ (z.1 = 0 ∧ HasG g z.2 ∧ C k)
  okm : ∀ z ω, c1 z ω = some (.inr ()) → ¬ (z.1 = 0 ∧ Zn z.2)
  pos : ∀ x ω k, c1 (0, x) ω = some (.inl k) → ¬ HasG g x → aPub (0, x) k ≠ 0
  dep : ∀ z k, Depends (tzC cut eHub txB g Zn cz z) fun ω => ch (c1 z ω = some k)
  cmn : ∀ z k, mean (product P2) (fun ω => ch (c1 z ω = some k)) = if z.1 = 3 ∧ (g z.2).isSome then 0 else Sum.elim (fun k' => if z.1 = 0 ∧ HasG g z.2 ∧ C k' then 0 else aPub z k') (fun _ => if z.1 = 0 ∧ Zn z.2 then 0 else aMain z) k

theorem c1_stage [Nonempty A1] (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct) (a0 : ∀ z k, 0 ≤ aPub z k) (m0 : ∀ z, 0 ≤ aMain z)
    (cap : ∀ z : Fin 4 × Fin H, ¬ (z.1 = 3 ∧ (g z.2).isSome) → ∑ k, aPub z k + aMain z ≤ mean (product P) fun ω => ch (Ev z ω)) :
    ∃ (P2 : IC1 H K_hub → Law (A1 × Option (K ⊕ Unit))) (c1 : Fin 4 × Fin H → (IC1 H K_hub → A1 × Option (K ⊕ Unit)) → Option (K ⊕ Unit)), C1St cut eHub txB Ev C g Zn cz aPub aMain P1 f1 ct P2 Prod.fst c1 := by
  obtain ⟨P2, c1, h1, h2, h3, h4⟩ := exists_alloc_ok P1 (EvM g Ev f1 ct) (gam1 cut eHub txB g Zn cz) (evM_dep S T)
    (fun z k => if z.1 = 3 ∧ (g z.2).isSome then 0 else Sum.elim (fun k' => if z.1 = 0 ∧ HasG g z.2 ∧ C k' then 0 else aPub z k') (fun _ => if z.1 = 0 ∧ Zn z.2 then 0 else aMain z) k)
    (fun z k => by
      rcases k with k' | _ <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> first | exact le_rfl | exact a0 _ _ | exact m0 _)
    (fun z => by
      by_cases ht : z.1 = 3 ∧ (g z.2).isSome
      · exact (le_of_eq (sum_eq_zero fun k _ => if_pos ht)).trans (mean_nn _ fun _ => ch_nn _)
      · refine le_of_eq_of_le ((sum_congr rfl fun k _ => if_neg ht).trans (sum_elim' _ _)) ?_
        have h1 := cap z ht
        by_cases h0 : z.1 = 0
        · have e : (fun ω => ch (EvM g Ev f1 ct z ω)) = fun ω => ch (Ev z (fun i => f1 (ω (.inl i))) ∧ ct z.2 ω = none) := funext fun ω => congrArg ch (propext ⟨fun h => ⟨h.2.1, h.2.2 h0⟩, fun h => ⟨ht, h.1, fun _ => h.2⟩⟩)
          have hz : z = (0, z.2) := Prod.ext h0 rfl
          rw [e, mean_rest P1 (fun ω => Ev z fun i => f1 (ω (.inl i))) (ct z.2) (fun ω k h => by
              rw [hz]; rcases k with k | ⟨⟩
              exacts [(T.ev _ _ _ h).2.2.1 _ (cl3_self _), (T.evm _ _ h).2]), T.mn fun ω => ch (Ev z ω), sum_congr rfl fun k _ => T.cmn z.2 k, sum_elim']
          have e2 : ∑ k, (if z.1 = 0 ∧ HasG g z.2 ∧ C k then 0 else aPub z k) + ∑ k, (if HasG g z.2 ∧ C k then aPub (0, z.2) k else 0) = ∑ k, aPub z k := by
            rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
            rw [← hz]; by_cases h : HasG g z.2 ∧ C k
            · rw [if_pos ⟨h0, h⟩, if_pos h, zero_add]
            · rw [if_neg fun h' => h h'.2, if_neg h, add_zero]
          have e3 : (if z.1 = 0 ∧ Zn z.2 then 0 else aMain z) + (if Zn z.2 then aMain (0, z.2) else 0) = aMain z := by
            rw [← hz]; by_cases h : Zn z.2
            · rw [if_pos ⟨h0, h⟩, if_pos h, zero_add]
            · rw [if_neg fun h' => h h'.2, if_neg h, add_zero]
          linarith
        · have e : (fun ω => ch (EvM g Ev f1 ct z ω)) = fun ω => ch (Ev z fun i => f1 (ω (.inl i))) := funext fun ω => congrArg ch (propext ⟨fun h => h.2.1, fun h => ⟨ht, h, fun h => absurd h h0⟩⟩)
          rw [e, T.mn fun ω => ch (Ev z ω), sum_congr rfl fun k _ => if_neg fun h => h0 h.1, if_neg fun h => h0 h.1]; exact h1)
    (fun z k => (∀ k', k = .inl k' → ¬ (z.1 = 0 ∧ HasG g z.2 ∧ C k') ∧ (z.1 = 0 → ¬ HasG g z.2 → aPub z k' ≠ 0)) ∧ (k = .inr () → ¬ (z.1 = 0 ∧ Zn z.2)))
    (fun z k hk => by
      have h3 {P : Prop} (h : z.1 = 0 ∧ P) : ¬ (z.1 = 3 ∧ (g z.2).isSome) := fun h' => absurd (h.1.symm.trans h'.1) (by decide)
      rcases k with k | ⟨⟩
      · by_cases h : z.1 = 0 ∧ HasG g z.2 ∧ C k
        · dsimp only; rw [if_neg (h3 h)]; exact if_pos h
        · have h0 : aPub z k = 0 := by_contra fun h0 => hk ⟨fun k' e => by cases e; exact ⟨h, fun _ _ => h0⟩, fun e => by cases e⟩
          dsimp only [Sum.elim_inl]; rw [h0]; split_ifs <;> rfl
      · have h : z.1 = 0 ∧ Zn z.2 := by_contra fun h => hk ⟨fun k' e => (by cases e), fun _ => h⟩
        dsimp only; rw [if_neg (h3 h)]; exact if_pos h)
  exact ⟨P2, c1, h1, fun z ω k h => (h2 z ω k h).2, fun z ω k h => ((h2 z ω _ h).1.1 k rfl).1, fun z ω h => (h2 z ω _ h).1.2 rfl, fun x ω k h => ((h2 _ ω _ h).1.1 k rfl).2 rfl, h3, h4⟩

variable {A2 : Type} [Fintype A2] {P2 : IC1 H K_hub → Law A2} {f2 : A2 → A1} {c1 : Fin 4 × Fin H → (IC1 H K_hub → A2) → Option (K ⊕ Unit)}

/-- Tied lengths still available. -/
def EvU (g : Fin H → Option (Fin H)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (f1 : A1 → A) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) (f2 : A2 → A1) (d : Fin H) (ω : IC1 H K_hub → A2) : Prop :=
  ∃ y, g d = some y ∧ ct y (fun i => f2 (ω (.inl i))) = none ∧ Ev (3, d) fun i => f1 (f2 (ω (.inl (.inl i))))

omit [Fintype A] [Fintype K] [Fintype A1] [Fintype A2] in
theorem evU_iff {d y : Fin H} (hd : g d = some y) (ω : IC1 H K_hub → A2) : EvU g Ev f1 ct f2 d ω ↔ ct y (fun i => f2 (ω (.inl i))) = none ∧ Ev (3, d) fun i => f1 (f2 (ω (.inl (.inl i)))) :=
  ⟨fun ⟨y', h, h'⟩ => by rw [hd] at h; cases h; exact h', fun h => ⟨y, hd, h⟩⟩

omit [Fintype K] [Fintype A2] in
theorem evU_dep (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct) (hc : ∀ d y, g d = some y → cut < d.1) (d : Fin H) :
    Depends (gam2 cut eHub txB g Zn cz d) fun ω => ch (EvU g Ev f1 ct f2 d ω) := fun ω ω' h => by
  refine congrArg ch (propext ?_)
  cases hd : g d with
  | none =>
    have no : ∀ ω, ¬ EvU g Ev f1 ct f2 d ω := fun ω ⟨y, h, _⟩ => by rw [hd] at h; cases h
    exact iff_of_false (no _) (no _)
  | some y =>
    rw [gam2_some hd] at h; rw [evU_iff hd, evU_iff hd]
    refine and_congr (by rw [T.eq fun i hi => congrArg f2 (h _ (mem_union_left _ (mem_image_of_mem _ hi)))]) ?_
    have e : ∀ p ∈ hubLoc eHub (3, d), (sel p (fun i => f1 (f2 (ω (.inl (.inl i))))) ↔ sel p fun i => f1 (f2 (ω' (.inl (.inl i))))) := fun p hp =>
      ch_iff (S.sdep p _ _ fun i hi => congrArg (fun x => f1 (f2 x)) (h (.inl (.inl i)) (mem_union_right _ (mem_image.2 ⟨i, mem_biUnion.2 ⟨p, hp, hi⟩, rfl⟩))))
    exact ⟨fun h1 => S.etied d (hc d y hd) _ fun p hp h2 => S.esel _ _ h1 p hp ((e p hp).2 h2), fun h1 => S.etied d (hc d y hd) _ fun p hp h2 => S.esel _ _ h1 p hp ((e p hp).1 h2)⟩

/-- Remaining colours of the tied lengths. -/
structure C2St (cut : ℕ) (eHub : Fin K_hub → ℤ) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (C : K → Prop) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H))
    (aPub : Fin 4 × Fin H → K → ℝ) (aMain : Fin 4 × Fin H → ℝ) (f1 : A1 → A) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) (P2 : IC1 H K_hub → Law A2) (f2 : A2 → A1)
    {A3 : Type} [Fintype A3] (P3 : IC2 H K_hub → Law A3) (f3 : A3 → A2) (c2 : Fin H → (IC2 H K_hub → A3) → Option (K ⊕ Unit)) : Prop where
  mn : ∀ F : (IC1 H K_hub → A2) → ℝ, mean (product P3) (fun ω => F fun i => f3 (ω (.inl i))) = mean (product P2) F
  ev : ∀ d ω k, c2 d ω = some k → EvU g Ev f1 ct f2 d fun i => f3 (ω (.inl i))
  ok : ∀ d ω k, c2 d ω = some (.inl k) → ¬ C k
  dep : ∀ d k, Depends ((gam2 cut eHub txB g Zn cz d).image Sum.inl ∪ {Sum.inr d}) fun ω => ch (c2 d ω = some k)
  cmn : ∀ d k, mean (product P3) (fun ω => ch (c2 d ω = some k)) = if (g d).isSome then Sum.elim (fun k' => if C k' then 0 else aPub (3, d) k') (fun _ => aMain (3, d)) k else 0

theorem c2_stage [Nonempty A2] (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct)
    (hm : ∀ F : (ICt H K_hub → A1) → ℝ, mean (product P2) (fun ω => F fun i => f2 (ω (.inl i))) = mean (product P1) F) (hc : ∀ d y, g d = some y → cut < d.1) (a0 : ∀ z k, 0 ≤ aPub z k) (m0 : ∀ z, 0 ≤ aMain z)
    (cap : ∀ d y, g d = some y → ∑ k ∈ univ.filter C, aPub (0, y) k + ∑ k ∈ univ.filter (fun k => ¬ C k), aPub (3, d) k + aMain (3, d) ≤ mean (product P) fun ω => ch (Ev (3, d) ω)) :
    ∃ (P3 : IC2 H K_hub → Law (A2 × Option (K ⊕ Unit))) (c2 : Fin H → (IC2 H K_hub → A2 × Option (K ⊕ Unit)) → Option (K ⊕ Unit)), C2St cut eHub txB Ev C g Zn cz aPub aMain f1 ct P2 f2 P3 Prod.fst c2 := by
  obtain ⟨P3, c2, h1, h2, h3, h4⟩ := exists_alloc_ok P2 (EvU g Ev f1 ct f2) (gam2 cut eHub txB g Zn cz) (evU_dep S T hc)
    (fun d k => if (g d).isSome then Sum.elim (fun k' => if C k' then 0 else aPub (3, d) k') (fun _ => aMain (3, d)) k else 0)
    (fun d k => by
      dsimp only; split_ifs
      · cases k with
        | inl k' => dsimp only [Sum.elim_inl]; split_ifs; exacts [le_rfl, a0 _ _]
        | inr _ => exact m0 _
      · exact le_rfl)
    (fun d => by
      dsimp only; cases hd : g d with
      | none => exact (le_of_eq (sum_eq_zero fun k _ => if_neg (by simp))).trans (mean_nn _ fun _ => ch_nn _)
      | some y =>
        refine le_of_eq_of_le ((sum_congr rfl fun k _ => if_pos rfl).trans (sum_elim' _ _)) ?_
        have e : (fun ω => ch (EvU g Ev f1 ct f2 d ω)) = fun ω : IC1 H K_hub → A2 => ch (Ev (3, d) (fun i => f1 (f2 (ω (.inl (.inl i))))) ∧ ct y (fun i => f2 (ω (.inl i))) = none) :=
          funext fun ω => congrArg ch (propext ((evU_iff hd ω).trans and_comm))
        rw [e, hm fun ω => ch (Ev (3, d) (fun i => f1 (ω (.inl i))) ∧ ct y ω = none), mean_rest P1 (fun ω => Ev (3, d) fun i => f1 (ω (.inl i))) (ct y) (fun ω k h => by
              rcases k with k | ⟨⟩
              exacts [(T.ev _ _ _ h).2.2.2 d hd, absurd ⟨d, hd⟩ (T.zg y (T.evm _ _ h).1)]), T.mn fun ω => ch (Ev (3, d) ω),
          sum_congr rfl fun k _ => T.cmn y k, sum_elim', if_neg fun h => T.zg y h ⟨d, hd⟩, add_zero]
        have e1 : ∑ k, (if HasG g y ∧ C k then aPub (0, y) k else 0) = ∑ k ∈ univ.filter C, aPub (0, y) k := by
          rw [sum_filter]; exact sum_congr rfl fun k _ => by simp only [show HasG g y from ⟨d, hd⟩, true_and]
        have e2 : ∑ k, (if C k then 0 else aPub (3, d) k) = ∑ k ∈ univ.filter (fun k => ¬ C k), aPub (3, d) k := by
          rw [sum_filter]; exact sum_congr rfl fun k _ => by by_cases h : C k <;> simp [h]
        rw [e1, e2]; linarith [cap d y hd])
    (fun _ k => ∀ k', k = .inl k' → ¬ C k')
    (fun d k hk => by
      obtain ⟨k', hk⟩ := not_forall.1 hk; obtain ⟨rfl, h⟩ := Classical.not_imp.1 hk; replace h := not_not.1 h
      dsimp only; split_ifs
      · exact if_pos h
      · rfl)
  exact ⟨P3, c2, h1, fun d ω k h => (h2 d ω k h).2, fun d ω k h => (h2 d ω _ h).1 k rfl, h3, h4⟩

end LargeTrees.LongChains

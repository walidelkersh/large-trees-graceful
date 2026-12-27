import LargeTrees.LongChains.Hubs.StageDefs

/-! # Class 4: the hub stage exists -/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem hub_stage {H K_hub : ℕ} (cut : ℕ) {q : ℝ} (hF : Feasible H q)
    (small : ∀ x : Fin H, uProb q x + pProb q x ≤ 0.1)
    (t : ℕ → ℝ) (t0 : ∀ x, 0 ≤ t x) (t1 : ∀ x, t x ≤ 0.001) (tv : ∀ x, ¬ Val H x → t x = 0)
    (rsvP : Fin H → ℝ) (hrsv0 : ∀ x, 0 ≤ rsvP x) (hrsv_le : ∀ x : Fin H, rsvP x ≤ freeP cut q t (0, x))
    (eHub : Fin K_hub → ℤ) (bigOK : Fin K_hub → Fin H → Prop)
    (hOK_d : ∀ a y, bigOK a y → hubDist (eHub a) y < H)
    (tBig : Fin K_hub × Fin H → ℝ) (tBig0 : ∀ p, 0 ≤ tBig p) (tBig_ok : ∀ p, ¬ bigOK p.1 p.2 → tBig p = 0)
    (sBig0 sBig3 : Fin H → ℝ) (hsBig0 : ∀ x, sBig0 x = ∑ p : Fin K_hub × Fin H, if x ∈ cl3 p.2 then tBig p else 0)
    (hsBig3 : ∀ d, sBig3 d = ∑ p : Fin K_hub × Fin H, if hubDist (eHub p.1) p.2 = d.1 then tBig p else 0)
    (hθ : ∀ p : Fin K_hub × Fin H, bigOK p.1 p.2 → 1/4 ≤ 1 - ∑ x ∈ cl3 p.2, (1 - (freeP cut q t (0, x) - rsvP x)) - (1 - freeP cut q t (3, hubD eHub p)))
    (hfitBig : ∀ p : Fin K_hub × Fin H, 8 * tBig p ≤ 1)
    (hconfBig : ∀ p : Fin K_hub × Fin H, ∑ q' ∈ hubRiv eHub p, 8 * tBig q' ≤ 1/2) :
    ∃ (A0 : Type) (_ : Fintype A0) (A : Type) (_ : Fintype A) (_ : Nonempty A) (P0 : Tr2 H → Law A0) (base : (Tr2 H → A0) → Completion.Draw H → Hue)
      (rsv : Fin 4 × Fin H → (Tr2 H → A0) → Option Unit) (P : IBig H K_hub → Law A) (f : A → A0) (sel : Fin K_hub × Fin H → (IBig H K_hub → A) → Prop)
      (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (Fr : Fin 4 × Fin H → (Tr2 H → A0) → Prop) (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop),
      HubSt cut q t rsvP eHub bigOK tBig sBig0 sBig3 P0 base rsv P f sel txB Fr Ev := by
  -- gadgets, by `exists_gadgets` on `poolLaw q`
  have mb (i : Completion.Draw H) (c : Hue) : mean (poolProd H q) (fun ω => ch (ω i = c)) = (poolLaw q i).mass c :=
    (mean_coord _ i fun a => ch (a = c)).trans (mean_ch _ _)
  let main : ℕ → (Completion.Draw H → Hue) → Prop := fun i ω => ∀ h : i < H, ω (false, ⟨rk H i, rk_ltH h⟩) = 2
  let βg : ℕ → Finset (Completion.Draw H) := fun i => if h : i < H then {(false, ⟨rk H i, rk_ltH h⟩)} else ∅
  let mg : ℕ → ℝ := fun i => if h : i < H then 1 - (uProb q (⟨rk H i, rk_ltH h⟩ : Fin H) + pProb q (⟨rk H i, rk_ltH h⟩ : Fin H)) else 1
  have hβg (i) : (βg i).card ≤ 1 := by dsimp only [βg]; split_ifs <;> simp
  have hdepg (i) : Depends (βg i) fun ω => ch (main i ω) := fun ω ω' h => by
    dsimp only [main]
    by_cases hi : i < H
    · have := h (false, ⟨rk H i, rk_ltH hi⟩) (by dsimp only [βg]; rw [dif_pos hi]; exact mem_singleton_self _)
      simp only [this]
    · simp only [hi, IsEmpty.forall_iff]
  have hmg (i) : mean (product (poolLaw q)) (fun ω => ch (main i ω)) = mg i := by
    dsimp only [main, mg]
    by_cases hi : i < H
    · rw [dif_pos hi]; simp only [hi, forall_true_left]; exact (mb _ 2).trans (pool_mass hF _).2.2
    · rw [dif_neg hi]; simp only [hi, IsEmpty.forall_iff]
      rw [show (fun _ : Completion.Draw H → Hue => ch True) = fun _ => 1 from funext fun _ => ch_of trivial]; exact constant _ _
  have m9 (i) : 0.9 ≤ mg i := by
    dsimp only [mg]; split_ifs with hi
    · linarith [small ⟨rk H i, rk_ltH hi⟩]
    · norm_num
  obtain ⟨P₁, sel, g1, g2, g3, g4, g5, g6⟩ := exists_gadgets (τ := Unit) (H := H) (poolLaw q) βg main mg hdepg hmg m9
    (fun p => t (rk H p.1)) (fun _ => t0 _) (fun _ => by linarith [t1 (rk H ‹Fin H × Unit›.1)]) fun x => by
      have hc' : (rivals x).card ≤ 5 := by
        refine (card_le_card_of_injOn (t := Icc (x.1.1-2) (x.1.1+2)) (fun y => y.1.1) (fun y hy => ?_) fun y _ y' _ e => Prod.ext (Fin.ext e) rfl).trans (by rw [Nat.card_Icc]; omega)
        have := riv_near (mem_coe.1 hy); exact mem_coe.2 (mem_Icc.2 (by show x.1.1 - 2 ≤ y.1.1 ∧ y.1.1 ≤ x.1.1 + 2; omega))
      refine (sum_le_card_nsmul _ _ _ fun y _ => t1 _).trans ?_
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc') (by norm_num)).trans (by norm_num)
  have mrk (x : Fin H) (ω : Completion.Draw H → Hue) : main (ldep H x) ω ↔ ω (false, x) = 2 := by
    dsimp only [main]
    have e : (⟨rk H (ldep H x), rk_ltH (dep_lt x.2)⟩ : Fin H) = x := Fin.ext (rk_dep x.2)
    constructor
    · intro h; have := h (dep_lt x.2); rwa [e] at this
    · intro h _; rwa [e]
  have hsel (z : Fin 4 × Fin H) (ω ω' : Tr1 H → Hue × Bool) (h : ∀ i ∈ tz1 z, ω i = ω' i) (p : Fin H × Unit) (hp : Cov (ldep H z.2) p.1) : sel p ω ↔ sel p ω' := by
    refine ch_iff (g4 p ω ω' fun i hi => h i ?_)
    rcases un_or hi with hi | hi
    · obtain ⟨d, hd, rfl⟩ := im_ex hi
      obtain ⟨k, hk, hd⟩ := bi_ex hd
      replace hk := fi_an hk
      have hk' := hk.2
      dsimp only [βg] at hd
      split_ifs at hd with hk2
      · rw [mem_singleton.1 hd]; unfold Cov at hp hk'; refine mem_tz1 ?_ ?_ <;> simp only [tpos2, ldep_rkH hk2] <;> omega
      · simp at hd
    · unfold Cov at hp
      rcases un_or hi with hi | hi
      · obtain ⟨y, hy, rfl⟩ := im_ex hi; replace hy := in_or hy
        have : y.1.1 ≤ p.1.1 + 2 ∧ p.1.1 ≤ y.1.1 + 2 := by rcases hy with rfl | hy; exacts [by omega, riv_near hy]
        refine mem_tz1 ?_ ?_ <;> simp only [Function.comp, tpos2] <;> omega
      · rw [mem_singleton.1 hi]; refine mem_tz1 ?_ ?_ <;> simp only [tpos2] <;> omega
  have pool (i : Completion.Draw H) (c : Hue) : mean (product P₁) (fun ω => ch (bsc ω i = c)) = (poolLaw q i).mass c := by
    rw [← mb i c]; exact g1 fun ω => ch (ω i = c)
  have hEv_mean (z : Fin 4 × Fin H) : freeP cut q t z ≤ mean (product P₁) fun ω => ch (Ev cut sel z ω) := by
    obtain ⟨c, x⟩ := z
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc' with rfl | rfl | rfl | rfl
    · have e1 : (fun ω => ch (Ev cut sel (0, x) ω)) = fun ω => ch ((main (ldep H x) fun i => (ω (Sum.inl i)).1) ∧ ∀ p : Fin H × Unit, Cov (ldep H x) p.1 → ¬ sel p ω) :=
        funext fun ω => congrArg ch (propext (ev0.trans (and_congr_left fun _ => (mrk x (bsc ω)).symm)))
      rw [e1, g6]
      have e2 : mg (ldep H x) = 1 - (uProb q x + pProb q x) := by
        dsimp only [mg]; rw [dif_pos (dep_lt x.2)]
        rw [show (⟨rk H (ldep H x), rk_ltH (dep_lt x.2)⟩ : Fin H) = x from Fin.ext (rk_dep x.2)]
      have e3 := cov_sum t t0 tv x
      show 1 - (uProb q x + pProb q x) - (t x + t (H - x) + t (H - 1 - x)) ≤ _
      rw [e2]; linarith
    · show t x ≤ _
      by_cases hv : Val H x
      · have e1 : (fun ω => ch (Ev cut sel (1, x) ω)) = fun ω => ch (sel (psc x) ω) := funext fun ω => by rw [ev1, and_iff_right hv]
        rw [e1, g5]; dsimp only [psc]; rw [rk_dep x.2]
      · rw [tv _ hv]; exact mean_nn _ fun _ => ch_nn _
    · show uProb q x ≤ _
      have e1 : (fun ω => ch (Ev cut sel (2, x) ω)) = fun ω => ch (bsc ω (false, x) = 0) := funext fun ω => by rw [ev2]
      rw [e1, pool, (pool_mass hF _).1]; exact le_rfl
    · show (if x.1 ≤ cut then 1 - dProb q x else 1) ≤ _
      by_cases hx : x.1 ≤ cut
      swap
      · rw [if_neg hx, show (fun ω => ch (Ev cut sel (3, x) ω)) = fun _ => 1 from funext fun ω => ch_of (ev3.2 fun h => absurd h hx), constant]
      rw [if_pos hx]
      have e1 : (fun ω => ch (Ev cut sel (3, x) ω)) = fun ω => 1 - ch (bsc ω (true, x) = 1) := funext fun ω => by
        rw [ev3, forall_prop_of_true hx]
        by_cases h : bsc ω (true, x) = 1
        · rw [ch_not (not_not.2 h), ch_of h, sub_self]
        · rw [ch_of h, ch_not h, sub_zero]
      rw [e1, RandomTree.Colour.sub, constant, pool, (pool_mass hF _).2.1]; exact le_rfl
  have cen {x : Fin H} {ω} (h : Ev cut sel (1, x) ω) {y : Fin H} (hy : y.1 ∈ cell H (1, x)) : bsc ω (false, y) = 2 :=
    (mrk y _).1 (g2 _ ω (ev1.1 h).2 _ ((cell_cov (ev1.1 h).1 y.2).1 hy))
  have cl {x : Fin H} {c : Fin 4} (hc' : c ≠ 1) {y : ℕ} (h : y ∈ cell H (c, x)) : y = x := h.elim id fun h => absurd h.1 hc'
  have hdis {z z' : Fin 4 × Fin H} {ω} (n : z.1 ≠ 3) (n' : z'.1 ≠ 3) (hz : Ev cut sel z ω) (hz' : Ev cut sel z' ω) {y : ℕ} (hy : y ∈ cell H z) (hy' : y ∈ cell H z') : z = z' := by
    have key0 {x x' : Fin H} (h : Ev cut sel (0, x) ω) (h' : Ev cut sel (1, x') ω) (hx : x.1 ∈ cell H (1, x')) : False := (ev0.1 h).2 _ ((cell_cov (ev1.1 h').1 x.2).1 hx) (ev1.1 h').2
    have key2 {x x' : Fin H} (h : Ev cut sel (2, x) ω) (h' : Ev cut sel (1, x') ω) (hx : x.1 ∈ cell H (1, x')) : False := by have := cen h' hx; rw [ev2.1 h] at this; exact absurd this (by decide)
    have key02 {x : Fin H} (h : Ev cut sel (0, x) ω) (h' : Ev cut sel (2, x) ω) : False := by have := (ev0.1 h).1; rw [ev2.1 h'] at this; exact absurd this (by decide)
    obtain ⟨c, x⟩ := z; obtain ⟨c', x'⟩ := z'; dsimp only at n n'
    have c3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    have c3' : c' = 0 ∨ c' = 1 ∨ c' = 2 := by omega
    rcases c3 with rfl | rfl | rfl <;> rcases c3' with rfl | rfl | rfl
    · rw [Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy'))]
    · rw [cl (by decide) hy] at hy'; exact (key0 hz hz' hy').elim
    · obtain rfl : x = x' := Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy')); exact (key02 hz hz').elim
    · rw [cl (by decide) hy'] at hy; exact (key0 hz' hz hy).elim
    · have yH : y < H := by have := (ev1.1 hz).1.1; have := x.2; rcases hy with h | ⟨-, h | h⟩ <;> dsimp only at h <;> omega
      have := g3 _ _ ω _ (ev1.1 hz).2 (ev1.1 hz').2 ((cell_cov (ev1.1 hz).1 yH).1 hy) ((cell_cov (ev1.1 hz').1 yH).1 hy')
      rw [ldep_inj (congrArg (fun p : Fin H × Unit => p.1.1) this)]
    · rw [cl (by decide) hy'] at hy; exact (key2 hz' hz hy).elim
    · obtain rfl : x = x' := Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy')); exact (key02 hz' hz).elim
    · rw [cl (by decide) hy] at hy'; exact (key2 hz hz' hy').elim
    · rw [Fin.ext ((cl (by decide) hy).symm.trans (cl (by decide) hy'))]
  -- reserved labels: `exists_alloc` for `rsv` only, with the palette on `Tr2 H`
  let β1 : Fin 4 × Fin H → Finset (Tr1 H) := fun z => if z.1 = 3 ∧ cut < z.2.1 then ∅ else tz1 z
  have hβ1 (z) : Depends (β1 z) fun ω => ch (Ev cut sel z ω) := by
    dsimp only [β1]; split_ifs with h
    · obtain ⟨c, d⟩ := z; obtain ⟨rfl, h⟩ := h
      have e : ∀ ω, Ev cut sel (3, d) ω := fun ω => ev3.2 fun h' => absurd h' (not_le.2 h)
      exact fun ω ω' _ => (ch_of (e ω)).trans (ch_of (e ω')).symm
    · exact ev_dep hsel z
  obtain ⟨P_rsv, col_rsv, pr1, pr2, pr3, pr4⟩ := exists_alloc P₁ (Ev cut sel) β1 hβ1
    (fun z (_ : Unit) => if z.1 = 0 then rsvP z.2 else 0)
    (fun z _ => by dsimp only; split_ifs; exacts [hrsv0 z.2, le_rfl])
    (fun z => by
      simp only [Fintype.sum_unique]; split_ifs with hz
      · obtain ⟨c, x⟩ := z; dsimp only at hz; subst hz; exact (hrsv_le x).trans (hEv_mean (0, x))
      · exact mean_nn _ fun _ => ch_nn _)
  let base_rsv : (Tr2 H → (Hue × Bool) × Option Unit) → Completion.Draw H → Hue := fun ω => bsc fun i => (ω (.inl i)).1
  have hrsv_dep (z k) : Depends (tzN z) fun ω => ch (col_rsv z ω = some k) := by
    refine Depends.sub (pr3 z k) fun i hi => ?_
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      dsimp only [β1] at hj; split_ifs at hj
      · exact absurd hj (not_mem_empty _)
      · exact (fi_an hj).2
    · rw [mem_singleton.1 hi]
      exact mem_filter.2 ⟨mem_univ _, by simp only [tpos2]; omega, by simp only [tpos2]; omega⟩
  have hpal_rsv : Pal cut q P_rsv base_rsv col_rsv (fun z _ => if z.1 = 0 then rsvP z.2 else 0) :=
    ⟨fun F => (pr1 fun ω => F (bsc ω)).trans (g1 F),
     ⟨tzN, fun z => (tzN_card z).trans (by norm_num), fun i => (tzN_few i).trans (by norm_num), fun _ _ => rfl, hrsv_dep⟩,
     pr4,
     fun i ω ω' h => by
       have := h (.inl (.inl i)) (mem_filter.2 ⟨mem_univ _, rfl⟩)
       show (((ω (.inl (.inl i))).1.1.1 : ℕ) : ℝ) = (((ω' (.inl (.inl i))).1.1.1 : ℕ) : ℝ)
       rw [this],
     fun x k ω h => (ev0.1 (pr2 _ _ _ h)).1,
     fun x k ω h => ⟨(ev1.1 (pr2 _ _ _ h)).1, fun y hy => cen (pr2 _ _ _ h) hy⟩,
     fun x k ω h => ev2.1 (pr2 _ _ _ h),
     fun d k ω h hd => ev3.1 (pr2 _ _ _ h) hd,
     fun z z' k k' ω n n' hne h h' => Set.disjoint_left.2 fun y hy hy' => hne (hdis n n' (pr2 _ _ _ h) (pr2 _ _ _ h') hy hy')⟩
  -- big hubs: `exists_colors_var` for `selBig` on the events `Ev` without reserved labels
  let dOf : Fin K_hub × Fin H → Fin H := fun p => ⟨hubDist (eHub p.1) p.2 % H, Nat.mod_lt _ (by have := p.2.2; omega)⟩
  let EvR : Fin 4 × Fin H → (Tr2 H → (Hue × Bool) × Option Unit) → Prop := fun z ω =>
    Ev cut sel z (fun i => (ω (.inl i)).1) ∧ (z.1 = 0 → col_rsv z ω = none)
  have hEvR_dep (z) : Depends (tzN z) fun ω => ch (EvR z ω) := by
    have hd1 : Depends (tzN z) fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) := fun ω ω' h => by
      by_cases h3 : z.1 = 3 ∧ cut < z.2.1
      · obtain ⟨c, d⟩ := z; obtain ⟨rfl, h3⟩ := h3
        dsimp only at h3 ⊢
        rw [ch_of (ev3.2 fun h' => absurd h' (not_le.2 h3)), ch_of (ev3.2 fun h' => absurd h' (not_le.2 h3))]
      · exact hβ1 z _ _ fun i hi => by
          have h' : i ∈ tz1 z := by dsimp only [β1] at hi; rwa [if_neg h3] at hi
          exact congrArg Prod.fst (h (.inl i) (fi_an h').2)
    by_cases hz : z.1 = 0
    · have heq_f : (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) - ch (col_rsv z ω = some ()) := by
        funext ω; by_cases hr : col_rsv z ω = some ()
        · rw [ch_of hr, ch_of (pr2 z ω () hr), sub_self, ch_not (by intro h; have := h.2 hz; rw [hr] at this; cases this)]
        · rw [ch_not hr, sub_zero]
          have hnone : col_rsv z ω = none := by cases hc0 : col_rsv z ω with | none => rfl | some u => cases u; exact absurd hc0 hr
          by_cases he : Ev cut sel z (fun i => (ω (.inl i)).1)
          · rw [ch_of ⟨he, fun _ => hnone⟩, ch_of he]
          · rw [ch_not fun h => he h.1, ch_not he]
      exact fun ω ω' h => by
        change ch (EvR z ω) = ch (EvR z ω')
        rw [congrFun heq_f ω, congrFun heq_f ω']
        exact congrArg₂ (· - ·) (hd1 ω ω' h) (hrsv_dep z () ω ω' h)
    · rw [show (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) from funext fun ω => by simp [EvR, hz]]
      exact hd1
  have hEvR_dep1 (z) : Depends ((tz1 z).image Sum.inl ∪ if z.1 = 0 then {Sum.inr z} else ∅) fun ω => ch (EvR z ω) := by
    have hd1 : Depends ((tz1 z).image Sum.inl) fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) := fun ω ω' h => by
      by_cases h3 : z.1 = 3 ∧ cut < z.2.1
      · obtain ⟨c, d⟩ := z; obtain ⟨rfl, h3⟩ := h3
        dsimp only at h3 ⊢
        rw [ch_of (ev3.2 fun h' => absurd h' (not_le.2 h3)), ch_of (ev3.2 fun h' => absurd h' (not_le.2 h3))]
      · exact hβ1 z _ _ fun i hi => by
          have h' : i ∈ tz1 z := by dsimp only [β1] at hi; rwa [if_neg h3] at hi
          exact congrArg Prod.fst (h (.inl i) (mem_image_of_mem _ h'))
    by_cases hz : z.1 = 0
    · have heq_f : (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) - ch (col_rsv z ω = some ()) := by
        funext ω; by_cases hr : col_rsv z ω = some ()
        · rw [ch_of hr, ch_of (pr2 z ω () hr), sub_self, ch_not (by intro h; have := h.2 hz; rw [hr] at this; cases this)]
        · rw [ch_not hr, sub_zero]
          have hnone : col_rsv z ω = none := by cases hc0 : col_rsv z ω with | none => rfl | some u => cases u; exact absurd hc0 hr
          by_cases he : Ev cut sel z (fun i => (ω (.inl i)).1)
          · rw [ch_of ⟨he, fun _ => hnone⟩, ch_of he]
          · rw [ch_not fun h => he h.1, ch_not he]
      rw [heq_f, if_pos hz]
      have hsub1 : β1 z ⊆ tz1 z := fun i hi => by dsimp only [β1] at hi; rwa [if_neg (show ¬ (z.1 = 3 ∧ cut < z.2.1) by omega)] at hi
      have hd2 : Depends ((tz1 z).image Sum.inl ∪ {Sum.inr z}) fun ω => ch (col_rsv z ω = some ()) :=
        Depends.sub (pr3 z ()) (union_subset_union_left (image_subset_image hsub1))
      exact fun ω ω' h => by
        have e1 : ch (Ev cut sel z (fun i => (ω (.inl i)).1)) = ch (Ev cut sel z (fun i => (ω' (.inl i)).1)) :=
          Depends.sub hd1 subset_union_left ω ω' h
        have e2 : ch (col_rsv z ω = some ()) = ch (col_rsv z ω' = some ()) := hd2 ω ω' h
        dsimp only; rw [e1, e2]
    · rw [show (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) from funext fun ω => by simp [EvR, hz], if_neg hz, union_empty]
      exact hd1
  have hEvR_mean (z) : freeP cut q t z - (if z.1 = 0 then rsvP z.2 else 0) ≤ mean (product P_rsv) fun ω => ch (EvR z ω) := by
    by_cases hz : z.1 = 0
    · have e : (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) - ch (col_rsv z ω = some ()) := by
        funext ω; by_cases hr : col_rsv z ω = some ()
        · rw [ch_of hr, ch_of (pr2 z ω () hr), sub_self, ch_not (by intro h; have := h.2 hz; rw [hr] at this; cases this)]
        · rw [ch_not hr, sub_zero]
          have hnone : col_rsv z ω = none := by cases hc0 : col_rsv z ω with | none => rfl | some u => cases u; exact absurd hc0 hr
          by_cases he : Ev cut sel z (fun i => (ω (.inl i)).1)
          · rw [ch_of ⟨he, fun _ => hnone⟩, ch_of he]
          · rw [ch_not fun h => he h.1, ch_not he]
      rw [e, RandomTree.Colour.sub, pr1 fun ω => ch (Ev cut sel z ω), pr4 z (), if_pos hz]
      exact sub_le_sub_right (hEv_mean z) _
    · rw [show (fun ω : Tr2 H → (Hue × Bool) × Option Unit => ch (EvR z ω)) = fun ω => ch (Ev cut sel z (fun i => (ω (.inl i)).1)) from funext fun ω => by simp [EvR, hz],
        pr1 fun ω => ch (Ev cut sel z ω), if_neg hz, sub_zero]
      exact hEv_mean z
  let θBig : Fin K_hub × Fin H → (Tr2 H → (Hue × Bool) × Option Unit) → Prop :=
    fun p ω => bigOK p.1 p.2 ∧ (∀ x ∈ cl3 p.2, EvR (0, x) ω) ∧ EvR (3, dOf p) ω
  let βBig : Fin K_hub × Fin H → Finset (Tr2 H) := fun p =>
    if bigOK p.1 p.2 then ((cl3 p.2).biUnion fun x => (tz1 (0, x)).image Sum.inl ∪ {Sum.inr (0, x)}) ∪ ((tz1 (3, dOf p)).image Sum.inl) else ∅
  have hβBig_sub (p) : βBig p ⊆ ((cl3 p.2).biUnion fun x => tzN (0, x)) ∪ tzN (3, dOf p) := by
    dsimp only [βBig]; split_ifs
    · refine union_subset_union (fun i hi => ?_) fun i hi => ?_
      · obtain ⟨x, hx, hi⟩ := mem_biUnion.1 hi
        refine mem_biUnion.2 ⟨x, hx, ?_⟩
        rcases mem_union.1 hi with hi | hi
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; exact (fi_an hj).2
        · rw [mem_singleton.1 hi]; exact mem_filter.2 ⟨mem_univ _, by simp only [tpos2]; omega, by simp only [tpos2]; omega⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; exact (fi_an hj).2
    · exact empty_subset _
  have hβBig_card (p) : (βBig p).card ≤ 224 :=
    (card_le_card (hβBig_sub p)).trans ((card_union_le _ _).trans ((Nat.add_le_add ((card_biUnion_le_card_mul _ _ 56 fun x _ => tzN_card _).trans (Nat.mul_le_mul_right 56 (cl3_card p.2))) (tzN_card (3, dOf p))).trans (by omega)))
  have hθBig_dep (p) : Depends (βBig p) fun ω => ch (θBig p ω) := fun ω ω' h => by
    refine congrArg ch (propext ?_)
    by_cases hok : bigOK p.1 p.2
    swap
    · exact iff_of_false (fun h => hok h.1) fun h => hok h.1
    dsimp only [βBig] at h; rw [if_pos hok] at h
    refine and_congr_right fun _ => and_congr (forall_congr' fun x => imp_congr_right fun hx => ?_) ?_
    · have d0 := hEvR_dep1 (0, x); rw [if_pos (rfl : ((0 : Fin 4), x).1 = 0)] at d0
      exact ch_iff (d0 ω ω' fun i hi => h i (mem_union_left _ (mem_biUnion.2 ⟨x, hx, hi⟩)))
    · have d3 := hEvR_dep1 (3, dOf p); rw [if_neg (by decide : ¬ (3 : Fin 4) = 0), union_empty] at d3
      exact ch_iff (d3 ω ω' fun i hi => h i (mem_union_right _ hi))
  have hθBig_mean_ge (p) (hok : bigOK p.1 p.2) : 1/4 ≤ mean (product P_rsv) fun ω => ch (θBig p ω) := by
    have h1 : ∀ ω, 1 - ∑ x ∈ cl3 p.2, (1 - ch (EvR (0, x) ω)) - (1 - ch (EvR (3, dOf p) ω)) ≤ ch (θBig p ω) := fun ω => by
      have n0 : ∀ E : Prop, 0 ≤ 1 - ch E := fun E => by have := ch_le E; linarith
      by_cases h3 : EvR (3, dOf p) ω
      · by_cases h0 : ∀ x ∈ cl3 p.2, EvR (0, x) ω
        · rw [ch_of h3, ch_of (show θBig p ω from ⟨hok, h0, h3⟩)]
          have : 0 ≤ ∑ x ∈ cl3 p.2, (1 - ch (EvR (0, x) ω)) := sum_nonneg fun _ _ => n0 _
          linarith
        · push_neg at h0; obtain ⟨x, hx, hn⟩ := h0
          have : 1 - ch (EvR (0, x) ω) ≤ ∑ x ∈ cl3 p.2, (1 - ch (EvR (0, x) ω)) := single_le_sum (f := fun x => 1 - ch (EvR (0, x) ω)) (fun _ _ => n0 _) hx
          rw [ch_not hn] at this; rw [ch_of h3]; linarith [ch_nn (θBig p ω)]
      · have : 0 ≤ ∑ x ∈ cl3 p.2, (1 - ch (EvR (0, x) ω)) := sum_nonneg fun _ _ => n0 _
        rw [ch_not h3]; linarith [ch_nn (θBig p ω)]
    refine (hθ p hok).trans (le_trans ?_ (mono (product P_rsv) h1))
    rw [RandomTree.Colour.sub, RandomTree.Colour.sub, RandomTree.Colour.sub, constant, mean_sum]
    have m3 := hEvR_mean (3, dOf p); rw [if_neg (by decide : ¬ ((3 : Fin 4) = 0)), sub_zero] at m3
    refine sub_le_sub (sub_le_sub_left (sum_le_sum fun x _ => ?_) _) (sub_le_sub_left m3 _)
    have m0 := hEvR_mean (0, x); rw [if_pos rfl] at m0
    rw [RandomTree.Colour.sub, constant]; exact sub_le_sub_left m0 _
  obtain ⟨P_big, selBig, sb1, sb2, sb3, sb4, sb5⟩ := exists_colors_var P_rsv θBig βBig hθBig_dep (rivBig eHub bigOK)
    (fun p h => (mem_filter.1 (mem_filter.1 h).1).2.1 rfl) tBig tBig0
    (fun p hp => by linarith [hfitBig p, hθBig_mean_ge p (by_contra fun h => hp.ne' (tBig_ok p h))])
    (fun p => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q' _ _ => by
        split_ifs; exacts [le_rfl, div_nonneg (mul_nonneg zero_le_two (tBig0 q')) (mean_nn _ fun _ => ch_nn _)]).trans
      ((sum_le_sum fun q' _ => by
        split_ifs with hq'
        · linarith [tBig0 q']
        · have h1 := hθBig_mean_ge q' (by_contra fun h => hq' (tBig_ok q' h))
          rw [div_le_iff₀ (by linarith)]; nlinarith [tBig0 q']).trans (hconfBig p)))
  -- `txB p`: empty when `¬ bigOK p.1 p.2` (since `selBig p` is always false there).
  let I_big := Tr2 H ⊕ ((Fin K_hub × Fin H) ⊕ (Fin K_hub × Fin H))
  let txB : Fin K_hub × Fin H → Finset I_big := fun p =>
    if bigOK p.1 p.2 then (βBig p).image Sum.inl ∪ ((insert p (rivBig eHub bigOK p)).image (Sum.inr ∘ Sum.inl) ∪ {Sum.inr (Sum.inr p)}) else ∅
  have hsb_dep (p) : Depends (txB p) fun ω => ch (selBig p ω) := by
    dsimp only [txB]; split_ifs with hok
    · exact sb4 p
    · rw [show (fun ω => ch (selBig p ω)) = fun _ => 0 from funext fun ω => ch_not fun h => hok (sb2 p ω h).1]
      exact fun _ _ _ => rfl
  have htxB_card (p) : (txB p).card ≤ 226 + 7*K_hub := by
    dsimp only [txB]; split_ifs
    · have h1 : ((βBig p).image (Sum.inl : Tr2 H → I_big)).card ≤ 224 := card_image_le.trans (hβBig_card p)
      have h2 : ((insert p (rivBig eHub bigOK p)).image (Sum.inr ∘ Sum.inl : Fin K_hub × Fin H → I_big)).card ≤ 7 * K_hub + 1 := by
        refine card_image_le.trans ((card_insert_le _ _).trans ?_)
        exact Nat.add_le_add_right ((card_filter_le _ _).trans (hubRiv_card eHub p)) 1
      have h3 : ({Sum.inr (Sum.inr p)} : Finset I_big).card = 1 := card_singleton _
      have hu1 := card_union_le ((βBig p).image (Sum.inl : Tr2 H → I_big)) ((insert p (rivBig eHub bigOK p)).image (Sum.inr ∘ Sum.inl : Fin K_hub × Fin H → I_big) ∪ {Sum.inr (Sum.inr p)})
      have hu2 := card_union_le ((insert p (rivBig eHub bigOK p)).image (Sum.inr ∘ Sum.inl : Fin K_hub × Fin H → I_big)) {Sum.inr (Sum.inr p)}
      exact (hu1.trans (Nat.add_le_add h1 (hu2.trans (Nat.add_le_add h2 h3.le)))).trans (by omega)
    · simp
  have hfew_txB (j : I_big) : (univ.filter fun p : Fin K_hub × Fin H => j ∈ txB p).card ≤ 700 * (K_hub + 1)^2 := by
    cases j with
    | inl i =>
      have e : (univ.filter fun p : Fin K_hub × Fin H => Sum.inl i ∈ txB p) ⊆
          (univ.filter fun p : Fin K_hub × Fin H => ∃ x ∈ cl3 p.2, i ∈ tzN (0, x)) ∪
          (univ.filter fun p : Fin K_hub × Fin H => bigOK p.1 p.2 ∧ i ∈ tzN (3, dOf p)) := fun p hp => by
        have h := (mem_filter.1 hp).2
        dsimp only [txB] at h; split_ifs at h with hok
        · have h' : i ∈ βBig p := by
            rcases mem_union.1 h with h1 | h1
            · obtain ⟨i', hi', he⟩ := mem_image.1 h1; exact (Sum.inl.inj he) ▸ hi'
            · rcases mem_union.1 h1 with h2 | h2
              · obtain ⟨q', -, he⟩ := mem_image.1 h2; cases he
              · cases mem_singleton.1 h2
          rcases mem_union.1 (hβBig_sub p h') with h1 | h1
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_biUnion.1 h1⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hok, h1⟩)
        · exact absurd h (not_mem_empty _)
      have c1 : (univ.filter fun p : Fin K_hub × Fin H => ∃ x ∈ cl3 p.2, i ∈ tzN (0, x)).card ≤ 168 * K_hub := by
        let F : Finset (Fin H) := (univ.filter fun z : Fin 4 × Fin H => i ∈ tzN z).image Prod.snd
        have hFc : F.card ≤ 56 := card_image_le.trans (by convert tzN_few i)
        refine (card_le_card (t := (univ : Finset (Fin K_hub)) ×ˢ F.biUnion fun x => univ.filter fun y : Fin H => x ∈ cl3 y) fun p hp => ?_).trans ?_
        · obtain ⟨x, hx, hi⟩ := (mem_filter.1 hp).2
          exact mem_product.2 ⟨mem_univ _, mem_biUnion.2 ⟨x, mem_image.2 ⟨(0, x), mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩, mem_filter.2 ⟨mem_univ _, hx⟩⟩⟩
        · rw [card_product, card_univ, Fintype.card_fin]
          have h1 := (card_biUnion_le_card_mul F (fun x => univ.filter fun y : Fin H => x ∈ cl3 y) 3 fun x _ => cl3_inv x).trans (Nat.mul_le_mul_right 3 hFc)
          have := Nat.mul_le_mul_left K_hub h1; linarith
      have c2 : (univ.filter fun p : Fin K_hub × Fin H => bigOK p.1 p.2 ∧ i ∈ tzN (3, dOf p)).card ≤ 112 * K_hub := by
        let F : Finset (Fin H) := (univ.filter fun z : Fin 4 × Fin H => i ∈ tzN z).image Prod.snd
        have hFc : F.card ≤ 56 := card_image_le.trans (by convert tzN_few i)
        refine (card_le_mul_card_image_of_maps_to (t := F) (f := dOf)
          (fun p hp => mem_image.2 ⟨(3, dOf p), mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩, rfl⟩)
          (2 * K_hub) fun d _ => ?_).trans (by have := Nat.mul_le_mul_right (2 * K_hub) hFc; linarith)
        refine (card_le_card (t := univ.filter fun p : Fin K_hub × Fin H => hubDist (eHub p.1) p.2 = d.1) fun p hp => ?_).trans (hubDist_cnt eHub d.1)
        obtain ⟨hp1, hdp⟩ := mem_filter.1 hp
        have hok := (mem_filter.1 hp1).2.1
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have := congrArg Fin.val hdp
        dsimp only [dOf] at this
        rwa [Nat.mod_eq_of_lt (hOK_d p.1 p.2 hok)] at this
      exact (card_le_card e).trans ((card_union_le _ _).trans (by nlinarith))
    | inr s =>
      cases s with
      | inl q' =>
        have e : (univ.filter fun p : Fin K_hub × Fin H => Sum.inr (Sum.inl q') ∈ txB p) ⊆ insert q' (hubRiv eHub q') := fun p hp => by
          have h := (mem_filter.1 hp).2
          dsimp only [txB] at h; split_ifs at h
          · rcases mem_union.1 h with h1 | h1
            · obtain ⟨j, -, he⟩ := mem_image.1 h1; cases he
            · rcases mem_union.1 h1 with h2 | h2
              · obtain ⟨q'', hq'', he⟩ := mem_image.1 h2
                have : q'' = q' := Sum.inl.inj (Sum.inr.inj he); subst this
                rcases mem_insert.1 hq'' with rfl | hq''
                · exact mem_insert_self _ _
                · have hrv := (mem_filter.1 (mem_filter.1 hq'').1).2
                  exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hrv.1.symm, hrv.2.imp (fun h h' => h h'.symm) Eq.symm⟩)
              · cases mem_singleton.1 h2
          · exact absurd h (not_mem_empty _)
        exact (card_le_card e).trans ((card_insert_le _ _).trans (by have := hubRiv_card eHub q'; nlinarith))
      | inr q' =>
        have e : (univ.filter fun p : Fin K_hub × Fin H => Sum.inr (Sum.inr q') ∈ txB p) ⊆ {q'} := fun p hp => by
          have h := (mem_filter.1 hp).2
          dsimp only [txB] at h; split_ifs at h
          · rcases mem_union.1 h with h1 | h1
            · obtain ⟨j, -, he⟩ := mem_image.1 h1; cases he
            · rcases mem_union.1 h1 with h2 | h2
              · obtain ⟨q'', -, he⟩ := mem_image.1 h2; cases he
              · exact mem_singleton.2 (Sum.inr.inj (Sum.inr.inj (mem_singleton.1 h2))).symm
          · exact absurd h (not_mem_empty _)
        exact (card_le_card e).trans (by rw [card_singleton]; have : 1 ≤ (K_hub + 1)^2 := Nat.one_le_pow _ _ (by omega); omega)
  let Ev' : Fin 4 × Fin H → (I_big → (((Hue × Bool) × Option Unit) × Bool)) → Prop := fun z ω =>
    EvR z (fun i => (ω (Sum.inl i)).1) ∧ ∀ p ∈ hubLoc eHub z, ¬ selBig p ω
  let γ' : Fin 4 × Fin H → Finset I_big := fun z =>
    ((if z.1 = 3 ∧ cut < z.2.1 then ∅ else (tz1 z).image (Sum.inl ∘ Sum.inl)) ∪
     (if z.1 = 0 then {Sum.inl (Sum.inr z)} else ∅)) ∪ (hubLoc eHub z).biUnion txB
  have hEv'_dep (z) : Depends (γ' z) fun ω => ch (Ev' z ω) := fun ω ω' h => by
    have h1 : EvR z (fun i => (ω (Sum.inl i)).1) ↔ EvR z (fun i => (ω' (Sum.inl i)).1) := by
      refine ch_iff (Eq.symm (Eq.symm ?_))
      by_cases h3 : z.1 = 3 ∧ cut < z.2.1
      · obtain ⟨c, d⟩ := z; obtain ⟨rfl, h3⟩ := h3
        have ht : ∀ ω'' : I_big → (((Hue × Bool) × Option Unit) × Bool), EvR (3, d) (fun i => (ω'' (Sum.inl i)).1) :=
          fun _ => ⟨ev3.2 fun h' => absurd h' (not_le.2 h3), by simp⟩
        rw [ch_of (ht ω), ch_of (ht ω')]
      · have e1 : ch (EvR z (fun i => (ω (Sum.inl i)).1)) = ch (EvR z (fun i => (ω' (Sum.inl i)).1)) :=
          hEvR_dep1 z (fun i => (ω (Sum.inl i)).1) (fun i => (ω' (Sum.inl i)).1) fun i hi => by
            have hi' : (Sum.inl i : I_big) ∈ ((if z.1 = 3 ∧ cut < z.2.1 then (∅ : Finset I_big) else (tz1 z).image (Sum.inl ∘ Sum.inl)) ∪
                (if z.1 = 0 then ({Sum.inl (Sum.inr z)} : Finset I_big) else ∅)) := by
              rw [if_neg h3]
              rcases mem_union.1 hi with hi | hi
              · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; exact mem_union_left _ (mem_image.2 ⟨j, hj, rfl⟩)
              · by_cases hz : z.1 = 0
                · rw [if_pos hz] at hi ⊢
                  rw [mem_singleton.1 hi]; exact mem_union_right _ (mem_singleton_self _)
                · rw [if_neg hz] at hi; exact absurd hi (not_mem_empty _)
            have hi'' : Sum.inl i ∈ γ' z := mem_union_left _ hi'
            exact congrArg Prod.fst (h (.inl i) hi'')
        exact e1
    have h2 : (∀ p ∈ hubLoc eHub z, ¬ selBig p ω) ↔ (∀ p ∈ hubLoc eHub z, ¬ selBig p ω') :=
      forall_congr' fun p => imp_congr_right fun hp => not_congr (ch_iff (hsb_dep p ω ω' fun i hi => h i (mem_union_right _ (mem_biUnion.2 ⟨p, hp, hi⟩))))
    exact congrArg ch (propext (and_congr h1 h2))
  have hEv'_mean (z) : freeP cut q t z - (if z.1 = 0 then rsvP z.2 + sBig0 z.2 else if z.1 = 3 then sBig3 z.2 else 0) ≤
      mean (product P_big) fun ω => ch (Ev' z ω) := by
    have sub_disj (S : Finset (Fin K_hub × Fin H)) (hS : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → ∀ ω, ¬ (selBig p ω ∧ selBig p' ω))
        (himp : ∀ p ∈ S, ∀ ω, selBig p ω → EvR z (fun i => (ω (Sum.inl i)).1)) :
        mean (product P_big) (fun ω => ch (EvR z (fun i => (ω (Sum.inl i)).1) ∧ ∀ p ∈ S, ¬ selBig p ω)) =
          mean (product P_rsv) (fun ω => ch (EvR z ω)) - ∑ p ∈ S, tBig p := by
      have e : (fun ω => ch (EvR z (fun i => (ω (Sum.inl i)).1) ∧ ∀ p ∈ S, ¬ selBig p ω)) =
          fun ω => ch (EvR z (fun i => (ω (Sum.inl i)).1)) - ∑ p ∈ S, ch (selBig p ω) := by
        funext ω
        by_cases hs : ∃ p ∈ S, selBig p ω
        · obtain ⟨p, hp, hpw⟩ := hs
          rw [ch_not fun h => h.2 p hp hpw, ch_of (himp p hp ω hpw),
            sum_eq_single p (fun p' hp' hne => ch_not fun h => hS p hp p' hp' hne.symm ω ⟨hpw, h⟩) fun h => absurd hp h,
            ch_of hpw, sub_self]
        · push_neg at hs
          rw [sum_eq_zero fun p hp => ch_not (hs p hp), sub_zero]
          by_cases hf : EvR z (fun i => (ω (Sum.inl i)).1)
          · rw [ch_of hf, ch_of ⟨hf, hs⟩]
          · rw [ch_not hf, ch_not fun h => hf h.1]
      rw [e, RandomTree.Colour.sub, mean_sum, sb1 fun ω => ch (EvR z ω)]
      exact congrArg _ (sum_congr rfl fun p _ => sb5 p)
    obtain ⟨c, x⟩ := z
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc' with rfl | rfl | rfl | rfl
    · have hS_eq : hubLoc eHub (0, x) = univ.filter fun p => x ∈ cl3 p.2 := if_pos rfl
      rw [show Ev' (0, x) = fun ω => EvR (0, x) (fun i => (ω (Sum.inl i)).1) ∧ ∀ p ∈ hubLoc eHub (0, x), ¬ selBig p ω from rfl,
        sub_disj (hubLoc eHub (0, x))
          (fun p hp p' hp' hne ω ⟨h1, h2⟩ => sb3 p ω h1 p' (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne.symm, .inl (by rw [hS_eq] at hp hp'; exact not_disjoint_iff.2 ⟨x, (mem_filter.1 hp').2, (mem_filter.1 hp).2⟩)⟩, (sb2 p' ω h2).1⟩) h2)
          (fun p hp ω h => by rw [hS_eq] at hp; exact (sb2 p ω h).2.1 x (mem_filter.1 hp).2)]
      have es : ∑ p ∈ hubLoc eHub (0, x), tBig p = sBig0 x := by
        rw [hS_eq, hsBig0 x, sum_filter]
      have hm := hEvR_mean (0, x); rw [if_pos rfl] at hm
      rw [es, if_pos rfl]; linarith
    · have hS_eq : hubLoc eHub (1, x) = ∅ := by unfold hubLoc; simp
      rw [show (fun ω => ch (Ev' (1, x) ω)) = fun ω => ch (EvR (1, x) (fun i => (ω (Sum.inl i)).1)) from funext fun ω => by simp [Ev', hS_eq],
        sb1 fun ω => ch (EvR (1, x) ω)]
      have hm := hEvR_mean (1, x); rw [if_neg (by decide : ¬ (1 : Fin 4) = 0), sub_zero] at hm; simpa using hm
    · have hS_eq : hubLoc eHub (2, x) = ∅ := by unfold hubLoc; simp
      rw [show (fun ω => ch (Ev' (2, x) ω)) = fun ω => ch (EvR (2, x) (fun i => (ω (Sum.inl i)).1)) from funext fun ω => by simp [Ev', hS_eq],
        sb1 fun ω => ch (EvR (2, x) ω)]
      have hm := hEvR_mean (2, x); rw [if_neg (by decide : ¬ (2 : Fin 4) = 0), sub_zero] at hm; simpa using hm
    · have hS_eq : hubLoc eHub (3, x) = univ.filter fun p => hubDist (eHub p.1) p.2 = x.1 := by unfold hubLoc; simp
      rw [show Ev' (3, x) = fun ω => EvR (3, x) (fun i => (ω (Sum.inl i)).1) ∧ ∀ p ∈ hubLoc eHub (3, x), ¬ selBig p ω from rfl,
        sub_disj (hubLoc eHub (3, x))
          (fun p hp p' hp' hne ω ⟨h1, h2⟩ => sb3 p ω h1 p' (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne.symm, .inr (by rw [hS_eq] at hp hp'; exact (mem_filter.1 hp').2.trans (mem_filter.1 hp).2.symm)⟩, (sb2 p' ω h2).1⟩) h2)
          (fun p hp ω h => by
            rw [hS_eq] at hp
            have hd : dOf p = x := Fin.ext (by dsimp only [dOf]; rw [(mem_filter.1 hp).2, Nat.mod_eq_of_lt x.2])
            exact hd ▸ (sb2 p ω h).2.2)]
      have es : ∑ p ∈ hubLoc eHub (3, x), tBig p = sBig3 x := by rw [hS_eq, hsBig3, sum_filter]
      have hm := hEvR_mean (3, x); dsimp only at hm; rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), sub_zero] at hm
      rw [es, if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_pos rfl]; linarith
  refine ⟨_, inferInstance, _, inferInstance, inferInstance, P_rsv, base_rsv, col_rsv, P_big, Prod.fst, selBig, txB, fun z ω => Ev cut sel z fun i => (ω (.inl i)).1, Ev',
    hpal_rsv, sb1, ⟨fun p k hk => ?_, fun p k hk => ?_, htxB_card, hfew_txB⟩, hsb_dep, sb5, fun p ω h => ?_, fun p p' ω hne h h' => ?_, fun y ω ω' h => ?_, fun z ω h => pr2 z ω () h,
    hEv'_dep, hEv'_mean, fun z ω h => h.1.1, fun x ω h => h.1.2 rfl, fun z ω h => h.2, fun d hd ω h => ⟨⟨ev3.2 fun h' => absurd h' (not_le.2 hd), fun h0 => absurd h0 (by show ¬ (3 : Fin 4) = 0; decide)⟩, h⟩,
    fun x ω h => (ev0.1 h).1, fun x ω h => ⟨(ev1.1 h).1, fun y hy => cen h hy⟩, fun x ω h => ev2.1 h, fun d ω h hd => ev3.1 h hd,
    fun z z' ω n n' hne h h' => Set.disjoint_left.2 fun y hy hy' => hne (hdis n n' h h' hy hy')⟩
  · dsimp only [txB] at hk; split_ifs at hk with hok
    · exact hok
    · exact absurd hk (not_mem_empty _)
  · dsimp only [txB] at hk; split_ifs at hk with hok
    · rcases mem_union.1 hk with hk | hk
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
        dsimp only [βBig] at hj; rw [if_pos hok] at hj
        rcases mem_union.1 hj with h | h
        · obtain ⟨x, hx, h⟩ := mem_biUnion.1 h
          rcases mem_union.1 h with h' | h'
          · obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 h'; exact .inl ⟨i₀, rfl, .inl ⟨x, hx, hi₀⟩⟩
          · exact .inr (.inl ⟨x, hx, congrArg Sum.inl (mem_singleton.1 h')⟩)
        · obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 h; exact .inl ⟨i₀, rfl, .inr hi₀⟩
      · rcases mem_union.1 hk with hk | hk
        · obtain ⟨q', hq', rfl⟩ := mem_image.1 hk; exact .inr (.inr ⟨q', hq', .inl rfl⟩)
        · exact .inr (.inr ⟨p, mem_insert_self _ _, .inr (mem_singleton.1 hk)⟩)
    · exact absurd hk (not_mem_empty _)
  · obtain ⟨h1, h2, h3⟩ := sb2 p ω h; exact ⟨h1, fun x hx => ⟨(h2 x hx).1, (h2 x hx).2 rfl⟩, h3.1⟩
  · exact ⟨by_contra fun e => sb3 p ω h p' (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne.symm, .inl fun h => e h.symm⟩, (sb2 p' ω h').1⟩) h',
      fun e => sb3 p ω h p' (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne.symm, .inr e.symm⟩, (sb2 p' ω h').1⟩) h'⟩
  · refine pr3 (0, y) () _ _ fun i hi => congrArg Prod.fst (h (.inl i) (mem_union_left _ ?_))
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      refine mem_union_left _ ?_
      dsimp only [β1] at hj
      split_ifs at hj ⊢
      · exact absurd hj (not_mem_empty _)
      · exact mem_image.2 ⟨j, hj, rfl⟩
    · refine mem_union_right _ ?_
      rw [if_pos rfl, mem_singleton.1 hi]; exact mem_singleton_self _

end LargeTrees.LongChains

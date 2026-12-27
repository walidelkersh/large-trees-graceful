import LargeTrees.LongChains.Hubs.SlotCollisions
import LargeTrees.LongChains.Ties.DecidingTrials

/-!
# Class 4: collisions between a slot and the length it makes with a new label

Every hub label is above or below the window and the tied labels lie within `G` of the end; then the label of a long hub length is far from the tied labels. `tch_lab`, `tch_dist`: depth of the slots that a slot touches.
**`tch_col`**: the count. `M` bounds the depth between a label and the label with its coin.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

variable {H K_hub W T G θ σ M : ℕ} {eHub : Fin K_hub → ℤ}

theorem Rs.mono {L v : ℕ} (hM : 6 ≤ M) (h : Rs H eHub σ 6 L v) : Rs H eHub σ M L v := by
  rcases h with ⟨⟨a, ha, h1, h2⟩, h3⟩ | ⟨⟨a, ha, h1, h2⟩, h3⟩
  · exact .inl ⟨⟨a, ha, by omega, by omega⟩, h3⟩
  · exact .inr ⟨⟨a, ha, by omega, by omega⟩, h3⟩

theorem hubLoc0 {p : Fin K_hub × Fin H} {y : Fin H} (h : p ∈ hubLoc eHub ((0 : Fin 4), y)) : y ∈ cl3 p.2 := by
  unfold hubLoc at h; rw [if_pos rfl] at h; exact (mem_filter.1 h).2

theorem hubLoc3 {p : Fin K_hub × Fin H} {d : Fin H} (h : p ∈ hubLoc eHub ((3 : Fin 4), d)) : hubDist (eHub p.1) p.2 = d.1 := by
  unfold hubLoc at h; rw [if_neg (show ¬ (3 : Fin 4) = 0 by decide), if_pos rfl] at h; exact (mem_filter.1 h).2

theorem riv_of {p q : Fin K_hub × Fin H} {w : Fin 4 × Fin H} (hlt : hubDist (eHub q.1) q.2 < H) (h : q = p ∨ q ∈ hubRiv eHub p) (hw : (w.1 = 0 ∧ w.2 ∈ cl3 q.2) ∨ w = (3, hubD eHub q)) : Riv eHub p q w.2.1 := by
  refine ⟨?_, ?_⟩
  · rcases h with rfl | h
    · exact .inl (by omega)
    · exact (mem_filter.1 h).2.2.imp cl3_touch id
  · rcases hw with h | rfl
    · exact .inl (cl3_dep h.2)
    · exact .inr (Nat.mod_eq_of_lt hlt)

section
variable {bigOK : Fin K_hub → Fin H → Prop} {g : Fin H → Option (Fin H)} {Zn : Fin H → Prop} {cz : Fin H → Option (Fin H)}
  (hH : W + 2*T = H) (hσ : 2*σ + 4*T + 10 ≤ H) (hHub : ∀ a, Out H T W (eHub a)) (hOK : ∀ a y, bigOK a y → T ≤ y.1 ∧ y.1 < T + W) (hM : 6 ≤ M) (hcz : ∀ y b, cz y = some b → ldep H b ≤ ldep H y + M ∧ ldep H y ≤ ldep H b + M)

include hH hHub hOK in
theorem out_lt {q : Fin K_hub × Fin H} (hq : bigOK q.1 q.2) : hubDist (eHub q.1) q.2 < H := by
  have h1 := hOK _ _ hq; have h2 := hHub q.1; unfold Out at h2; unfold hubDist; omega

include hH hσ hHub hOK hM hcz in
/-- Slots that a slot with the label `x` touches. -/
theorem tch_lab {c : Fin 4} (hc : c ≠ 3) {x : Fin H} {w : Fin 4 × Fin H} (h : Tch eHub bigOK g Zn cz (c, x) w) :
    Rs H eHub σ M (ldep H w.2) x ∨ ∃ d₀, g d₀ = some x ∧ Rs H eHub σ M (ldep H w.2) d₀ := by
  have cs {y : Fin H} (h : CtS g Zn (c, x) y) : y = x := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (Prod.mk.inj h).2.symm
    · exact absurd h hc
  rcases h with rfl | ⟨y, hy, -, h⟩ | ⟨p, q, hs, hp, hq, hpq, hw⟩
  · exact .inl (rs_near hσ x.2 (by dsimp only; omega))
  · obtain rfl := cs hy
    refine .inl (rs_near hσ y.2 ?_)
    rcases h with ⟨-, h⟩ | h | h
    · have := cl3_dep h; omega
    · rw [h]; omega
    · exact hcz _ _ h
  · have hr := riv_of (out_lt hH hHub hOK hq) hpq hw
    rcases hs with h | ⟨y, hy, -, ⟨x', hx', h⟩ | ⟨d₀, hd₀, h⟩⟩
    · have h0 : c = 0 := by
        by_contra h0; unfold hubLoc at h; rw [if_neg h0, if_neg hc] at h; exact absurd h (not_mem_empty _)
      subst h0
      have h1 := cl3_dep (hubLoc0 h)
      exact .inl ((rep_lab hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) x.2 (by omega) hr).mono hM)
    · obtain rfl := cs hy
      have h1 := cl3_dep hx'; have h2 := cl3_dep (hubLoc0 h)
      exact .inl ((rep_lab hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) y.2 (by omega) hr).mono hM)
    · obtain rfl := cs hy
      exact .inr ⟨d₀, hd₀, (rep_dist hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) (hubLoc3 h) hr).mono hM⟩

include hH hσ hHub hOK hM hcz in
/-- Slots that the length `d` touches. -/
theorem tch_dist (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') {d : Fin H} {w : Fin 4 × Fin H} (h : Tch eHub bigOK g Zn cz (3, d) w) :
    Rs H eHub σ M (ldep H w.2) d ∨ ∃ y, g d = some y ∧ Rs H eHub σ M (ldep H w.2) y := by
  have cs {y : Fin H} (h : CtS g Zn (3, d) y) : g d = some y := by
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (congrArg Prod.fst h) (show ¬ (3 : Fin 4) = 0 by decide)
    · exact h
  rcases h with rfl | ⟨y, hy, -, h⟩ | ⟨p, q, hs, hp, hq, hpq, hw⟩
  · exact .inl (rs_near hσ d.2 (by dsimp only; omega))
  · refine .inr ⟨y, cs hy, rs_near hσ y.2 ?_⟩
    rcases h with ⟨-, h⟩ | h | h
    · have := cl3_dep h; omega
    · rw [h]; omega
    · exact hcz _ _ h
  · have hr := riv_of (out_lt hH hHub hOK hq) hpq hw
    rcases hs with h | ⟨y, hy, -, ⟨x', hx', h⟩ | ⟨d₀, hd₀, h⟩⟩
    · exact .inl ((rep_dist hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) (hubLoc3 h) hr).mono hM)
    · have h1 := cl3_dep hx'; have h2 := cl3_dep (hubLoc0 h)
      exact .inr ⟨y, cs hy, (rep_lab hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) y.2 (by omega) hr).mono hM⟩
    · obtain rfl := hg _ _ _ (cs hy) hd₀
      exact .inl ((rep_dist hH hσ hHub (hOK _ _ hp) (hOK _ _ hq) (hubLoc3 h) hr).mono hM)
end

/-- Site labels whose ties can collide with links to the label `e`. -/
def badT (H : ℕ) (eHub : Fin K_hub → ℤ) (N : ℕ) (e : ℤ) : Finset ℤ :=
  solS H eHub (fun m => Icc (e + (-m-N)/2) (e + (-m+N)/2)) ∪ solS H eHub (fun m => Icc ((-m-N)/2 - e) ((-m+N)/2 - e))

theorem badT_card (H : ℕ) (eHub : Fin K_hub → ℤ) (N : ℕ) (e : ℤ) : (badT H eHub N e).card ≤ 512*((K_hub+1)^4*(N+1)) := by
  have h1 := solS_card (H := H) (eHub := eHub) (fun m => Icc (e + (-m-N)/2) (e + (-m+N)/2)) (N+1) fun m => by rw [Int.card_Icc]; omega
  have h2 := solS_card (H := H) (eHub := eHub) (fun m => Icc ((-m-N)/2 - e) ((-m+N)/2 - e)) (N+1) fun m => by rw [Int.card_Icc]; omega
  rw [mul_assoc] at h1 h2
  exact (card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (by omega))

/-- Tied labels `x` whose distance to a low label `e` is a tied length again, with a collision of the two ties. -/
def tieP (H : ℕ) (eHub : Fin K_hub → ℤ) (g : Fin H → Option (Fin H)) (N : ℕ) (e : ℤ) : Finset (Fin H) :=
  univ.filter fun x : Fin H => ∃ d₀ d y₀, g d₀ = some x ∧ g d = some y₀ ∧ (x.1:ℤ) = d.1 + e ∧ (y₀.1:ℤ) - d₀.1 ∈ badE H eHub N

/-- **Labels for a link to a small hub**: `e` is good, and the sites whose ties can collide with it carry at most `Bs` ties each. Other sites may carry any number. The last condition is for labels below the window. -/
def LinkLab (H : ℕ) (eHub : Fin K_hub → ℤ) (g : Fin H → Option (Fin H)) (supOf : Fin H → ℤ) (N Bs : ℕ) (e : ℤ) : Prop :=
  e ∉ badE H eHub N ∧ (∀ es ∈ badT H eHub N e, (univ.filter fun y₀ : Fin H => (∃ d, g d = some y₀) ∧ supOf y₀ = es).card ≤ Bs) ∧ (tieP H eHub g N e).card ≤ Bs

/-- Pairs of ties that collide for some label, counted over all labels. -/
theorem tieP_sum {g : Fin H → Option (Fin H)} {Nt N : ℕ} (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hN : (univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀).card ≤ Nt) (S : Finset ℤ) :
    ∑ e ∈ S, (tieP H eHub g N e).card ≤ Nt*(badE H eHub N).card := by
  have h1 : ∑ e ∈ S, (tieP H eHub g N e).card ≤ ∑ x ∈ univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀, (S.filter fun e => x ∈ tieP H eHub g N e).card := by
    refine le_of_eq_of_le ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀) fun e x => x ∈ tieP H eHub g N e).le
    refine sum_congr rfl fun e _ => congrArg card (Finset.ext fun x => ?_)
    refine ⟨fun h => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h⟩, fun h => (mem_filter.1 h).2⟩
    obtain ⟨d₀, -, -, h2, -⟩ := (mem_filter.1 h).2; exact ⟨d₀, h2⟩
  refine h1.trans ((sum_le_card_nsmul _ _ (badE H eHub N).card fun x _ => ?_).trans (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hN))
  have h2 : ∀ e ∈ S.filter fun e => x ∈ tieP H eHub g N e, ∃ k ∈ badE H eHub N, ∃ d₀ d y₀, g d₀ = some x ∧ g d = some y₀ ∧ (x.1:ℤ) = d.1 + e ∧ (y₀.1:ℤ) - d₀.1 = k := fun e he => by
    obtain ⟨d₀, d, y₀, a1, a2, a3, a4⟩ := (mem_filter.1 (mem_filter.1 he).2).2
    exact ⟨_, a4, d₀, d, y₀, a1, a2, a3, rfl⟩
  choose! k k1 k2 using h2
  refine card_le_card_of_injOn k k1 fun e he e' he' h => ?_
  obtain ⟨d₀, d, y₀, a1, a2, a3, a4⟩ := k2 e he
  obtain ⟨d₀', d', y₀', b1, b2, b3, b4⟩ := k2 e' he'
  obtain rfl := hg _ _ _ a1 b1
  obtain rfl : y₀ = y₀' := Fin.ext (by omega)
  obtain rfl := hg _ _ _ a2 b2
  omega

/-- **Few labels are lost**: with at most `Nt` ties, at most `256 (K+1)^4 (N+1) (1 + 3 Nt/Bs)` labels `e` fail `LinkLab`. -/
theorem linkLab_few {g : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} {Bs Nt N : ℕ} (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hN : (univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀).card ≤ Nt) (S : Finset ℤ) :
    Bs*(S.filter fun e => ¬ LinkLab H eHub g supOf N Bs e).card ≤ 256*((K_hub+1)^4*(N+1))*Bs + 768*((K_hub+1)^4*(N+1))*Nt := by
  obtain ⟨tc, htc⟩ : ∃ tc : ℤ → Finset (Fin H), tc = fun es => univ.filter fun y₀ : Fin H => (∃ d, g d = some y₀) ∧ supOf y₀ = es := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset ℤ, C = (univ.image supOf).filter fun es => Bs < (tc es).card := ⟨_, rfl⟩
  have c1 : Bs*C.card ≤ Nt := by
    have h1 : ∑ es ∈ C, (tc es).card ≤ (univ.filter fun y₀ : Fin H => ∃ d, g d = some y₀).card := by
      rw [← card_biUnion fun a _ b _ hab => disjoint_left.2 fun x hx hx' => by
        rw [htc] at hx hx'; exact hab ((mem_filter.1 hx).2.2.symm.trans (mem_filter.1 hx').2.2)]
      refine card_le_card fun x hx => ?_
      obtain ⟨a, -, h⟩ := mem_biUnion.1 hx
      rw [htc] at h; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩
    have h2 : C.card*Bs ≤ ∑ es ∈ C, (tc es).card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun es h => by rw [hC] at h; exact (mem_filter.1 h).2.le
    rw [mul_comm]; exact h2.trans (h1.trans hN)
  obtain ⟨C', hC'⟩ : ∃ C' : Finset ℤ, C' = S.filter fun e => Bs < (tieP H eHub g N e).card := ⟨_, rfl⟩
  have c1' : Bs*C'.card ≤ Nt*(256*((K_hub+1)^4*(N+1))) := by
    rw [mul_comm, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun e h => by rw [hC'] at h; exact (mem_filter.1 h).2.le).trans ((tieP_sum hg hN C').trans (Nat.mul_le_mul_left _ ((badE_card _ _ _).trans (mul_assoc _ _ _).le)))
  have c2 : (S.filter fun e => ¬ LinkLab H eHub g supOf N Bs e) ⊆ (badE H eHub N ∪ C.biUnion fun es => (badE H eHub N).image (fun a => es - a) ∪ (badE H eHub N).image fun a => a - es) ∪ C' := fun e he => by
    have h1 := (mem_filter.1 he).2
    unfold LinkLab at h1; rw [not_and_or, not_and_or] at h1; push_neg at h1
    rcases h1 with h1 | ⟨es, h1, h2⟩ | h1
    pick_goal 3
    · exact mem_union_right _ (hC' ▸ mem_filter.2 ⟨(mem_filter.1 he).1, h1⟩)
    all_goals refine mem_union_left _ ?_
    · exact mem_union_left _ h1
    · have h3 : es ∈ C := by
        rw [hC, htc]; refine mem_filter.2 ⟨?_, h2⟩
        obtain ⟨y, hy⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h2)
        exact mem_image.2 ⟨y, mem_univ _, (mem_filter.1 hy).2.2⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨es, h3, ?_⟩)
      rcases mem_union.1 h1 with h | h <;> obtain ⟨p, hp, h⟩ := mem_biUnion.1 h <;> have h := mem_Icc.1 h
      · exact mem_union_left _ (mem_image.2 ⟨es - e, mem_biUnion.2 ⟨p, hp, mem_Icc.2 (by omega)⟩, by omega⟩)
      · exact mem_union_right _ (mem_image.2 ⟨es + e, mem_biUnion.2 ⟨p, hp, mem_Icc.2 (by omega)⟩, by omega⟩)
  have c3 : (S.filter fun e => ¬ LinkLab H eHub g supOf N Bs e).card ≤ (256*((K_hub+1)^4*(N+1)) + C.card*(512*((K_hub+1)^4*(N+1)))) + C'.card := by
    refine (card_le_card c2).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ((badE_card _ _ _).trans (mul_assoc _ _ _).le) (card_biUnion_le_card_mul _ _ _ fun es _ => (card_union_le _ _).trans ?_))) _))
    exact (Nat.add_le_add (card_image_le.trans ((badE_card H eHub N).trans (mul_assoc _ _ _).le)) (card_image_le.trans ((badE_card H eHub N).trans (mul_assoc _ _ _).le))).trans (by omega)
  calc _ ≤ Bs*((256*((K_hub+1)^4*(N+1)) + C.card*(512*((K_hub+1)^4*(N+1)))) + C'.card) := Nat.mul_le_mul_left _ c3
    _ = (256*((K_hub+1)^4*(N+1))*Bs + 512*((K_hub+1)^4*(N+1))*(Bs*C.card)) + Bs*C'.card := by ring
    _ ≤ (256*((K_hub+1)^4*(N+1))*Bs + 512*((K_hub+1)^4*(N+1))*Nt) + Nt*(256*((K_hub+1)^4*(N+1))) := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ c1) _) c1'
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **Collision count, hub labels outside the window.** `hsup`: tied labels lie within `G` of the end, their lengths exceed `θ`. The label `e` lies above or below the window. -/
theorem tch_col {B_site N : ℕ} {bigOK : Fin K_hub → Fin H → Prop} {g : Fin H → Option (Fin H)} {Zn : Fin H → Prop} {cz : Fin H → Option (Fin H)} {supOf : Fin H → ℤ} {e : ℤ}
    (hH : W + 2*T = H) (hθ : H + 4*T + 10 ≤ 2*θ) (hGθ : θ + G + T < H) (hG : G ≤ θ) (hM : 6 ≤ M) (hN : N = 2*M + 6)
    (hg : ∀ d d' y, g d = some y → g d' = some y → d = d') (hHub : ∀ a, Out H T W (eHub a)) (hOK : ∀ a y, bigOK a y → T ≤ y.1 ∧ y.1 < T + W)
    (hcz : ∀ y b, cz y = some b → ldep H b ≤ ldep H y + M ∧ ldep H y ≤ ldep H b + M)
    (hsup : ∀ d y₀, g d = some y₀ → H ≤ y₀.1 + G ∧ θ < d.1 ∧ d.1 = ((y₀.1 : ℤ) - supOf y₀).natAbs ∧ supOf y₀ < H)
    (hcard : ∀ es ∈ badT H eHub N e, (univ.filter fun y₀ : Fin H => (∃ d, g d = some y₀) ∧ supOf y₀ = es).card ≤ B_site)
    {c : Fin 4} (hc : c ≠ 3) (he : (T + W ≤ e ∧ e < H) ∨ (0 ≤ e ∧ e < T)) (hgood : e ∉ badE H eHub N) (hpr : (tieP H eHub g N e).card ≤ B_site) :
    (univ.filter fun x : Fin H => (T ≤ x.1 ∧ x.1 < T + W) ∧ ∃ d : Fin H, ((x.1 : ℤ) - e).natAbs = d.1 ∧
      ((c = 0 ∧ ∃ d₀, g d₀ = some x ∧ g d = some x) ∨ ∃ w₁ w₂, Tch eHub bigOK g Zn cz (c, x) w₁ ∧ Tch eHub bigOK g Zn cz (3, d) w₂ ∧ ¬ Disjoint (tz1 w₁) (tz1 w₂))).card
      ≤ 1600*((K_hub+1)^4*(N+1))*(B_site+1) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, θ + σ = H := ⟨H - θ, by omega⟩
  -- bad ends of tied labels, bad tied labels, bad `x`
  obtain ⟨E, hE', hE⟩ : ∃ E : Finset ℤ, E = badT H eHub N e ∧ E = solS H eHub (fun m => Icc (e + (-m-N)/2) (e + (-m+N)/2)) ∪ solS H eHub (fun m => Icc ((-m-N)/2 - e) ((-m+N)/2 - e)) := ⟨_, rfl, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin H), Y = E.biUnion fun es => univ.filter fun y₀ : Fin H => (∃ d, g d = some y₀) ∧ supOf y₀ = es := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X1 : Finset (Fin H), X1 = Y.biUnion fun y₀ => univ.filter fun x : Fin H => ∃ d, g d = some y₀ ∧ ((x.1 : ℤ) - e).natAbs = d.1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : Finset (Fin H), X2 = univ.filter fun x : Fin H => (x.1 : ℤ) ∈ solS H eHub fun m => Icc ((2*e-m-N)/4) ((2*e-m+N)/4) := ⟨_, rfl⟩
  have cE : E.card ≤ 512*((K_hub+1)^4*(N+1)) := by rw [hE']; exact badT_card _ _ _ _
  have cY : Y.card ≤ 512*((K_hub+1)^4*(N+1))*B_site := by
    rw [hY]; exact (card_biUnion_le_card_mul _ _ B_site fun es h => hcard es (hE' ▸ h)).trans (Nat.mul_le_mul_right _ cE)
  have cX1 : X1.card ≤ Y.card * 2 := by
    rw [hX1]; refine card_biUnion_le_card_mul _ _ 2 fun y₀ _ => ?_
    refine (card_le_card_of_injOn (t := (univ : Finset Bool)) (fun x => decide (e ≤ x.1)) (fun _ _ => mem_coe.2 (mem_univ _)) fun x1 h1 x2 h2 heq => Fin.ext ?_).trans (by rw [card_univ, Fintype.card_bool])
    obtain ⟨d1, hg1, hd1⟩ := (mem_filter.1 (mem_coe.1 h1)).2
    obtain ⟨d2, hg2, hd2⟩ := (mem_filter.1 (mem_coe.1 h2)).2
    obtain rfl : d1 = d2 := hg d1 d2 y₀ hg1 hg2
    have h3 := decide_eq_decide.1 heq
    omega
  have cX2 : X2.card ≤ 256*((K_hub+1)^4*(N+1)) := by
    rw [hX2]
    refine (card_le_card_of_injOn (fun x : Fin H => (x.1 : ℤ)) (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2) fun x1 _ x2 _ h => Fin.ext (Int.ofNat.inj h)).trans ?_
    exact (solS_card _ (N+1) fun m => by rw [Int.card_Icc]; omega).trans (mul_assoc _ _ _).le
  refine (card_le_card (t := ((Y ∪ X1) ∪ X2) ∪ tieP H eHub g N e) fun x hx => ?_).trans ((card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cY (cX1.trans (Nat.mul_le_mul_right 2 cY)))) cX2)) hpr).trans ?_))
  swap
  · obtain ⟨M', hM'⟩ : ∃ M', M' = (K_hub+1)^4*(N+1) := ⟨_, rfl⟩
    have h1 : 1 ≤ M' := by rw [hM']; exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
    rw [← hM']; nlinarith [Nat.zero_le (M'*B_site), Nat.mul_le_mul_right B_site h1]
  obtain ⟨xw, d, hdx, hcase⟩ := (mem_filter.1 hx).2
  have hx2 := x.2; have hd2 := d.2
  have inY {y₀ : Fin H} (h : ∃ d, g d = some y₀) (h' : supOf y₀ ∈ E) : y₀ ∈ Y := by rw [hY]; exact mem_biUnion.2 ⟨_, h', mem_filter.2 ⟨mem_univ _, h, rfl⟩⟩
  rcases he with he | he
  swap
  · -- label below the window
    have hde : (x.1:ℤ) = d.1 + e := by omega
    rcases hcase with ⟨-, d₀, hgd₀, hgd⟩ | ⟨w₁, w₂, hw₁, hw₂, hnd⟩
    · -- `x` is tied to `e` itself
      obtain ⟨g1, g2, g3, g5⟩ := hsup d x hgd
      have h0 : (2*0 : ℤ) ∈ aX H eHub := mem_aX off_zero (.inl (.inr (.inl rfl)))
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (inY ⟨d, hgd⟩ (by rw [hE]; exact mem_union_left _ (mem_solS h0 h0 (mem_Icc.2 (by omega)))))))
    have h6 := tz1_near hnd
    have cls1 := tch_lab hH (by omega : 2*σ + 4*T + 10 ≤ H) hHub hOK hM hcz hc hw₁
    have cls2 := tch_dist hH (by omega : 2*σ + 4*T + 10 ≤ H) hHub hOK hM hcz hg hw₂
    obtain ⟨L₁, hL₁⟩ : ∃ L, L = ldep H w₁.2.1 := ⟨_, rfl⟩
    obtain ⟨L₂, hL₂⟩ : ∃ L, L = ldep H w₂.2.1 := ⟨_, rfl⟩
    rw [← hL₁] at h6 cls1; rw [← hL₂] at h6 cls2
    clear hL₁ hL₂ hw₁ hw₂ hnd
    rcases cls1 with h1 | ⟨d₀, hd₀, h1⟩ <;> rcases cls2 with h2 | ⟨y₀, hy, h2⟩
    · refine mem_union_left _ ?_
      rcases h1 with ⟨⟨a₁, ha₁, h1⟩, -⟩ | ⟨⟨a₁, ha₁, h1⟩, -⟩ <;> rcases h2 with ⟨⟨a₂, ha₂, h2⟩, -⟩ | ⟨⟨a₂, ha₂, h2⟩, -⟩
      · refine (hgood ?_).elim
        exact mem_solS ha₁ ha₂ (mem_Icc.2 (by omega))
      · refine mem_union_right _ ?_
        rw [hX2]; exact mem_filter.2 ⟨mem_univ _, mem_solS ha₁ ha₂ (mem_Icc.2 (by omega))⟩
      · refine mem_union_right _ ?_
        rw [hX2]; exact mem_filter.2 ⟨mem_univ _, mem_solS ha₂ ha₁ (mem_Icc.2 (by omega))⟩
      · refine (hgood ?_).elim
        exact mem_solS ha₂ ha₁ (mem_Icc.2 (by omega))
    · -- `d` is tied to `y₀`
      obtain ⟨g1, g2, g3, g5⟩ := hsup d y₀ hy
      have hy2 := y₀.2
      obtain ⟨a₁, ha₁, h1⟩ := h1.hi (by omega)
      obtain ⟨a₂, ha₂, h2⟩ := h2.hi (by omega)
      have g6 : (d.1:ℤ) = y₀.1 - supOf y₀ := by clear h1 h2 h6; omega
      have hyY : y₀ ∈ Y := inY ⟨d, hy⟩ (by
        rw [hE]; exact mem_union_left _ (mem_solS ha₁ ha₂ (mem_Icc.2 (by clear g3; omega))))
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      rw [hX1]; exact mem_biUnion.2 ⟨y₀, hyY, mem_filter.2 ⟨mem_univ _, d, hy, hdx⟩⟩
    · -- `x` is tied to `d₀`
      obtain ⟨g1, g2, g3, g5⟩ := hsup d₀ x hd₀
      obtain ⟨a₂, ha₂, h2⟩ := h2.hi (by omega)
      obtain ⟨a₁, ha₁, h1⟩ := h1.hi (by omega)
      have g6 : (d₀.1:ℤ) = x.1 - supOf x := by clear h1 h2 h6; omega
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ (inY ⟨d₀, hd₀⟩ ?_)))
      rw [hE]; exact mem_union_left _ (mem_solS ha₁ ha₂ (mem_Icc.2 (by clear g3; omega)))
    · -- both are tied
      obtain ⟨g1, g2, -, -⟩ := hsup d₀ x hd₀
      obtain ⟨g3, g4, -, -⟩ := hsup d y₀ hy
      obtain ⟨a₂, ha₂, h2⟩ := h2.hi (by omega)
      obtain ⟨a₁, ha₁, h1⟩ := h1.hi (by omega)
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, d₀, d, y₀, hd₀, hy, hde, mem_solS ha₁ ha₂ (mem_Icc.2 (by omega))⟩)
  refine mem_union_left _ ?_
  have hde : (d.1:ℤ) = e - x.1 := by omega
  -- a tied label makes a short length with `e`
  have noT {d₀ y₀ : Fin H} (h : g d₀ = some x) (h' : g d = some y₀) : False := by
    have h1 := (hsup d₀ x h).1; have h2 := (hsup d y₀ h').2.1; omega
  rcases hcase with ⟨-, d₀, hgd₀, hgd⟩ | ⟨w₁, w₂, hw₁, hw₂, hnd⟩
  · exact (noT hgd₀ hgd).elim
  have h6 := tz1_near hnd
  have cls1 := tch_lab hH (by omega : 2*σ + 4*T + 10 ≤ H) hHub hOK hM hcz hc hw₁
  have cls2 := tch_dist hH (by omega : 2*σ + 4*T + 10 ≤ H) hHub hOK hM hcz hg hw₂
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = ldep H w₁.2.1 := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = ldep H w₂.2.1 := ⟨_, rfl⟩
  rw [← hL₁] at h6 cls1; rw [← hL₂] at h6 cls2
  clear hL₁ hL₂ hw₁ hw₂ hnd
  rcases cls1 with h1 | ⟨d₀, hd₀, h1⟩ <;> rcases cls2 with h2 | ⟨y₀, hy, h2⟩
  · -- equal signs: `x` is bad; opposite signs: `e` is bad
    rcases h1 with ⟨⟨a₁, ha₁, h1⟩, -⟩ | ⟨⟨a₁, ha₁, h1⟩, -⟩ <;> rcases h2 with ⟨⟨a₂, ha₂, h2⟩, -⟩ | ⟨⟨a₂, ha₂, h2⟩, -⟩
    · refine mem_union_right _ ?_
      rw [hX2]; exact mem_filter.2 ⟨mem_univ _, mem_solS ha₁ ha₂ (mem_Icc.2 (by omega))⟩
    · refine (hgood ?_).elim
      exact mem_solS ha₁ ha₂ (mem_Icc.2 (by omega))
    · refine (hgood ?_).elim
      exact mem_solS ha₂ ha₁ (mem_Icc.2 (by omega))
    · refine mem_union_right _ ?_
      rw [hX2]; exact mem_filter.2 ⟨mem_univ _, mem_solS ha₂ ha₁ (mem_Icc.2 (by omega))⟩
  · -- `d` is tied to `y₀`
    obtain ⟨g1, g2, g3, g5⟩ := hsup d y₀ hy
    have hy2 := y₀.2
    obtain ⟨a₁, ha₁, h1⟩ := h1.lo (by omega)
    obtain ⟨a₂, ha₂, h2⟩ := h2.hi (by omega)
    have g6 : (d.1:ℤ) = y₀.1 - supOf y₀ := by clear h1 h2 h6; omega
    have hyY : y₀ ∈ Y := inY ⟨d, hy⟩ (by
      rw [hE]; exact mem_union_right _ (mem_solS ha₁ ha₂ (mem_Icc.2 (by clear g3; omega))))
    refine mem_union_left _ (mem_union_right _ ?_)
    rw [hX1]; exact mem_biUnion.2 ⟨y₀, hyY, mem_filter.2 ⟨mem_univ _, d, hy, hdx⟩⟩
  · -- `x` is tied to `d₀`
    obtain ⟨g1, g2, g3, g5⟩ := hsup d₀ x hd₀
    obtain ⟨a₂, ha₂, h2⟩ := h2.lo (by omega)
    obtain ⟨a₁, ha₁, h1⟩ := h1.hi (by omega)
    have g6 : (d₀.1:ℤ) = x.1 - supOf x := by clear h1 h2 h6; omega
    refine mem_union_left _ (mem_union_left _ (inY ⟨d₀, hd₀⟩ ?_))
    rw [hE]; exact mem_union_left _ (mem_solS ha₁ ha₂ (mem_Icc.2 (by clear g3; omega)))
  · exact (noT hd₀ hy).elim

end LargeTrees.LongChains

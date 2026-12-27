import LargeTrees.LongChains.Ties.AfterHubStage

/-!
# Class 4: the combined colouring

**`tied_comb`**: the three stages of `LongChains/Ties/AfterHubStage` give one colouring `co` (`none`: reserved, `some k`: public colour `k`) and the free slots `av` of the main colour, with trials `txR`. Next to a tied label with a colour of `C` the labels are free, and not for the main colour (`TiedSt.rcv`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

variable {H K_hub : ℕ} {cut : ℕ} {q : ℝ} {t : ℕ → ℝ} {rsvP : Fin H → ℝ} {eHub : Fin K_hub → ℤ} {bigOK : Fin K_hub → Fin H → Prop}
  {tBig : Fin K_hub × Fin H → ℝ} {s0 s3 : Fin H → ℝ} {A0 A : Type} [Fintype A0] [Fintype A] {P0 : Tr2 H → Law A0} {base : (Tr2 H → A0) → Completion.Draw H → Hue}
  {rsv : Fin 4 × Fin H → (Tr2 H → A0) → Option Unit} {P : IBig H K_hub → Law A} {f : A → A0} {sel : Fin K_hub × Fin H → (IBig H K_hub → A) → Prop}
  {txB : Fin K_hub × Fin H → Finset (IBig H K_hub)} {Fr : Fin 4 × Fin H → (Tr2 H → A0) → Prop} {Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop}
  {K : Type} [Fintype K] {C : K → Prop} {g : Fin H → Option (Fin H)} {Zn : Fin H → Prop} {cz : Fin H → Option (Fin H)} {aPub : Fin 4 × Fin H → K → ℝ} {aMain : Fin 4 × Fin H → ℝ}
  {A1 : Type} [Fintype A1] {P1 : ICt H K_hub → Law A1} {f1 : A1 → A} {ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)}
  {A2 : Type} [Fintype A2] {P2 : IC1 H K_hub → Law A2} {f2 : A2 → A1} {c1 : Fin 4 × Fin H → (IC1 H K_hub → A2) → Option (K ⊕ Unit)}
  {A3 : Type} [Fintype A3] {P3 : IC2 H K_hub → Law A3} {f3 : A3 → A2} {c2 : Fin H → (IC2 H K_hub → A3) → Option (K ⊕ Unit)}

/-- Slot `z` has public colour `k`. -/
def RC (g : Fin H → Option (Fin H)) (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) (c1 : Fin 4 × Fin H → (IC1 H K_hub → A2) → Option (K ⊕ Unit)) (c2 : Fin H → (IC2 H K_hub → A3) → Option (K ⊕ Unit))
    (f2 : A2 → A1) (f3 : A3 → A2) (z : Fin 4 × Fin H) (k : K) (ω : IC2 H K_hub → A3) : Prop :=
  ((z.1 = 0 ∧ ct z.2 (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inl k)) ∨ (z.1 = 3 ∧ ∃ y, g z.2 = some y ∧ ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inl k))) ∨
    c1 z (fun i => f3 (ω (.inl i))) = some (.inl k) ∨ (z.1 = 3 ∧ c2 z.2 ω = some (.inl k))

/-- Slot `z` is free for the main colour. -/
def AvM (ct : Fin H → (ICt H K_hub → A1) → Option (K ⊕ Unit)) (c1 : Fin 4 × Fin H → (IC1 H K_hub → A2) → Option (K ⊕ Unit)) (c2 : Fin H → (IC2 H K_hub → A3) → Option (K ⊕ Unit)) (f2 : A2 → A1) (f3 : A3 → A2) (z : Fin 4 × Fin H) (ω : IC2 H K_hub → A3) : Prop :=
  (z.1 = 0 ∧ ct z.2 (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inr ())) ∨   c1 z (fun i => f3 (ω (.inl i))) = some (.inr ()) ∨ (z.1 = 3 ∧ c2 z.2 ω = some (.inr ()))

/-- Result of the tied stages. -/
structure TiedSt (cut : ℕ) (eHub : Fin K_hub → ℤ) (txB : Fin K_hub × Fin H → Finset (IBig H K_hub)) (rsv : Fin 4 × Fin H → (Tr2 H → A0) → Option Unit) (f : A → A0)
    (Ev : Fin 4 × Fin H → (IBig H K_hub → A) → Prop) (P : IBig H K_hub → Law A) (C : K → Prop) (g : Fin H → Option (Fin H)) (Zn : Fin H → Prop) (cz : Fin H → Option (Fin H)) (aPub : Fin 4 × Fin H → K → ℝ) (aMain : Fin 4 × Fin H → ℝ)
    {B : Type} [Fintype B] (Q : IC2 H K_hub → Law B) (fb : B → A) (co : Fin 4 × Fin H → (IC2 H K_hub → B) → Option (Option K)) (av : Fin 4 × Fin H → (IC2 H K_hub → B) → Prop) : Prop where
  mn : ∀ F : (IBig H K_hub → A) → ℝ, mean (product Q) (fun ω => F fun i => fb (ω (.inl (.inl (.inl i))))) = mean (product P) F
  rs : ∀ z ω, co z ω = some none ↔ z.1 = 0 ∧ rsv z (fun i => f (fb (ω (.inl (.inl (.inl (.inl i))))))) = some ()
  ev : ∀ z ω k, co z ω = some (some k) → Ev z fun i => fb (ω (.inl (.inl (.inl i))))
  dep : ∀ z o, Depends (txR cut eHub txB g Zn cz z) fun ω => ch (co z ω = some o)
  cmn : ∀ z k, mean (product Q) (fun ω => ch (co z ω = some (some k))) = aPub z k
  tie : ∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) ↔ co (3, d) ω = some (some k)
  av_ev : ∀ z ω, av z ω → co z ω = none ∧ Ev z fun i => fb (ω (.inl (.inl (.inl i))))
  av_dep : ∀ z, Depends (txR cut eHub txB g Zn cz z) fun ω => ch (av z ω)
  av_mn : ∀ z, mean (product Q) (fun ω => ch (av z ω)) = aMain z
  rcv : ∀ d y, g d = some y → ∀ k, C k → ∀ ω, co (0, y) ω = some (some k) → ∀ x ∈ cl3 y, (Ev (0, x) fun i => fb (ω (.inl (.inl (.inl i))))) ∧ (cz x = cz y → ¬ av (0, x) ω)
  pos : ∀ x, ¬ HasG g x → ∀ ω k, co (0, x) ω = some (some k) → aPub (0, x) k ≠ 0

theorem txR_c1 {z : Fin 4 × Fin H} (h : ¬ (z.1 = 3 ∧ (g z.2).isSome)) : (tzC cut eHub txB g Zn cz z).image Sum.inl ⊆ txR cut eHub txB g Zn cz z := by
  unfold txR; rw [if_neg h]; split_ifs
  · exact subset_union_left
  · exact Subset.rfl

theorem txR_ct0 {y : Fin H} (h : CtL g Zn y) : ((gamC cut eHub txB g Zn cz y).image Sum.inl ∪ {Sum.inr y}).image (Sum.inl ∘ Sum.inl) ⊆ txR cut eHub txB g Zn cz (0, y) := by
  unfold txR; rw [if_pos ⟨rfl, h⟩]; exact subset_union_right

theorem txR_c2 {d y : Fin H} (h : g d = some y) : (gam2 cut eHub txB g Zn cz d).image Sum.inl ∪ {Sum.inr d} ⊆ txR cut eHub txB g Zn cz (3, d) := by
  unfold txR; rw [if_neg fun h' => absurd (show (3 : Fin 4) = 0 from h'.1) (by decide), if_pos ⟨rfl, by rw [h]; rfl⟩]

theorem txR_ct3 {d y : Fin H} (h : g d = some y) : ((gamC cut eHub txB g Zn cz y).image Sum.inl ∪ {Sum.inr y}).image (Sum.inl ∘ Sum.inl) ⊆ txR cut eHub txB g Zn cz (3, d) := by
  refine Subset.trans ?_ ((subset_union_left).trans (txR_c2 h))
  rw [gam2_some h, ← image_image]; exact image_subset_image subset_union_left

theorem txR_gamP (y : Fin H) : (gamP cut eHub txB (0, y)).image (Sum.inl ∘ Sum.inl ∘ Sum.inl) ⊆ txR cut eHub txB g Zn cz (0, y) := by
  have h : ¬ ((0 : Fin 4) = 3 ∧ (g y).isSome) := fun h => absurd h.1 (by decide)
  refine Subset.trans ?_ (txR_c1 h)
  rw [← image_image]; refine image_subset_image ?_
  rw [← image_image]; refine (image_subset_image ?_).trans subset_union_left
  unfold gam1; rw [if_neg h]; exact subset_union_left

theorem tied_comb (S : HubSt cut q t rsvP eHub bigOK tBig s0 s3 P0 base rsv P f sel txB Fr Ev) (T : CtSt cut eHub txB Ev P C g Zn cz aPub aMain P1 f1 ct)
    (U : C1St cut eHub txB Ev C g Zn cz aPub aMain P1 f1 ct P2 f2 c1) (V : C2St cut eHub txB Ev C g Zn cz aPub aMain f1 ct P2 f2 P3 f3 c2)
    (hC : ∀ d y, g d = some y → ∀ k, C k → aPub (3, d) k = aPub (0, y) k)
    (hZ : ∀ d y, g d = some y → ∀ x ∈ cl3 y, x ≠ y → Zn x) :
    ∃ co, TiedSt cut eHub txB rsv f Ev P C g Zn cz aPub aMain P3 (fun a => f1 (f2 (f3 a))) co (AvM ct c1 c2 f2 f3) := by
  have n03 : ¬ (0 : Fin 4) = 3 := by decide
  have n30 : ¬ (3 : Fin 4) = 0 := by decide
  have tied {d y : Fin H} (h : g d = some y) : (g d).isSome := by rw [h]; rfl
  have e1 {z ω j} (h : c1 z ω = some j) (h0 : z.1 = 0) : ct z.2 (fun i => f2 (ω (.inl i))) = none := (U.ev _ _ _ h).2.2 h0
  have e3 {d ω j y} (h : c2 d ω = some j) (hd : g d = some y) : ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = none := ((evU_iff hd _).1 (V.ev _ _ _ h)).1
  have e4 {d ω j} (h : c2 d ω = some j) : (g d).isSome := by obtain ⟨y, hd, -⟩ := V.ev _ _ _ h; exact tied hd
  -- the colour is unique
  have fn {z k k' ω} : RC g ct c1 c2 f2 f3 z k ω → RC g ct c1 c2 f2 f3 z k' ω → k = k' := by
    rintro ((⟨a, h⟩ | ⟨a, y, b, h⟩) | h | ⟨a, h⟩) ((⟨a', h'⟩ | ⟨a', y', b', h'⟩) | h' | ⟨a', h'⟩)
    · exact Sum.inl.inj (Option.some.inj (h.symm.trans h'))
    · exact absurd (a.symm.trans a') n03
    · rw [e1 h' a] at h; cases h
    · exact absurd (a.symm.trans a') n03
    · exact absurd (a.symm.trans a') n30
    · rw [b] at b'; cases b'; exact Sum.inl.inj (Option.some.inj (h.symm.trans h'))
    · exact absurd ⟨a, tied b⟩ (U.ev _ _ _ h').1
    · rw [e3 h' b] at h; cases h
    · rw [e1 h a'] at h'; cases h'
    · exact absurd ⟨a', tied b'⟩ (U.ev _ _ _ h).1
    · exact Sum.inl.inj (Option.some.inj (h.symm.trans h'))
    · exact absurd ⟨a', e4 h'⟩ (U.ev _ _ _ h).1
    · exact absurd (a.symm.trans a') n30
    · rw [e3 h b'] at h'; cases h'
    · exact absurd ⟨a, e4 h⟩ (U.ev _ _ _ h').1
    · exact Sum.inl.inj (Option.some.inj (h.symm.trans h'))
  -- which stage gives the colour
  have r0 {y k} (hy : HasG g y) (hk : C k) (ω) : RC g ct c1 c2 f2 f3 (0, y) k ω ↔ ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inl k) := by
    refine ⟨?_, fun h => .inl (.inl ⟨rfl, h⟩)⟩
    rintro ((⟨-, h⟩ | ⟨a, -⟩) | h | ⟨a, -⟩)
    exacts [h, absurd a n03, absurd ⟨rfl, hy, hk⟩ (U.ok _ _ _ h), absurd a n03]
  have r3 {d y k} (hd : g d = some y) (hk : C k) (ω) : RC g ct c1 c2 f2 f3 (3, d) k ω ↔ ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inl k) := by
    refine ⟨?_, fun h => .inl (.inr ⟨rfl, y, hd, h⟩)⟩
    rintro ((⟨a, -⟩ | ⟨-, y', b, h⟩) | h | ⟨-, h⟩)
    · exact absurd a n30
    · obtain rfl : y = y' := Option.some.inj (hd.symm.trans b); exact h
    · exact absurd ⟨rfl, tied hd⟩ (U.ev _ _ _ h).1
    · exact absurd hk (V.ok _ _ _ h)
  have r2 {d y k} (hd : g d = some y) (hk : ¬ C k) (ω) : RC g ct c1 c2 f2 f3 (3, d) k ω ↔ c2 d ω = some (.inl k) := by
    refine ⟨?_, fun h => .inr (.inr ⟨rfl, h⟩)⟩
    rintro ((⟨a, -⟩ | ⟨-, y', -, h⟩) | h | ⟨-, h⟩)
    exacts [absurd a n30, absurd (T.ev _ _ _ h).1 hk, absurd ⟨rfl, tied hd⟩ (U.ev _ _ _ h).1, h]
  have r1 {z k} (h1 : ¬ (z.1 = 0 ∧ HasG g z.2 ∧ C k)) (h2 : ¬ (z.1 = 3 ∧ (g z.2).isSome)) (ω) : RC g ct c1 c2 f2 f3 z k ω ↔ c1 z (fun i => f3 (ω (.inl i))) = some (.inl k) := by
    refine ⟨?_, fun h => .inr (.inl h)⟩
    rintro ((⟨a, h⟩ | ⟨a, y', b, -⟩) | h | ⟨a, h⟩)
    exacts [absurd ⟨a, (T.ev _ _ _ h).2.1, (T.ev _ _ _ h).1⟩ h1, absurd ⟨a, tied b⟩ h2, h, absurd ⟨a, e4 h⟩ h2]
  have rcase (z : Fin 4 × Fin H) (k : K) : (∃ y, z = (0, y) ∧ HasG g y ∧ C k) ∨ (∃ d y, z = (3, d) ∧ g d = some y ∧ C k) ∨ (∃ d y, z = (3, d) ∧ g d = some y ∧ ¬ C k) ∨
      (¬ (z.1 = 0 ∧ HasG g z.2 ∧ C k) ∧ ¬ (z.1 = 3 ∧ (g z.2).isSome)) := by
    obtain ⟨c, x⟩ := z
    by_cases h1 : c = 0 ∧ HasG g x ∧ C k
    · exact .inl ⟨x, by rw [h1.1], h1.2⟩
    · by_cases h2 : c = 3 ∧ (g x).isSome
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2.2
        by_cases hk : C k
        · exact .inr (.inl ⟨x, y, by rw [h2.1], hy, hk⟩)
        · exact .inr (.inr (.inl ⟨x, y, by rw [h2.1], hy, hk⟩))
      · exact .inr (.inr (.inr ⟨h1, h2⟩))
  have rev {z k ω} (h : RC g ct c1 c2 f2 f3 z k ω) : Ev z fun i => f1 (f2 (f3 (ω (.inl (.inl (.inl i)))))) := by
    obtain ⟨c, x⟩ := z
    rcases h with (⟨a, h⟩ | ⟨a, y, b, h⟩) | h | ⟨a, h⟩
    · obtain rfl : c = 0 := a; exact (T.ev _ _ _ h).2.2.1 x (cl3_self x)
    · obtain rfl : c = 3 := a; exact (T.ev _ _ _ h).2.2.2 x b
    · exact (U.ev _ _ _ h).2.1
    · obtain rfl : c = 3 := a; obtain ⟨y, -, -, h⟩ := V.ev _ _ _ h; exact h
  have nrs {z : Fin 4 × Fin H} {ω : IC2 H K_hub → A3} (h : Ev z fun i => f1 (f2 (f3 (ω (.inl (.inl (.inl i))))))) : ¬ (z.1 = 0 ∧ rsv z (fun i => f (f1 (f2 (f3 (ω (.inl (.inl (.inl (.inl i))))))))) = some ()) := by
    rintro ⟨a, h'⟩; obtain ⟨c, x⟩ := z; obtain rfl : c = 0 := a
    rw [S.ersv x _ h] at h'; cases h'
  -- the main colour
  have ct0 {y ω k k'} (h : ct y ω = some k) (h' : ct y ω = some k') : k = k' := Option.some.inj (h.symm.trans h')
  have zt {d y ω} (hd : g d = some y) (h : ct y ω = some (.inr ())) : False := T.zg y (T.evm _ _ h).1 ⟨d, hd⟩
  have avc {z ω k} (h : AvM ct c1 c2 f2 f3 z ω) : ¬ RC g ct c1 c2 f2 f3 z k ω := by
    rintro ((⟨a', h'⟩ | ⟨a', y', b', h'⟩) | h' | ⟨a', h'⟩) <;> rcases h with ⟨a, h⟩ | h | ⟨a, h⟩
    · cases ct0 h h'
    · rw [e1 h a'] at h'; cases h'
    · exact absurd (a'.symm.trans a) n03
    · exact absurd (a.symm.trans a') n03
    · exact absurd ⟨a', tied b'⟩ (U.ev _ _ _ h).1
    · rw [e3 h b'] at h'; cases h'
    · rw [e1 h' a] at h; cases h
    · cases h.symm.trans h'
    · exact absurd ⟨a, e4 h⟩ (U.ev _ _ _ h').1
    · exact absurd (a.symm.trans a') n03
    · exact absurd ⟨a', e4 h'⟩ (U.ev _ _ _ h).1
    · cases h.symm.trans h'
  have ave {z ω} (h : AvM ct c1 c2 f2 f3 z ω) : Ev z fun i => f1 (f2 (f3 (ω (.inl (.inl (.inl i)))))) := by
    obtain ⟨c, x⟩ := z
    rcases h with ⟨a, h⟩ | h | ⟨a, h⟩
    · obtain rfl : c = 0 := a; exact (T.evm _ _ h).2
    · exact (U.ev _ _ _ h).2.1
    · obtain rfl : c = 3 := a; obtain ⟨y, -, -, h⟩ := V.ev _ _ _ h; exact h
  have a0 {x} (hx : Zn x) (ω) : AvM ct c1 c2 f2 f3 (0, x) ω ↔ ct x (fun i => f2 (f3 (ω (.inl (.inl i))))) = some (.inr ()) :=
    ⟨fun h => h.elim And.right fun h => h.elim (fun h => absurd ⟨rfl, hx⟩ (U.okm _ _ h)) fun h => absurd h.1 n03, fun h => .inl ⟨rfl, h⟩⟩
  have a1 {z} (h0 : ¬ (z.1 = 0 ∧ Zn z.2)) (h2 : ¬ (z.1 = 3 ∧ (g z.2).isSome)) (ω) : AvM ct c1 c2 f2 f3 z ω ↔ c1 z (fun i => f3 (ω (.inl i))) = some (.inr ()) :=
    ⟨fun h => h.elim (fun h => absurd ⟨h.1, (T.evm _ _ h.2).1⟩ h0) fun h => h.elim id fun h => absurd ⟨h.1, e4 h.2⟩ h2, fun h => .inr (.inl h)⟩
  have a2 {d y} (hd : g d = some y) (ω) : AvM ct c1 c2 f2 f3 (3, d) ω ↔ c2 d ω = some (.inr ()) :=
    ⟨fun h => h.elim (fun h => absurd h.1 n30) fun h => h.elim (fun h => absurd ⟨rfl, tied hd⟩ (U.ev _ _ _ h).1) And.right, fun h => .inr (.inr ⟨rfl, h⟩)⟩
  -- the colouring
  obtain ⟨co, hco⟩ : ∃ co : Fin 4 × Fin H → (IC2 H K_hub → A3) → Option (Option K), co = fun z ω =>
    if z.1 = 0 ∧ rsv z (fun i => f (f1 (f2 (f3 (ω (.inl (.inl (.inl (.inl i))))))))) = some () then some none else if h : ∃ k, RC g ct c1 c2 f2 f3 z k ω then some (some h.choose) else none := ⟨_, rfl⟩
  have cs (z ω k) : co z ω = some (some k) ↔ RC g ct c1 c2 f2 f3 z k ω := by
    rw [hco]; dsimp only
    constructor
    · intro h; split_ifs at h with h1 h2
      · cases h
      · rw [← Option.some.inj (Option.some.inj h)]; exact h2.choose_spec
    · intro h
      have hx : ∃ k, RC g ct c1 c2 f2 f3 z k ω := ⟨k, h⟩
      rw [if_neg (nrs (rev h)), dif_pos hx, fn hx.choose_spec h]
  have cn (z ω) : co z ω = some none ↔ z.1 = 0 ∧ rsv z (fun i => f (f1 (f2 (f3 (ω (.inl (.inl (.inl (.inl i))))))))) = some () := by
    rw [hco]; dsimp only
    constructor
    · intro h; refine by_contra fun h1 => ?_; rw [if_neg h1] at h; split_ifs at h; cases h
    · intro h; rw [if_pos h]
  have sw (z k) : (fun ω => ch (co z ω = some (some k))) = fun ω => ch (RC g ct c1 c2 f2 f3 z k ω) := funext fun ω => congrArg ch (propext (cs z ω k))
  -- dependencies of the stages
  have dct {y} {ω ω' : IC2 H K_hub → A3} (h : ∀ i ∈ ((gamC cut eHub txB g Zn cz y).image Sum.inl ∪ {Sum.inr y}).image (Sum.inl ∘ Sum.inl), ω i = ω' i) (k) :
      ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = some k ↔ ct y (fun i => f2 (f3 (ω' (.inl (.inl i))))) = some k := by
    have e : ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = ct y fun i => f2 (f3 (ω' (.inl (.inl i)))) := T.eq fun i hi => congrArg (fun a => f2 (f3 a)) (h _ (mem_image_of_mem _ hi))
    rw [e]
  have dc1 {z} {ω ω' : IC2 H K_hub → A3} (h : ∀ i ∈ (tzC cut eHub txB g Zn cz z).image Sum.inl, ω i = ω' i) (j) : c1 z (fun i => f3 (ω (.inl i))) = some j ↔ c1 z (fun i => f3 (ω' (.inl i))) = some j :=
    ch_iff (U.dep z j _ _ fun i hi => congrArg f3 (h _ (mem_image_of_mem _ hi)))
  have mct (y k) : mean (product P3) (fun ω => ch (ct y (fun i => f2 (f3 (ω (.inl (.inl i))))) = some k)) = Sum.elim (fun k' => if HasG g y ∧ C k' then aPub (0, y) k' else 0) (fun _ => if Zn y then aMain (0, y) else 0) k :=
    (V.mn fun ω => ch (ct y (fun i => f2 (ω (.inl i))) = some k)).trans ((U.mn fun ω => ch (ct y ω = some k)).trans (T.cmn y k))
  refine ⟨co, fun F => (V.mn fun ω => F fun i => f1 (f2 (ω (.inl (.inl i))))).trans ((U.mn fun ω => F fun i => f1 (ω (.inl i))).trans (T.mn F)), cn, fun z ω k h => rev ((cs z ω k).1 h), fun z o => ?_, fun z k => ?_,
    fun d y hd k hk ω => ((cs _ _ _).trans (r0 ⟨d, hd⟩ hk ω)).trans ((cs _ _ _).trans (r3 hd hk ω)).symm, fun z ω h => ⟨?_, ave h⟩, fun z ω ω' h => congrArg ch (propext ?_), fun z => ?_,
    fun d y hd k hk ω h x hx => ?_, fun x hx ω k h => ?_⟩
  · cases o with
    | none =>
      intro ω ω' h; refine congrArg ch (propext ?_)
      rw [cn, cn]
      refine and_congr_right fun a => ?_
      obtain ⟨c, x⟩ := z; obtain rfl : c = 0 := a
      exact ch_iff (S.rdep x (fun i => f1 (f2 (f3 (ω (.inl (.inl (.inl i))))))) (fun i => f1 (f2 (f3 (ω' (.inl (.inl (.inl i))))))) fun i hi => congrArg (fun a => f1 (f2 (f3 a))) (h _ (txR_gamP x (mem_image_of_mem _ hi))))
    | some k =>
      intro ω ω' h; refine congrArg ch (propext ?_)
      rw [cs, cs]
      rcases rcase z k with ⟨y, rfl, hy, hk⟩ | ⟨d, y, rfl, hd, hk⟩ | ⟨d, y, rfl, hd, hk⟩ | ⟨h1, h2⟩
      · rw [r0 hy hk, r0 hy hk]; exact dct (fun i hi => h i (txR_ct0 (.inl hy) hi)) (.inl k)
      · rw [r3 hd hk, r3 hd hk]; exact dct (fun i hi => h i (txR_ct3 hd hi)) (.inl k)
      · rw [r2 hd hk, r2 hd hk]; exact ch_iff (V.dep d _ ω ω' fun i hi => h i (txR_c2 hd hi))
      · rw [r1 h1 h2, r1 h1 h2]; exact dc1 (fun i hi => h i (txR_c1 h2 hi)) _
  · rw [sw]
    rcases rcase z k with ⟨y, rfl, hy, hk⟩ | ⟨d, y, rfl, hd, hk⟩ | ⟨d, y, rfl, hd, hk⟩ | ⟨h1, h2⟩
    · rw [show (fun ω => ch (RC g ct c1 c2 f2 f3 (0, y) k ω)) = _ from funext fun ω => congrArg ch (propext (r0 hy hk ω)), mct]; exact if_pos ⟨hy, hk⟩
    · rw [show (fun ω => ch (RC g ct c1 c2 f2 f3 (3, d) k ω)) = _ from funext fun ω => congrArg ch (propext (r3 hd hk ω)), mct, hC d y hd k hk]; exact if_pos ⟨⟨d, hd⟩, hk⟩
    · rw [show (fun ω => ch (RC g ct c1 c2 f2 f3 (3, d) k ω)) = _ from funext fun ω => congrArg ch (propext (r2 hd hk ω)), V.cmn, if_pos (tied hd)]; exact if_neg hk
    · rw [show (fun ω => ch (RC g ct c1 c2 f2 f3 z k ω)) = _ from funext fun ω => congrArg ch (propext (r1 h1 h2 ω))]
      exact (V.mn fun ω => ch (c1 z ω = some (.inl k))).trans (by rw [U.cmn, if_neg h2]; exact if_neg h1)
  · have h1 : co z ω ≠ some none := fun h' => nrs (ave h) ((cn z ω).1 h')
    cases hz : co z ω with
    | none => rfl
    | some o => cases o with
      | none => exact absurd hz h1
      | some k => exact absurd ((cs z ω k).1 hz) (avc h)
  · by_cases h2 : z.1 = 3 ∧ (g z.2).isSome
    · obtain ⟨c, d⟩ := z; obtain ⟨a, h2⟩ := h2; obtain rfl : c = 3 := a
      obtain ⟨y, hd⟩ := Option.isSome_iff_exists.1 h2
      rw [a2 hd, a2 hd]; exact ch_iff (V.dep d _ ω ω' fun i hi => h i (txR_c2 hd hi))
    · by_cases h0 : z.1 = 0 ∧ Zn z.2
      · obtain ⟨c, x⟩ := z; obtain ⟨a, h0⟩ := h0; obtain rfl : c = 0 := a
        rw [a0 h0, a0 h0]; exact dct (fun i hi => h i (txR_ct0 (.inr h0) hi)) _
      · rw [a1 h0 h2, a1 h0 h2]; exact dc1 (fun i hi => h i (txR_c1 h2 hi)) _
  · by_cases h2 : z.1 = 3 ∧ (g z.2).isSome
    · obtain ⟨c, d⟩ := z; obtain ⟨a, h2⟩ := h2; obtain rfl : c = 3 := a
      obtain ⟨y, hd⟩ := Option.isSome_iff_exists.1 h2
      rw [show (fun ω => ch (AvM ct c1 c2 f2 f3 (3, d) ω)) = _ from funext fun ω => congrArg ch (propext (a2 hd ω)), V.cmn, if_pos (tied hd)]; rfl
    · by_cases h0 : z.1 = 0 ∧ Zn z.2
      · obtain ⟨c, x⟩ := z; obtain ⟨a, h0⟩ := h0; obtain rfl : c = 0 := a
        rw [show (fun ω => ch (AvM ct c1 c2 f2 f3 (0, x) ω)) = _ from funext fun ω => congrArg ch (propext (a0 h0 ω)), mct]; exact if_pos h0
      · rw [show (fun ω => ch (AvM ct c1 c2 f2 f3 z ω)) = _ from funext fun ω => congrArg ch (propext (a1 h0 h2 ω))]
        exact (V.mn fun ω => ch (c1 z ω = some (.inr ()))).trans (by rw [U.cmn, if_neg h2]; exact if_neg h0)
  · have h1 := (r0 ⟨d, hd⟩ hk ω).1 ((cs _ _ _).1 h)
    refine ⟨(T.ev _ _ _ h1).2.2.1 x hx, fun hc ha => ?_⟩
    by_cases e : x = y
    · subst e; exact avc ha ((cs _ _ _).1 h)
    · exact T.ex _ _ _ _ h1 hx hc ((a0 (hZ d y hd x hx e) ω).1 ha)
  · have h1 := (r1 (z := (0, x)) (k := k) (fun h' => hx h'.2.1) (fun h' => n03 h'.1) ω).1 ((cs _ _ _).1 h)
    exact U.pos _ _ _ h1 hx

end LargeTrees.LongChains

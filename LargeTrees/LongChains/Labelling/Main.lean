import LargeTrees.LongChains.Colouring.GoodOutcome
import LargeTrees.LongChains.Finish.HolesOfRows
import LargeTrees.LongChains.Labelling.AfterRepairs
import LargeTrees.LongChains.Labelling.RowsAndRepairs

/-!
# Classes 3/4: the main theorem of the labelling side

`Roles`: every packet belongs to the forced part, to one row, to one reserved edge, or to nothing (greedy packets and inner packets of the holes). **`label_main`**: from the roles, a good outcome and the counts to a labelling of all packets.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion RandomTree.Colour
open scoped Classical

/-- Role of a packet: forced part, row, reserved edge. -/
inductive Prt (𝓡 : Type)
  | z : Prt 𝓡
  | row (ρ : 𝓡) : Prt 𝓡
  | res (k : ℕ) : Prt 𝓡

variable {V 𝓛 I Γ K Kc A : Type} [Fintype V] [Fintype 𝓛] [Fintype I] [Fintype Γ] [Fintype K] [Fintype A] {H N n r cut : ℕ} {c p₀ qp : ℝ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {P : Tr2 H → Law A}
  {base : (Tr2 H → A) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc} {al : Fin 4 × Fin H → Kc → ℝ} {Bf : K → ℝ} {ι : K → Kc} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}

/-- Roles of the ends of a link: equal, or one end in the forced part and the other one in a row. -/
def Cmp {𝓡 : Type} (x y : Option (Prt 𝓡)) : Prop := x = y ∨ (∃ ρ, x = some .z ∧ y = some (.row ρ)) ∨ ∃ ρ, x = some (.row ρ) ∧ y = some .z

theorem Cmp.res {𝓡 : Type} {x y : Option (Prt 𝓡)} (h : Cmp x y) (k : ℕ) : x = some (.res k) ↔ y = some (.res k) := by
  rcases h with rfl | ⟨ρ, rfl, rfl⟩ | ⟨ρ, rfl, rfl⟩ <;> simp

/-- **Roles of the packets.** `v k σ, e k`: reserved edges, `k < m`; `u i`: hole `i`, in the row `ow i`; `γ₀`: leaf gadget; `B`: bound for the children with another role. -/
structure Roles (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) {𝓡 : Type} {J Req : 𝓡 → Type} (f : ∀ ρ, Req ρ → Rq (J ρ)) (pv : ∀ ρ, J ρ → Option Bool → V) (S₀ : Finset V) (v : ℕ → Bool → V) (e : ℕ → 𝓛) (m : ℕ)
    (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (u : I → Fin 8 → V) (ow : I → 𝓡) (γ₀ : Γ) (B : ℕ) (pt : V → Option (Prt 𝓡)) : Prop where
  z : ∀ w, pt w = some .z ↔ w ∈ S₀
  row : ∀ w ρ, pt w = some (.row ρ) ↔ ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = w
  res : ∀ w k, pt w = some (.res k) ↔ k < m ∧ ∃ σ, v k σ = w
  vi : ∀ k < m, v k false ≠ v k true
  sep : ∀ l w, a l = .inr w → pt w ≠ none → pt (b l) ≠ none → Cmp (pt w) (pt (b l))
  he : ∀ k < m, ∃ σ, a (e k) = .inr (v k σ) ∧ b (e k) = v k !σ
  hl : ∀ l w k, a l = .inr w → pt w = some (.res k) → pt (b l) = some (.res k) → l = e k
  ct : ∀ l x k, a l = .inl x → pt (b l) ≠ some (.res k)
  gp : ∀ γ σ, pt (sd γ σ) = pt (ctr γ)
  gv : ∀ γ k, pt (ctr γ) ≠ some (.res k)
  gr : ∀ γ ρ, pt (ctr γ) = some (.row ρ) → ∃ i τ, (∀ σ, Act (f ρ) i σ) ∧ pv ρ i none = ctr γ ∧ pv ρ i (some true) = sd γ τ ∧ pv ρ i (some false) = sd γ !τ
  sid : ∀ γ σ l, (b l = sd γ σ → ∃ p, a l = .inr p ∧ Pln ctr sd hub p ∧ (pt p ≠ none → pt p = pt (sd γ σ))) ∧ (a l = .inr (sd γ σ) → Pln ctr sd hub (b l) ∧ (pt (b l) ≠ none → pt (b l) = pt (sd γ σ)))
  one : ∀ w, (Pln ctr sd hub w ∨ ∃ γ σ, sd γ σ = w) → ∃! l, a l = .inr w
  kid : ∀ w, pt w ≠ some .z → (univ.filter fun l => a l = .inr w ∧ pt (b l) ≠ none ∧ pt (b l) ≠ pt w).card ≤ B
  g₀ : pt (ctr γ₀) = none
  leaf : ∀ l, a l ≠ .inr (ctr γ₀)
  par : ∃ l p, b l = ctr γ₀ ∧ a l = .inr p ∧ ¬ Pln ctr sd hub p ∧ ∀ γ σ, sd γ σ ≠ p
  inL : ∀ i (j : Fin 6), Pln ctr sd hub (u i j.succ.castSucc) ∧ pt (u i j.succ.castSucc) = none
  hE : ∀ i, (∃ s i₀, f (ow i) s = .lab 2 i₀ ∧ pv (ow i) i₀ none = u i 0) ∧ ∃ s i₀, f (ow i) s = .lab 2 i₀ ∧ pv (ow i) i₀ none = u i 7

/-- Packets of the rows that are not placed; `W k`: bound for the rows of the family `k`. -/
theorem unpl {D : ∀ k, Fam P H n r c p₀ (Bf k)} {M : Finset ((k : K) × (D k).R)} {E : K → ℝ} (W : K → ℕ) (few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ E k) :
    ((∑ ρ ∈ univ.filter (fun ρ : (k : K) × (D k).R => ρ ∉ M), W ρ.1 : ℕ) : ℝ) ≤ ∑ k, n * E k * W k := by
  have h1 : ∀ k, ((univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ n * E k := fun k => by
    have h2 : (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M) ⊆ univ.biUnion fun i : Fin n => univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M := fun ρ h =>
      mem_biUnion.2 ⟨(D k).cls ρ, mem_univ _, mem_filter.2 ⟨mem_univ _, rfl, (mem_filter.1 h).2⟩⟩
    refine (Nat.cast_le.2 ((card_le_card h2).trans card_biUnion_le)).trans ?_
    push_cast
    refine (sum_le_sum fun i _ => few k i).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (∑ ρ ∈ univ.filter (fun ρ : (k : K) × (D k).R => ρ ∉ M), W ρ.1) = ∑ k, (univ.filter fun ρ : (D k).R => (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card * W k := by
    rw [sum_filter, Fintype.sum_sigma]; exact sum_congr rfl fun k _ => by rw [← sum_filter]; simp only [sum_const, smul_eq_mul]
  rw [h4]; push_cast
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h1 k) (Nat.cast_nonneg _)

/-- **From placed rows to a labelling.** `S₁ \ S₀`: vertices outside the rows that already have coloured labels (contacts in Class 4). -/
theorem label_rest (hH : 6 ≤ H) (hV : Fintype.card V = H) (hc : H ≤ 2*cut) (hcut : 5*cut ≤ 4*H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) (pal : Pal cut qp P base col al) (D : ∀ k, Fam P H n r c p₀ (Bf k))
    {k₀ : Kc} {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V}
    {S₀ S₁ : Finset V} {q₀ : V → ℕ} {v : ℕ → Bool → V} {e : ℕ → 𝓛} {m : ℕ} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} {ow : I → (k : K) × (D k).R} {γ₀ : Γ} {B : ℕ} {pt : V → Option (Prt ((k : K) × (D k).R))}
    (R : Roles a b (famF D) pv S₁ v e m ctr sd hub u ow γ₀ B pt) (hB : 1 ≤ B) {S₄ : Finset V} (ho : Holes a b S₄ u ed) (cen : ∀ k x, ((2 : Fin 4), x) ∈ (D k).X₀ → x ∈ centralSet H)
    (tS : t ∈ S₀) (len₀ : ∀ l, Ins a b S₀ l → cut < llen a b q₀ l)
    {y : Tr2 H → A} {er : K → ℝ} {ρ c₁ qh ε : ℝ} (pg : PoolGood cut (B+1) N ρ c₁ qh ε (base y))
    -- the state: rows `M` and further coloured vertices `S₁ \ S₀`
    {M : Finset ((k : K) × (D k).R)} {g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H} {q : V → ℕ} (S01 : S₀ ⊆ S₁) (part : Part H a b (S₁ ∪ rowS (famF D) pv M) q) (old : ∀ v ∈ S₀, q v = q₀ v)
    (val : ∀ ρ ∈ M, ∀ i σ, Act (famF D ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)) (lab : ∀ v ∈ S₁ ∪ rowS (famF D) pv M, v ∉ S₀ → ∃ (κ : {κ : Kc // κ ≠ k₀}) (z : _), z.1 ≠ 3 ∧ col z y = some κ.1 ∧ q v ∈ cell H z)
    (lenU : ∀ l, Ins a b (S₁ ∪ rowS (famF D) pv M) l → ¬ Ins a b S₀ l → ∃ (κ : {κ : Kc // κ ≠ k₀}) (x : _), col (3, x) y = some κ.1 ∧ llen a b q l = x.1)
    (hol : ∀ ρ ∈ M, ∀ s i, famF D ρ s = .lab 2 i → ∀ x : Fin H, q (pv ρ i none) = x.1 → (2, x) ∈ (D ρ.1).X₀ ∧ base y (false, x) = 0)
    (few : ∀ k i, ((univ.filter fun ρ : (D k).R => (D k).cls ρ = i ∧ (⟨k, ρ⟩ : (k : K) × (D k).R) ∉ M).card : ℝ) ≤ er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card)
    {ν νc E₁ : ℕ → ℝ} (cnt : ∀ X : Finset ℕ, (∀ h ∈ X, 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b (S₁ ∪ rowS (famF D) pv M) l → llen a b q l + h ≠ H) →
      X.card ≤ m ∧ ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ νc h*h + E₁ h)
    {h₀ : ℕ} (low : ∀ h, 0 < h → h ≤ h₀ → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H) (mz : ∀ γ, ctr γ ∈ S₁ → ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H)
    (lists : ∀ h, h₀ < h → h + cut < H → ν h*h ≤ ((RS h).filter fun x => RepOk col k₀ h x y).card)
    (num : ∀ h, h₀ < h → h + cut < H → 2*(νc h*h + E₁ h) + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card < ν h*h)
    {nW G₀ nT : ℕ} {W : K → ℕ} {e₀ : ℝ} (hU : ∑ k, n * (er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) * W k ≤ nW) (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ W ρ.1)
    (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ G₀) (hT : G₀ + 2*m + nW ≤ nT)
    (big : (((2*(B+1)+3)*((2*(B+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + (S₀.image q₀).card) + 2*(B+1+1)*((B+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H)
    (n1 : 2*(qh*H) + ε*H + 2*(nW : ℕ) ≤ 2*Fintype.card I + e₀) (n2 : (6*Fintype.card I : ℝ) + ε*H ≤ 6*(qh*H) + e₀) (n3 : (7*Fintype.card I : ℝ) + ε*H ≤ 7*(qh*H) + e₀)
    (n4 : ((3*(3*nT+1) + (S₀.image q₀).card : ℕ) : ℝ) ≤ e₀) (n5 : (((B+1)*(3*nT) + 1 + (4*H/5 - cut) : ℕ) : ℝ) ≤ e₀) (he : 3*e₀ ≤ ρ*H) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  have pr {ρ i σ} (h : Act (famF D ρ) i σ) : pt (pv ρ i σ) = some (.row ρ) := (R.row _ _).2 ⟨i, σ, h, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = S₁ ∪ rowS (famF D) pv M := ⟨_, rfl⟩
  have mS {w} : w ∈ S ↔ pt w = some .z ∨ ∃ ρ ∈ M, pt w = some (.row ρ) := by
    rw [hS, mem_union, R.z, mem_rowS]
    exact or_congr Iff.rfl ⟨fun ⟨ρ, hρ, i, σ, h1, h2⟩ => ⟨ρ, hρ, h2 ▸ pr h1⟩, fun ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, (R.row _ _).1 h⟩⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset ℕ, X = (range H).filter fun h => 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H := ⟨_, rfl⟩
  have mX {h} : h ∈ X ↔ 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b S l → llen a b q l + h ≠ H := by
    rw [hX, mem_filter, mem_range]; exact and_iff_right_of_imp fun h => by omega
  obtain ⟨c1, c2⟩ := cnt X fun h hh => hS ▸ mX.1 hh
  have sS : S₀ ⊆ S := hS ▸ S01.trans subset_union_left
  have stp := part; have lnU := lenU
  rw [← hS] at stp lnU
  have X0 : ∀ h ∈ X, h₀ < h ∧ h + cut < H := fun h hh => by
    obtain ⟨g1, g2, g3⟩ := mX.1 hh
    refine ⟨not_le.1 fun g4 => ?_, g2⟩
    obtain ⟨l, g5, g6⟩ := low h g1 g4
    exact g3 l (g5.mono sS) (by rw [llen_congr old g5]; exact g6)
  have vS : ∀ k < m, ∀ σ, v k σ ∉ S := fun k hk σ h => by
    have h1 := (R.res (v k σ) k).2 ⟨hk, σ, rfl⟩
    rcases mS.1 h with h | ⟨ρ, -, h⟩ <;> rw [h1] at h <;> cases h
  obtain ⟨q', p1, p2, p3, p4⟩ := rep_state (ι := fun κ : {κ : Kc // κ ≠ k₀} => κ.1) (k₀ := k₀) pal (fun κ => κ.2) hc stp sS old (fun w hw hw' => lab w (hS ▸ hw) hw') lnU len₀ (X := X) (fun h => mX) (fun h hh => lists h (X0 h hh).1 (X0 h hh).2) c2 (fun h hh => num h (X0 h hh).1 (X0 h hh).2) v e c1
    (fun k hk k' hk' σ σ' h => by
      have h1 := (R.res (v k σ) k).2 ⟨hk, σ, rfl⟩
      have h2 := (R.res (v k σ) k').2 ⟨hk', σ', h.symm⟩
      rw [h1] at h2
      have : k = k' := by injection (Option.some.inj h2)
      subst this
      refine ⟨rfl, ?_⟩
      have := R.vi k hk
      cases σ <;> cases σ'
      · rfl
      · exact absurd h this
      · exact absurd h.symm this
      · rfl) vS R.he (fun l ⟨h1, h2⟩ => by
      have key {w} (hw : w ∈ S ∪ resS v m) : w ∈ S ∨ ∃ k < m, pt w = some (.res k) := by
        rcases mem_union.1 hw with h | h
        · exact .inl h
        · obtain ⟨k, hk, σ, h⟩ := mem_resS.1 h; exact .inr ⟨k, hk, (R.res _ _).2 ⟨hk, σ, h⟩⟩
      have key' {w} (hw : w ∈ S) : pt w ≠ none ∧ ∀ k, pt w ≠ some (.res k) := by
        rcases mS.1 hw with h | ⟨ρ, -, h⟩ <;> rw [h] <;> exact ⟨by simp, fun k h => by cases h⟩
      cases hal : a l with
      | inl x =>
        refine .inl ⟨fun w hw => (by rw [hal] at hw; cases hw), ?_⟩
        refine (key h2).resolve_right fun ⟨k, _, h⟩ => ?_
        exact R.ct l x k hal h
      | inr w =>
        have h3 := key (h1 w hal)
        have h4 := key h2
        have n3 : pt w ≠ none := h3.elim (fun h => (key' h).1) fun ⟨k, _, h⟩ => by rw [h]; simp
        have n4 : pt (b l) ≠ none := h4.elim (fun h => (key' h).1) fun ⟨k, _, h⟩ => by rw [h]; simp
        have h5 := R.sep l w hal n3 n4
        rcases h4 with h4 | ⟨k, hk, h4⟩
        · refine .inl ⟨fun w' hw' => ?_, h4⟩
          rw [hal] at hw'; rw [← Sum.inr.inj hw']
          exact h3.resolve_right fun ⟨k, _, h⟩ => (key' h4).2 k ((h5.res k).1 h)
        · exact .inr ⟨k, hk, R.hl l w k hal ((h5.res k).2 h4) h4⟩)
  obtain ⟨S', hS'⟩ : ∃ S', S' = S ∪ resS v X.card := ⟨_, rfl⟩
  rw [← hS'] at p1 p3 p4
  have mS' {w} : w ∈ S' ↔ pt w = some .z ∨ (∃ ρ ∈ M, pt w = some (.row ρ)) ∨ ∃ k < X.card, pt w = some (.res k) := by
    rw [hS', mem_union, mS, or_assoc, mem_resS]
    exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨k, hk, σ, h⟩ => ⟨k, hk, (R.res _ _).2 ⟨hk.trans_le c1, σ, h⟩⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, ((R.res _ _).1 h).2⟩⟩)
  have pln {w} (h : w ∈ S') : pt w ≠ none := by rcases mS'.1 h with h | ⟨ρ, -, h⟩ | ⟨k, -, h⟩ <;> rw [h] <;> simp
  have plc {w w'} (h : pt w = pt w') : w ∈ S' ↔ w' ∈ S' := by rw [mS', mS', h]
  -- holes of the placed rows
  obtain ⟨S₃, hS₃⟩ : ∃ S₃, S₃ = univ.filter fun w => ¬ ∃ i, ow i ∈ M ∧ ∃ j : Fin 6, w = u i j.succ.castSucc := ⟨_, rfl⟩
  have m3 {w} : w ∈ S₃ ↔ ¬ ∃ i, ow i ∈ M ∧ ∃ j : Fin 6, w = u i j.succ.castSucc := by rw [hS₃, mem_filter]; exact and_iff_right (mem_univ _)
  have ho' : Holes a b S₃ (fun i : {i // ow i ∈ M} => u i.1) (fun i => ed i.1) := by rw [hS₃]; convert ho.sub fun i => ow i ∈ M
  -- counts
  have U2 : ((univ.filter fun ρ : (k : K) × (D k).R => ρ ∉ M).biUnion fun ρ => univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ nW :=
    (card_biUnion_le.trans (sum_le_sum fun ρ _ => hW ρ)).trans (Nat.cast_le.1 ((unpl (E := fun k => er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) W few).trans hU))
  have T1 : (S₃ \ S').card ≤ nT := by
    refine le_trans (card_le_card (t := (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc) ∪ resS v m ∪
      ((univ.filter fun ρ : (k : K) × (D k).R => ρ ∉ M).biUnion fun ρ => univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc)) fun w hw => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      rcases h3 : pt w with _ | _ | ρ | k
      · by_cases h4 : ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc
        · obtain ⟨i, j, h4⟩ := h4
          exact mem_union_right _ (mem_biUnion.2 ⟨ow i, mem_filter.2 ⟨mem_univ _, fun h5 => m3.1 h1 ⟨i, h5, j, h4⟩⟩, mem_filter.2 ⟨mem_univ _, .inr ⟨i, rfl, j, h4⟩⟩⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, h4⟩))
      · exact absurd (mS'.2 (.inl h3)) h2
      · exact mem_union_right _ (mem_biUnion.2 ⟨ρ, mem_filter.2 ⟨mem_univ _, fun h5 => h2 (mS'.2 (.inr (.inl ⟨ρ, h5, h3⟩)))⟩, mem_filter.2 ⟨mem_univ _, .inl h3⟩⟩)
      · obtain ⟨h4, σ, h5⟩ := (R.res _ _).1 h3
        exact mem_union_left _ (mem_union_right _ (mem_resS.2 ⟨k, h4, σ, h5⟩))
    · have h1 : (resS v m).card ≤ 2*m := card_image_le.trans (by rw [card_product, card_range, card_univ, Fintype.card_bool, mul_comm])
      exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hG h1)) U2).trans hT)
  have I1 : Fintype.card I ≤ Fintype.card {i // ow i ∈ M} + nW := by
    have h1 : (univ.filter fun i => ¬ ow i ∈ M).card ≤ nW := le_trans (card_le_card_of_injOn (fun i => u i (0 : Fin 6).succ.castSucc) (fun i hi => mem_coe.2 (mem_biUnion.2 ⟨ow i, mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hi)).2⟩, mem_filter.2 ⟨mem_univ _, .inr ⟨i, rfl, 0, rfl⟩⟩⟩))
      fun i _ i' _ h => (Prod.mk.inj (ho.inner.injOn (Set.mem_univ (i, (0 : Fin 6))) (Set.mem_univ (i', (0 : Fin 6))) h)).1) U2
    have h2 : Fintype.card {i // ow i ∈ M} = (univ.filter fun i => ow i ∈ M).card := Fintype.card_subtype _
    have h3 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset I)) fun i => ow i ∈ M
    rw [card_univ] at h3; omega
  have I2 : Fintype.card {i // ow i ∈ M} ≤ Fintype.card I := Fintype.card_subtype_le _
  have I1' : (Fintype.card I : ℝ) ≤ Fintype.card {i // ow i ∈ M} + (nW : ℕ) := by exact_mod_cast I1
  have I2' : (Fintype.card {i // ow i ∈ M} : ℝ) ≤ Fintype.card I := by exact_mod_cast I2
  have hE {i} (hi : ow i ∈ M) {w} (hw : ∃ s i₀, famF D (ow i) s = .lab 2 i₀ ∧ pv (ow i) i₀ none = w) : w ∈ S' ∧ ∀ x : Fin H, q' w = x.1 → x ∈ initE (base y) := by
    obtain ⟨s, i₀, h1, rfl⟩ := hw
    have h2 : pv (ow i) i₀ none ∈ S := mS.2 (.inr ⟨ow i, hi, pr ⟨s, 2, h1⟩⟩)
    refine ⟨hS' ▸ mem_union_left _ h2, fun x hx => ?_⟩
    rw [p2 _ h2] at hx
    obtain ⟨h3, h4⟩ := hol _ hi s i₀ h1 x hx
    exact mem_filter.2 ⟨cen _ _ h3, h4⟩
  obtain ⟨l₀, w₀, h1, h2, h3, h4⟩ := R.par
  obtain ⟨q₂, f1, f2, f3⟩ := lab_end (S := S') (S₃ := S₃) (q₁ := q') (γ₀ := γ₀) (l₀ := l₀) (p₀ := w₀) (B := B) (nT := nT) (e := e₀) (base y) hH hV fr ga p1 p3 (mS'.2 (.inl ((R.z _).2 (S01 tS)))) (fun γ σ => plc (R.gp γ σ))
    (fun γ σ l => ⟨fun h => by obtain ⟨p, g1, g2, g3⟩ := (R.sid γ σ l).1 h; exact ⟨p, g1, g2, fun h => (plc (g3 (pln h))).1 h⟩,
      fun h => by obtain ⟨g2, g3⟩ := (R.sid γ σ l).2 h; exact ⟨g2, fun h => (plc (g3 (pln h))).1 h⟩⟩) R.one
    (fun w hw => (card_le_card fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1, pln (mem_filter.1 hl).2.2, fun h => hw ((plc h).1 (mem_filter.1 hl).2.2)⟩).trans (R.kid w fun h => hw (mS'.2 (.inl h)))) hB
    (fun h => pln h R.g₀) R.leaf ⟨h1, h2⟩ ⟨h3, h4⟩ ho' (fun w hw => m3.2 fun ⟨i, _, j, h⟩ => pln hw (h ▸ (R.inL i j).2)) (fun w hw => by
      obtain ⟨i, _, j, h⟩ := Classical.not_not.1 (mt m3.2 hw); rw [h]; exact (R.inL i j).1)
    (fun i => ⟨(hE i.2 (R.hE i.1).1).1, (hE i.2 (R.hE i.1).2).1⟩) (fun i x hx => hx.elim ((hE i.2 (R.hE i.1).1).2 x) ((hE i.2 (R.hE i.1).2).2 x)) pg.one pg.gad pg.par (by rw [card_empty]; exact T1) big pg.good p4 hcut
    (by have := pg.nE; linarith) (by have := pg.nP; linarith) (by have := pg.nD; linarith) n4 n5 he
  refine ⟨q₂, f1, fun w hw => ?_, fun γ => ?_⟩
  · have h5 : w ∈ S := sS hw
    rw [f2 w (hS' ▸ mem_union_left _ h5), p2 w h5, old w hw]
  · by_cases h5 : ctr γ ∈ S'
    · rcases mS'.1 h5 with h6 | ⟨ρ', hρ, h6⟩ | ⟨k, -, h6⟩
      · have keep {w} (hw : pt w = some .z) : q₂ w = q w := by
          have h7 : w ∈ S := mS.2 (.inl hw)
          rw [f2 w (hS' ▸ mem_union_left _ h7), p2 w h7]
        obtain ⟨σ, g1, g2⟩ := mz γ ((R.z _).1 h6)
        exact ⟨σ, by rw [keep h6, keep ((R.gp γ σ).trans h6)]; exact g1, by rw [keep h6, keep ((R.gp γ !σ).trans h6)]; exact g2⟩
      · obtain ⟨i, τ, g1, g2, g3, g4⟩ := R.gr γ ρ' h6
        have val' : ∀ σ, (q₂ (pv ρ' i σ) : ℤ) = vl H σ (g ρ' i) := fun σ => by
          have h7 : pv ρ' i σ ∈ S := mS.2 (.inr ⟨ρ', hρ, pr (g1 σ)⟩)
          rw [f2 _ (hS' ▸ mem_union_left _ h7), p2 _ h7]; exact val ρ' hρ i σ (g1 σ)
        have v0 : (q₂ (ctr γ) : ℤ) = (g ρ' i).1 := g2 ▸ val' none
        have v1 : (q₂ (sd γ τ) : ℤ) = H - (g ρ' i).1 := g3 ▸ val' (some true)
        have v2 : (q₂ (sd γ !τ) : ℤ) = H - 1 - (g ρ' i).1 := g4 ▸ val' (some false)
        exact ⟨τ, by omega, by omega⟩
      · exact absurd h6 (R.gv γ k)
    · exact ⟨false, f3 γ h5⟩

/-- **Main theorem of the labelling side.** `W k`: packets of a row of the family `k` with the inner packets of its holes, `nW`: packets of the rows that are not placed, `G₀`: packets without a role outside the holes. -/
theorem label_main (hH : 6 ≤ H) (hV : Fintype.card V = H) (hc : H ≤ 2*cut) (hcut : 5*cut ≤ 4*H) (fr : Frs H N a b t rk) (ga : Gads ctr sd) (pal : Pal cut qp P base col al) (D : ∀ k, Fam P H n r c p₀ (Bf k)) (hι : Function.Injective ι)
    (hav : ∀ k x y, (D k).av x y → col x y = some (ι k)) {k₀ : Kc} (hk : ∀ k, ι k ≠ k₀) {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V} {lk : ∀ ρ : (k : K) × (D k).R, (D ρ.1).Req → 𝓛} {S₀ : Finset V} {q₀ : V → ℕ} (pk : RowPk (cutA a b S₀ q₀) (cutB a b S₀) (famF D) pv lk)
    {v : ℕ → Bool → V} {e : ℕ → 𝓛} {m : ℕ} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} {ow : I → (k : K) × (D k).R} {γ₀ : Γ} {B : ℕ} {pt : V → Option (Prt ((k : K) × (D k).R))}
    (R : Roles a b (famF D) pv S₀ v e m ctr sd hub u ow γ₀ B pt) (hB : 1 ≤ B) {S₄ : Finset V} (ho : Holes a b S₄ u ed) (cen : ∀ k x, ((2 : Fin 4), x) ∈ (D k).X₀ → x ∈ centralSet H)
    (tS : t ∈ S₀) (h0 : Part H a b S₀ q₀) (len₀ : ∀ l, Ins a b S₀ l → cut < llen a b q₀ l)
    {y : Tr2 H → A} {er : K → ℝ} (hD : ∀ k, (D k).Done y (er k)) {ρ c₁ qh ε : ℝ} (pg : PoolGood cut (B+1) N ρ c₁ qh ε (base y))
    {ν νc E₁ : ℕ → ℝ} (cnt : ∀ M g q, RowsUp a b base col ι D pv y er S₀ q₀ M g q → ∀ X : Finset ℕ, (∀ h ∈ X, 0 < h ∧ h + cut < H ∧ ∀ l, Ins a b (S₀ ∪ rowS (famF D) pv M) l → llen a b q l + h ≠ H) →
      X.card ≤ m ∧ ∀ h ∈ X, ((X.filter fun k => 2*h/3 - 1 < k ∧ k < h).card : ℝ) ≤ νc h*h + E₁ h)
    {h₀ : ℕ} (low : ∀ h, 0 < h → h ≤ h₀ → ∃ l, Ins a b S₀ l ∧ llen a b q₀ l + h = H) (mz : ∀ γ, ctr γ ∈ S₀ → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H)
    (lists : ∀ h, h₀ < h → h + cut < H → ν h*h ≤ ((RS h).filter fun x => RepOk col k₀ h x y).card)
    (num : ∀ h, h₀ < h → h + cut < H → 2*(νc h*h + E₁ h) + ((RS h).filter fun x => x ∈ S₀.image q₀ ∨ H + x - h ∈ S₀.image q₀).card < ν h*h)
    {nW G₀ nT : ℕ} {W : K → ℕ} {e₀ : ℝ} (hU : ∑ k, n * (er k + (hitF (D k) (S₀.image q₀) (lenS H a b S₀ q₀)).card) * W k ≤ nW) (hW : ∀ ρ, (univ.filter fun w => pt w = some (.row ρ) ∨ ∃ i, ow i = ρ ∧ ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ W ρ.1)
    (hG : (univ.filter fun w => pt w = none ∧ ¬ ∃ i, ∃ j : Fin 6, w = u i j.succ.castSucc).card ≤ G₀) (hT : G₀ + 2*m + nW ≤ nT)
    (big : (((2*(B+1)+3)*((2*(B+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + (S₀.image q₀).card) + 2*(B+1+1)*((B+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H)
    (n1 : 2*(qh*H) + ε*H + 2*(nW : ℕ) ≤ 2*Fintype.card I + e₀) (n2 : (6*Fintype.card I : ℝ) + ε*H ≤ 6*(qh*H) + e₀) (n3 : (7*Fintype.card I : ℝ) + ε*H ≤ 7*(qh*H) + e₀)
    (n4 : ((3*(3*nT+1) + (S₀.image q₀).card : ℕ) : ℝ) ≤ e₀) (n5 : (((B+1)*(3*nT) + 1 + (4*H/5 - cut) : ℕ) : ℝ) ≤ e₀) (he : 3*e₀ ≤ ρ*H) :
    ∃ q, Full H a b q ∧ (∀ w ∈ S₀, q w = q₀ w) ∧ ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H := by
  have pr {ρ i σ} (h : Act (famF D ρ) i σ) : pt (pv ρ i σ) = some (.row ρ) := (R.row _ _).2 ⟨i, σ, h, rfl⟩
  obtain ⟨M, g, q, st⟩ := rows_state (by omega : 0 < H) pal D hι hav pk hD h0 (fun ρ i σ h h1 => by have := (pr h).symm.trans ((R.z _).2 h1); cases this)
  refine label_rest hH hV hc hcut fr ga pal D R hB ho cen tS len₀ pg (M := M) (g := g) (q := q) (Subset.refl _) st.part st.old st.val
    (fun w hw hw' => by obtain ⟨k, z, h⟩ := st.lab w ((mem_union.1 hw).resolve_left hw'); exact ⟨⟨ι k, hk k⟩, z, h⟩) (fun l h1 h2 => by obtain ⟨k, x, -, h⟩ := st.lenU l h1 h2; exact ⟨⟨ι k, hk k⟩, x, h⟩)
    st.hol st.few (cnt M g q st) low (fun γ h => ?_) lists num hU hW hG hT big n1 n2 n3 n4 n5 he
  obtain ⟨σ, h1, h2⟩ := mz γ h
  have k1 {w} (hw : pt w = pt (ctr γ)) : q w = q₀ w := st.old w ((R.z _).1 (hw.trans ((R.z _).2 h)))
  exact ⟨σ, by rw [k1 rfl, k1 (R.gp γ σ)]; exact h1, by rw [k1 rfl, k1 (R.gp γ !σ)]; exact h2⟩

end LargeTrees.LongChains

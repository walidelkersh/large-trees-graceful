import LargeTrees.Start.Pattern

/-!
# A periodic pattern of copies of an unbalanced bounded forest

A `Shape` is a bipartite graph whose classes, moved at speeds `c true` and `c false`, need less than all labels
(`fit`, the condition `(√A+√B)² < 2e` of `forest.tex`). `cyc`: copies in both orientations, periodic with steps `st`,
have distinct labels and distinct deficits mod `W`, and cover nearly all residues mod `W`. The classes of labels are
separated by the low digit on the left and by the next digit on the right, so deficits are exactly uniform.
-/

noncomputable section

namespace LargeTrees.Start
open Finset Function RandomTree.Colour LargeTrees.Rows LargeTrees.Place
open scoped Classical

/-- Integers whose last digit in base `K` lies in `[b, b+l)`. -/
def encL (K l b z : ℕ) : ℕ := K*(z/l) + (b + z%l)
/-- Integers whose second digit in base `K` lies in `[b, b+l)`. -/
def encR (K l b z : ℕ) : ℕ := K*encL K l b (z/K) + z%K

section enc
variable {K l b s z z' : ℕ}

theorem encL_mod (hl : 0 < l) (hK : b + l ≤ K) : encL K l b z % K = b + z%l ∧ encL K l b z / K = z/l := by
  have h1 := Nat.mod_lt z hl
  unfold encL
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show b + z%l < K by omega)]
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show b + z%l < K by omega), add_zero]

theorem encR_mod (hK : 0 < K) : encR K l b z % K = z%K ∧ encR K l b z / K = encL K l b (z/K) := by
  have h1 := Nat.mod_lt z hK
  unfold encR
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_mod]
  · rw [Nat.mul_add_div hK, Nat.div_eq_of_lt h1, add_zero]

theorem modEq_digits (hK : 0 < K) (h : z ≡ z' [MOD K*s]) : z%K = z'%K ∧ z/K ≡ z'/K [MOD s] := by
  have h1 : z%K = z'%K := h.of_mul_right s
  refine ⟨h1, ?_⟩
  rw [← Nat.div_add_mod z K, ← Nat.div_add_mod z' K, h1] at h
  exact Nat.ModEq.mul_left_cancel' hK.ne' (Nat.ModEq.add_right_cancel' _ h)

theorem digits_modEq (h1 : z%l = z'%l) (h2 : z/l ≡ z'/l [MOD s]) : z ≡ z' [MOD l*s] := by
  rw [← Nat.div_add_mod z l, ← Nat.div_add_mod z' l, h1]
  exact (h2.mul_left' l).add_right _

theorem encL_inj (hl : 0 < l) (hK : b + l ≤ K) (h : encL K l b z ≡ encL K l b z' [MOD K*s]) :
    z ≡ z' [MOD l*s] := by
  obtain ⟨h1, h2⟩ := modEq_digits (by omega) h
  rw [(encL_mod hl hK).1, (encL_mod hl hK).1] at h1
  rw [(encL_mod hl hK).2, (encL_mod hl hK).2] at h2
  exact digits_modEq (by omega) h2

theorem encR_inj (hl : 0 < l) (hK : b + l ≤ K) (h : encR K l b z ≡ encR K l b z' [MOD K*(K*s)]) :
    z ≡ z' [MOD K*(l*s)] := by
  have h0 : 0 < K := by omega
  obtain ⟨h1, h2⟩ := modEq_digits h0 h
  rw [(encR_mod h0).1, (encR_mod h0).1] at h1
  rw [(encR_mod h0).2, (encR_mod h0).2] at h2
  exact digits_modEq h1 (encL_inj hl hK h2)

/-- A residue class mod `p` in `Fin N`. -/
theorem fiber {p N : ℕ} (hp : p ∣ N) (hN : 0 < N) (S : Finset (Fin N))
    (h : ∀ i ∈ S, ∀ j ∈ S, i.val ≡ j.val [MOD p]) : S.card ≤ N/p := by
  have hp0 := Nat.pos_of_dvd_of_pos hp hN
  rw [← card_range (N/p)]
  refine card_le_card_of_injOn (fun i => i.val/p) (fun i _ => mem_coe.2 (mem_range.2 ?_)) fun i hi j hj he => ?_
  · exact Nat.div_lt_div_of_lt_of_dvd hp i.isLt
  · have h1 := h i (mem_coe.1 hi) j (mem_coe.1 hj)
    have h2 := Nat.div_add_mod i.val p
    have h3 := Nat.div_add_mod j.val p
    have h4 : i.val/p = j.val/p := he
    have h5 : i.val%p = j.val%p := h1
    exact Fin.ext (by rw [← h2, ← h3, h4, h5])
end enc

/-- Bipartite graph with speeds of its classes. -/
structure Shape (V : Type) [Fintype V] [DecidableEq V] where
  cl : V → Bool
  Ed : Finset (V × V)
  ne : Ed.Nonempty
  bip : ∀ e ∈ Ed, cl e.1 = true ∧ cl e.2 = false
  c : Bool → ℕ
  cpos : ∀ β, 0 < c β
  fit : ((univ.filter fun v => cl v = true).card*c false + (univ.filter fun v => cl v = false).card*c true)*
    (c true + c false) < 2*Ed.card*(c true*c false)

namespace Shape
variable {V : Type} [Fintype V] [DecidableEq V] (P : Shape V) (q : ℕ)

def cnt (β : Bool) : ℕ := (univ.filter fun v => P.cl v = β).card
def cc : ℕ := P.c true + P.c false
def K : ℕ := 8*P.Ed.card*(P.c true*P.c false)
def l (β : Bool) : ℕ := 4*P.cnt β*P.cc*P.c (!β)
def bs (β : Bool) : ℕ := if β then 0 else P.l true
def st (β : Bool) : ℕ := P.c β*(P.K*(P.K*q))
def W : ℕ := P.cc*(P.K*(P.K*q))
/-- Range of the random coordinates. -/
def N : ℕ := P.l true*P.l false*(P.c true*P.c false*P.cc)*(P.K*q)
/-- Label of a vertex of class `β` in orientation `o`: on the left when `β = o`. -/
def enc (o β : Bool) (z : ℕ) : ℕ := if β = o then encL P.K (P.l β) (P.bs β) z else encR P.K (P.l β) (P.bs β) z

variable {P q}

theorem e0 : 0 < P.Ed.card := card_pos.2 P.ne
theorem cc0 : 0 < P.cc := Nat.add_pos_left (P.cpos _) _
theorem K0 : 0 < P.K := by
  have := P.cpos true; have := P.cpos false; have := P.e0
  unfold K; positivity
theorem cnt0 (β : Bool) : 0 < P.cnt β := by
  obtain ⟨e, he⟩ := P.ne
  obtain ⟨h1, h2⟩ := P.bip e he
  refine card_pos.2 ?_
  cases β
  · exact ⟨e.2, mem_filter.2 ⟨mem_univ _, h2⟩⟩
  · exact ⟨e.1, mem_filter.2 ⟨mem_univ _, h1⟩⟩
theorem l0 (β : Bool) : 0 < P.l β := by
  have := P.cnt0 β; have := P.cc0; have := P.cpos (!β)
  unfold l; positivity

theorem l_sum : P.l true + P.l false + 4 ≤ P.K := by
  have h1 := P.fit
  have h2 : P.l true + P.l false = 4*(((univ.filter fun v => P.cl v = true).card*P.c false +
      (univ.filter fun v => P.cl v = false).card*P.c true)*(P.c true + P.c false)) := by
    unfold l cnt cc; simp only [Bool.not_true, Bool.not_false]; ring
  have h3 : P.K = 4*(2*P.Ed.card*(P.c true*P.c false)) := by unfold K; ring
  omega

theorem bs_le (β : Bool) : P.bs β + P.l β + 4 ≤ P.K := by
  have := P.l_sum
  cases β <;> simp only [bs, if_true, Bool.false_eq_true, if_false] <;> omega

theorem st0 (hq : 0 < q) (β : Bool) : 0 < P.st q β := by
  have := P.cpos β; have := P.K0; unfold st; positivity
theorem W0 (hq : 0 < q) : 0 < P.W q := by
  have := P.cc0; have := P.K0; unfold W; positivity
theorem N0 (hq : 0 < q) : 0 < P.N q := by
  have := P.cpos true; have := P.cpos false; have := P.K0; have := P.cc0; have := P.l0 true; have := P.l0 false
  unfold N; positivity
theorem W_eq : P.W q = P.st q true + P.st q false := by unfold W st cc; ring
theorem st_lt (hq : 0 < q) (β : Bool) : P.st q β < P.W q := by
  have h1 := P.st0 hq true; have h2 := P.st0 hq false
  rw [W_eq]; cases β <;> omega

/-- Labels congruent modulo a multiple of `K²q` come from congruent coordinates. -/
theorem enc_inj {o β : Bool} {s z z' : ℕ} (h : P.enc o β z ≡ P.enc o β z' [MOD s*(P.K*(P.K*q))]) :
    z ≡ z' [MOD P.l β*(s*(P.K*q))] := by
  have h1 := P.bs_le β
  unfold enc at h
  split at h
  · rw [show s*(P.K*(P.K*q)) = P.K*(s*(P.K*q)) by ring] at h
    exact encL_inj (P.l0 β) (by omega) h
  · rw [show s*(P.K*(P.K*q)) = P.K*(P.K*(s*q)) by ring] at h
    have h2 := encR_inj (P.l0 β) (by omega) h
    rwa [show P.K*(P.l β*(s*q)) = P.l β*(s*(P.K*q)) by ring] at h2

theorem dvd_st (β : Bool) : P.l β*(P.c β*(P.K*q)) ∣ P.N q := by
  unfold N; cases β
  · exact ⟨P.l true*(P.c true*P.cc), by ring⟩
  · exact ⟨P.l false*(P.c false*P.cc), by ring⟩
theorem dvd_W (β : Bool) : P.l β*(P.cc*(P.K*q)) ∣ P.N q := by
  unfold N; cases β
  · exact ⟨P.l true*(P.c true*P.c false), by ring⟩
  · exact ⟨P.l false*(P.c true*P.c false), by ring⟩
theorem dvd_K : P.K*q ∣ P.N q := ⟨P.l true*P.l false*(P.c true*P.c false*P.cc), by unfold N; ring⟩

abbrev At (P : Shape V) := V ⊕ {e // e ∈ P.Ed}
abbrev Tk (P : Shape V) (q : ℕ) := (Bool × Bool × Fin (P.W q)) ⊕ Fin (P.W q)

variable (P)

def sup : P.At → Finset V := Sum.elim (fun v => {v}) fun e => {e.1.1, e.1.2}

/-- Label of `v`. -/
def pos (o : Bool) (X : V → Fin (P.N q)) (v : V) : ℕ := P.enc o (P.cl v) (X v).val

def tok (hq : 0 < q) (o : Bool) (X : V → Fin (P.N q)) : P.At → P.Tk q := Sum.elim
  (fun v => .inl (decide (P.cl v = o), P.cl v, ⟨P.pos o X v % P.st q (P.cl v),
    (Nat.mod_lt _ (P.st0 hq _)).trans (P.st_lt hq _)⟩))
  fun e => .inr ⟨(P.pos o X e.1.1 + P.pos o X e.1.2) % P.W q, Nat.mod_lt _ (P.W0 hq)⟩

variable {P}

theorem pos_off {o : Bool} {X : V → Fin (P.N q)} {u v : V} (h : v ≠ u) (j) :
    P.pos o (update X u j) v = P.pos o X v := by unfold pos; rw [update_of_ne h]

theorem ends {e : V × V} (he : e ∈ P.Ed) : e.1 ≠ e.2 := fun h => by
  have h1 := (P.bip e he).1
  rw [h, (P.bip e he).2] at h1; exact Bool.noConfusion h1

theorem big (hq : 0 < q) {β : Bool} {s : ℕ} (hs : 0 < s) (S : Finset (Fin (P.N q)))
    (hd : P.l β*(s*(P.K*q)) ∣ P.N q) (h : ∀ i ∈ S, ∀ j ∈ S, i.val ≡ j.val [MOD P.l β*(s*(P.K*q))]) :
    S.card ≤ P.N q/(P.K*q) := by
  refine (fiber hd (P.N0 hq) S h).trans (Nat.div_le_div_left ?_ (Nat.mul_pos P.K0 hq))
  rw [← mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (P.l0 β) hs)

theorem isLocal (hq : 0 < q) : Local (P.tok hq) P.sup (P.N q/(P.K*q)) where
  ne a := by rcases a with v | e <;> simp [sup]
  off o X a v hv j := by
    rcases a with u | e
    · have h : u ≠ v := fun h => hv (by simp [sup, h])
      simp only [tok, Sum.elim_inl, pos_off h]
    · have h1 : e.1.1 ≠ v := fun h => hv (by simp [sup, h])
      have h2 : e.1.2 ≠ v := fun h => hv (by simp [sup, h])
      simp only [tok, Sum.elim_inr, pos_off h1, pos_off h2]
  few o X a v hv t := by
    rcases a with u | e
    · obtain rfl : v = u := by simpa [sup] using hv
      refine big hq (P.cpos (P.cl v)) _ (dvd_st (P.cl v)) fun i hi j hj => enc_inj (o:=o) ?_
      have h1 := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
      simp only [tok, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, pos, update_self] at h1
      exact h1
    · have hne := ends e.2
      have h0 : v = e.1.1 ∨ v = e.1.2 := by simpa [sup] using hv
      refine big hq (β:=P.cl v) P.cc0 _ (dvd_W (P.cl v)) fun i hi j hj => enc_inj (o:=o) ?_
      have h1 := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
      simp only [tok, Sum.elim_inr, Sum.inr.injEq, Fin.mk.injEq] at h1
      rcases h0 with rfl | rfl
      · simp only [pos_off hne.symm] at h1
        simp only [pos, update_self] at h1
        exact Nat.ModEq.add_right_cancel' _ h1
      · simp only [pos_off hne] at h1
        simp only [pos, update_self] at h1
        exact Nat.ModEq.add_left_cancel' _ h1
  cross a a' hne := by
    rcases a with u | e <;> rcases a' with u' | e'
    · exact Or.inl ⟨u, by simp [sup], fun h => hne (by rw [show u = u' by simpa [sup] using h])⟩
    · right
      by_cases h : e'.1.1 = u
      · refine ⟨e'.1.2, by simp [sup], fun h1 => ?_⟩
        have h2 : e'.1.2 = u := by simpa [sup] using h1
        exact ends e'.2 (h.trans h2.symm)
      · exact ⟨e'.1.1, by simp [sup], fun h1 => h (by simpa [sup] using h1)⟩
    · left
      by_cases h : e.1.1 = u'
      · refine ⟨e.1.2, by simp [sup], fun h1 => ?_⟩
        have h2 : e.1.2 = u' := by simpa [sup] using h1
        exact ends e.2 (h.trans h2.symm)
      · exact ⟨e.1.1, by simp [sup], fun h1 => h (by simpa [sup] using h1)⟩
    · left
      have b1 := P.bip _ e.2
      have b2 := P.bip _ e'.2
      by_cases h : e.1.1 = e'.1.1
      · refine ⟨e.1.2, by simp [sup], fun h1 => ?_⟩
        have h2 : e.1.2 = e'.1.1 ∨ e.1.2 = e'.1.2 := by simpa [sup] using h1
        rcases h2 with h2 | h2
        · rw [h2, b2.1] at b1; exact Bool.noConfusion b1.2
        · exact hne (by rw [Subtype.ext (Prod.ext h h2)])
      · refine ⟨e.1.1, by simp [sup], fun h1 => ?_⟩
        have h2 : e.1.1 = e'.1.1 ∨ e.1.1 = e'.1.2 := by simpa [sup] using h1
        rcases h2 with h2 | h2
        · exact h h2
        · rw [h2, b2.2] at b1; exact Bool.noConfusion b1.1

variable (hq : 0 < q)

theorem prob_label (o : Bool) (v : V) (t : P.Tk q) :
    prob (offs V (P.N q) (N0 hq)) (fun X => P.tok hq o X (.inl v) = t) ≤
      1/(P.l (P.cl v)*(P.c (P.cl v)*(P.K*q)) : ℕ) := by
  have h0 := dvd_st (P:=P) (q:=q) (P.cl v)
  have h1 := one_offset (N0 hq) v (Q:=fun X => P.tok hq o X (.inl v) = t) (Q':=fun _ => True)
    (k:=P.N q/(P.l (P.cl v)*(P.c (P.cl v)*(P.K*q)))) (fun X => ⟨univ.filter fun j =>
      P.tok hq o (update X v j) (.inl v) = t, fiber h0 (N0 hq) _ fun i hi j hj => enc_inj (o:=o) ?_, fun j hj =>
        mem_filter.2 ⟨mem_univ _, hj⟩⟩) fun _ _ _ => trivial
  · refine h1.trans ((mul_le_of_le_one_right (by positivity) (prob_one_le _ _)).trans (le_of_eq ?_))
    have h2 : (P.N q : ℝ) ≠ 0 := by exact_mod_cast (N0 hq).ne'
    rw [Nat.cast_div_charZero h0, div_right_comm, div_self h2]
  · have h1 := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
    simp only [tok, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, pos, update_self] at h1
    exact h1

/-- Deficits are exactly uniform. -/
theorem prob_len (o : Bool) (e : {e // e ∈ P.Ed}) (t : P.Tk q) :
    prob (offs V (P.N q) (N0 hq)) (fun X => P.tok hq o X (.inr e) = t) ≤ 1/(P.W q : ℕ) := by
  have hN : (P.N q : ℝ) ≠ 0 := by exact_mod_cast (N0 hq).ne'
  have hK := P.K0
  rcases t with t | t
  · refine le_trans (le_of_eq (prob_zero _ fun X h => ?_)) (by positivity)
    simp [tok] at h
  obtain ⟨x, y, hxy, hx, hy, hs⟩ : ∃ x y : V, x ≠ y ∧ P.cl x = o ∧ P.cl y ≠ o ∧
      ∀ X : V → Fin (P.N q), P.pos o X e.1.1 + P.pos o X e.1.2 = P.pos o X x + P.pos o X y := by
    have h1 := P.bip _ e.2
    cases o
    · exact ⟨e.1.2, e.1.1, (ends e.2).symm, h1.2, by rw [h1.1]; decide, fun X => add_comm _ _⟩
    · exact ⟨e.1.1, e.1.2, ends e.2, h1.1, by rw [h1.2]; decide, fun X => rfl⟩
  have hb := P.bs_le o
  have h0 := dvd_W (P:=P) (q:=q) o
  let Q' (X : V → Fin (P.N q)) : Prop := ∃ i < P.l o, (P.bs o + i + (X y).val) % P.K = t.val % P.K
  have ev (X : V → Fin (P.N q)) (h : P.tok hq o X (.inr e) = .inr t) : (P.pos o X x + P.pos o X y) % P.W q = t.val := by
    simp only [tok, Sum.elim_inr, Sum.inr.injEq] at h
    rw [← hs]; exact congrArg Fin.val h
  have h1 := one_offset (N0 hq) x (Q:=fun X => P.tok hq o X (.inr e) = .inr t) (Q':=Q')
    (k:=P.N q/(P.l o*(P.cc*(P.K*q)))) (fun X => ⟨univ.filter fun j =>
      P.tok hq o (update X x j) (.inr e) = .inr t, fiber h0 (N0 hq) _ fun i hi j hj => ?_, fun j hj =>
        mem_filter.2 ⟨mem_univ _, hj⟩⟩) fun X j hj => ?_
  · have h2 : prob (offs V (P.N q) (N0 hq)) Q' ≤ (P.l o : ℝ)/P.K := by
      rw [prob_offs (N0 hq) y fun z => ∃ i < P.l o, (P.bs o + i + z.val) % P.K = t.val % P.K]
      have dK : P.K ∣ P.N q := (Dvd.intro _ rfl).trans dvd_K
      have h3 : (univ.filter fun z : Fin (P.N q) => ∃ i < P.l o, (P.bs o + i + z.val) % P.K = t.val % P.K).card ≤
          P.l o*(P.N q/P.K) := by
        have h4 : (univ.filter fun z : Fin (P.N q) => ∃ i < P.l o, (P.bs o + i + z.val) % P.K = t.val % P.K) ⊆
            (range (P.l o)).biUnion fun i => univ.filter fun z : Fin (P.N q) =>
              (P.bs o + i + z.val) % P.K = t.val % P.K := by
          intro z hz
          obtain ⟨i, hi, h5⟩ := (mem_filter.1 hz).2
          exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2 ⟨mem_univ _, h5⟩⟩
        refine (card_le_card h4).trans ((card_biUnion_le_card_mul _ _ (P.N q/P.K) fun i _ => ?_).trans ?_)
        · refine fiber dK (N0 hq) _ fun z hz z' hz' => ?_
          exact Nat.ModEq.add_left_cancel' _ ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)
        · rw [card_range]
      have h5 := (Nat.cast_le (α:=ℝ)).2 h3
      rw [Nat.cast_mul, Nat.cast_div_charZero dK] at h5
      have h6 : (0:ℝ) < P.N q := by exact_mod_cast N0 hq
      rw [div_le_iff₀ h6]
      rw [show (P.l o : ℝ)*(P.N q/P.K) = P.l o/P.K*P.N q by ring] at h5
      convert h5
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (le_of_eq ?_)
    rw [Nat.cast_div_charZero h0]
    have h3 : (P.l o : ℝ) ≠ 0 := by exact_mod_cast (P.l0 o).ne'
    have h4 : (P.K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have h5 : (P.cc : ℝ) ≠ 0 := by exact_mod_cast (cc0 (P:=P)).ne'
    have h6 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold W; push_cast; field_simp; ring
  · have h2 := (ev _ (mem_filter.1 hi).2).trans (ev _ (mem_filter.1 hj).2).symm
    rw [pos_off hxy.symm, pos_off hxy.symm] at h2
    have h3 := Nat.ModEq.add_right_cancel' _ h2
    simp only [pos, update_self] at h3
    have h4 := enc_inj (P:=P) (q:=q) (o:=o) (β:=P.cl x) (s:=P.cc) h3
    rwa [hx] at h4
  · have h2 := ev _ hj
    rw [pos_off hxy.symm] at h2
    simp only [pos, update_self] at h2
    refine ⟨j.val % P.l o, Nat.mod_lt _ (P.l0 o), ?_⟩
    have h3 : P.enc o (P.cl x) j.val % P.K = P.bs o + j.val % P.l o := by
      unfold enc; rw [if_pos hx, hx]; exact (encL_mod (P.l0 o) (by omega)).1
    have h4 : P.enc o (P.cl y) (X y).val % P.K = (X y).val % P.K := by
      unfold enc; rw [if_neg hy]; exact (encR_mod hK).1
    have h5 : P.K ∣ P.W q := ⟨P.cc*(P.K*q), by unfold W; ring⟩
    rw [← h2, Nat.mod_mod_of_dvd _ h5, Nat.add_mod (P.enc o (P.cl x) j.val), h3, h4, Nat.add_mod,
      Nat.mod_eq_of_lt (show P.bs o + j.val % P.l o < P.K by have := Nat.mod_lt j.val (P.l0 o); omega)]

/-- **Nearly all residues.** -/
theorem cyc (P : Shape V) {ε : ℝ} (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ hq : 0 < q,
    ∃ M : Finset (Bool × (V → Fin (P.N q))), (∀ p ∈ M, Injective (P.tok hq p.1 p.2)) ∧
      (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → ∀ a a', P.tok hq p.1 p.2 a ≠ P.tok hq p'.1 p'.2 a') ∧
      P.W q ≤ P.Ed.card*M.card + ε*P.W q := by
  have hE : (0:ℝ) < P.Ed.card := by exact_mod_cast P.e0
  have hK : (0:ℝ) < P.K := by exact_mod_cast P.K0
  have hc : (0:ℝ) < P.cc := by exact_mod_cast P.cc0
  obtain ⟨N₀, hN₀, main⟩ := pattern (k:=2+Fintype.card P.At) (by omega) (R:=P.cc*P.K/(2*P.Ed.card)) (ε:=2*ε)
    (by positivity) (by positivity)
  obtain ⟨q₀, hq₀⟩ := exists_nat_ge (N₀*(2*P.Ed.card))
  refine ⟨q₀, fun q hqq hq => ?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hW : (P.W q : ℝ) = P.cc*(P.K*(P.K*q)) := by unfold W; push_cast; ring
  have hWq : (q:ℝ) ≤ P.W q := by
    have : q ≤ P.W q := by
      unfold W
      calc q = 1*(1*(1*q)) := by ring
        _ ≤ _ := Nat.mul_le_mul P.cc0 (Nat.mul_le_mul P.K0 (Nat.mul_le_mul P.K0 le_rfl))
    exact_mod_cast this
  haveI : Nonempty P.At := by obtain ⟨e, he⟩ := P.ne; exact ⟨.inr ⟨e, he⟩⟩
  have e1 : N₀ ≤ P.W q/(2*P.Ed.card) := by
    rw [le_div_iff₀ (by positivity)]
    have : (q₀:ℝ) ≤ q := by exact_mod_cast hqq
    linarith only [this, hq₀, hWq]
  have hload : ∀ t : P.Tk q, ∑ o : Bool, ∑ a, (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
      (fun X => P.tok hq o X a = t) ≤ 1 := by
    intro t
    have hn : (0:ℝ) ≤ P.W q/(2*P.Ed.card) := by positivity
    rcases t with ⟨s, β, r⟩ | t
    · have h4 (o : Bool) : ∑ a, (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
          (fun X => P.tok hq o X a = .inl (s, β, r)) ≤ if decide (β = o) = s then 1 else 0 := by
        rw [Fintype.sum_sum_type]
        have h5 : ∑ e : {e // e ∈ P.Ed}, (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
            (fun X => P.tok hq o X (.inr e) = .inl (s, β, r)) = 0 := sum_eq_zero fun e _ =>
          mul_eq_zero_of_right _ (prob_zero _ fun X h => by simp [tok] at h)
        rw [h5, add_zero]
        split
        next hs =>
          have h6 (v : V) : (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
              (fun X => P.tok hq o X (.inl v) = .inl (s, β, r)) ≤ if P.cl v = β then 1/(P.cnt β:ℝ) else 0 := by
            split
            next hv =>
              refine (mul_le_mul_of_nonneg_left (prob_label hq o v _) hn).trans (le_of_eq ?_)
              rw [hv, hW]
              have g1 : (P.cnt β : ℝ) ≠ 0 := by exact_mod_cast (P.cnt0 β).ne'
              have g2 : (P.c true : ℝ) ≠ 0 := by exact_mod_cast (P.cpos _).ne'
              have g3 : (P.c false : ℝ) ≠ 0 := by exact_mod_cast (P.cpos _).ne'
              have g4 : (P.K : ℝ) = 8*P.Ed.card*(P.c true*P.c false) := by unfold K; push_cast; ring
              unfold l
              cases β <;> simp only [Bool.not_true, Bool.not_false] <;> push_cast <;> field_simp <;> rw [g4] <;> ring
            next hv =>
              refine le_of_eq (mul_eq_zero_of_right _ (prob_zero _ fun X h => hv ?_))
              simp only [tok, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h
              exact h.2.1
          refine (sum_le_sum fun v _ => h6 v).trans (le_of_eq ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_one_div_cancel (by exact_mod_cast (P.cnt0 β).ne')
        next hs =>
          refine le_of_eq (sum_eq_zero fun v _ => mul_eq_zero_of_right _ (prob_zero _ fun X h => hs ?_))
          simp only [tok, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h
          rw [← h.2.1]; exact h.1
      refine (sum_le_sum fun o _ => h4 o).trans ?_
      rw [Fintype.sum_bool]
      cases β <;> cases s <;> norm_num
    · have h4 (o : Bool) : ∑ a, (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
          (fun X => P.tok hq o X a = .inr t) ≤ 1/2 := by
        rw [Fintype.sum_sum_type]
        have h5 : ∑ v : V, (P.W q:ℝ)/(2*P.Ed.card)*prob (offs V (P.N q) (N0 hq))
            (fun X => P.tok hq o X (.inl v) = .inr t) = 0 := sum_eq_zero fun e _ =>
          mul_eq_zero_of_right _ (prob_zero _ fun X h => by simp [tok] at h)
        rw [h5, zero_add]
        refine (sum_le_card_nsmul _ _ _ fun e _ => mul_le_mul_of_nonneg_left (prob_len hq o e (.inr t)) hn).trans
          (le_of_eq ?_)
        have g1 : (P.W q : ℝ) ≠ 0 := by exact_mod_cast (W0 hq).ne'
        rw [nsmul_eq_mul, card_univ, Fintype.card_coe]
        field_simp; ring
      refine (sum_le_sum fun o _ => h4 o).trans ?_
      rw [Fintype.sum_bool]; norm_num
  obtain ⟨M, h1, h2, h3⟩ := main Bool V P.At (P.Tk q) (P.N q) (N0 hq) (P.tok hq) P.sup _ (P.W q/(2*P.Ed.card))
    (isLocal hq) (by rw [Fintype.card_bool]; omega) (by omega) e1 (by
      have hN : (P.N q : ℝ) ≠ 0 := by exact_mod_cast (N0 hq).ne'
      rw [Nat.cast_div_charZero dvd_K, hW]
      push_cast
      refine le_of_eq ?_
      field_simp; ring) hload
  refine ⟨M, h1, h2, ?_⟩
  rw [Fintype.card_bool] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hE.le
  have h5 : (P.Ed.card:ℝ)*(((2:ℕ):ℝ)*(P.W q/(2*P.Ed.card)) - 2*ε*(P.W q/(2*P.Ed.card))) = P.W q - ε*P.W q := by
    push_cast; field_simp; ring
  linarith only [h4, h5]

end Shape
end LargeTrees.Start

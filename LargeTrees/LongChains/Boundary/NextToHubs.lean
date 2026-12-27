import LargeTrees.LongChains.Contacts.BundleSides
import LargeTrees.LongChains.Hubs.MainRowFamily

/-!
# Class 4: boundary families next to hubs

`sbFamX`: the rows of a bundle with fixed sides (`SBun`) as a family, for any trials. **`far_sup`**: boundary slots near the ends, and the slots tied to them, see no usable bundle (`FarS`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour LargeTrees.Completion
open scoped Classical

/-- **Slots near the ends see no usable bundle** and have no coin. -/
theorem far_sup {H I σ Ic σc u b T Kh c : ℕ} {eHub : Fin Kh → ℤ} {tg cz : Fin H → Option (Fin H)} (hI : I + 2*σ = H) (hIc : Ic + 2*σc = H) (hσ : σ ≤ σc) (hH' : 20*(u*b) + 2*T = H)
    (htg : ∀ d z, tg d = some z → ∃ t, z.1 = σc + (Ic-1-t) ∧ (t < Ic ∧ d.1 + t < I) ∧ I-1-d ≤ 2*t) (tgc : ∀ d z, tg d = some z → 16*(u*b) < d.1) (czT : ∀ y b', cz y = some b' → T ≤ y.1 ∧ y.1 < T + 20*(u*b)) (hT : T ≤ 16*(u*b)) (c0 : 1 < c) (hc : 2*σc + 2*c ≤ T) {z : Fin 4 × Fin H}
    (hz : if z.1 = 3 then z.2.1 < I ∧ I-1-z.2 ≤ c else z.1 = 0 ∧ (z.2.1 < σc + c ∨ H ≤ z.2.1 + σc + c)) : FarS eHub (okB u b T eHub) tg (ZnG tg) cz z := by
  have win {p : Fin Kh × Fin H} (h : okB u b T eHub p.1 p.2) {x x' : Fin H} (h1 : p ∈ hubLoc eHub ((0 : Fin 4), x)) (h2 : x ∈ cl3 x') : T ≤ x'.1 ∧ x'.1 + T ≤ H := by
    have h3 := mem_cl3.1 (hubLoc0 h1); have h4 := mem_cl3.1 h2; have h5 := h.1.1; have := x.2; have := x'.2; have := p.2.2; omega
  have dst {p : Fin Kh × Fin H} (h : okB u b T eHub p.1 p.2) {d : Fin H} (h1 : p ∈ hubLoc eHub ((3 : Fin 4), d)) : d.1 + T + 4 < H := by
    have h3 := hubLoc3 h1; have h5 := h.2.2; omega
  obtain ⟨k, x⟩ := z
  have cs : ∀ y, CtS tg (ZnG tg) (k, x) y → y.1 < σc + c ∨ H ≤ y.1 + σc + c + 1 := by
    rintro y (⟨h, -⟩ | ⟨h, h'⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [if_neg (show ¬ (0 : Fin 4) = 3 by decide)] at hz; dsimp only at hz; omega
    · dsimp only at h h'; subst h
      rw [if_pos rfl] at hz; dsimp only at hz
      obtain ⟨t, h1, h2, h3⟩ := htg _ _ h'; omega
  refine ⟨fun p hs hp => ?_, fun y hy => ?_⟩
  · rcases hs with h | ⟨y, hy, -, ⟨x', hx', h⟩ | ⟨d, hd, h⟩⟩
    · by_cases h3 : k = 3
      · subst h3; have := dst hp h; rw [if_pos rfl] at hz; dsimp only at hz; omega
      · rw [if_neg h3] at hz; obtain ⟨h0, h6⟩ := hz; dsimp only at h0 h6; subst h0
        have := win hp h (cl3_self x); omega
    · have := win hp h hx'; have := cs y hy; omega
    · have h1 := dst hp h; have h2 := cs y hy; obtain ⟨t, h4, h5, h6⟩ := htg _ _ hd; have h7 := tgc _ _ hd; omega
  · refine by_contra fun h => ?_
    obtain ⟨b', hb⟩ := Option.ne_none_iff_exists'.1 h
    have := czT _ _ hb; have := cs y hy; omega

/-- Slots near the two ends of the interval `[σ, σ+I)`, and lengths just below `I`. -/
theorem slot_ends {H : ℕ} (σ I M : ℕ) : ((univ : Finset (Fin 4 × Fin H)).filter fun z => if z.1 = 3 then z.2.1 < I ∧ I-1-z.2 < M else (σ ≤ z.2.1 ∧ z.2.1-σ < I) ∧ (z.2.1-σ < M ∨ I-1-(z.2.1-σ) < M)).card ≤ 8*M := by
  have key (a e : ℕ) (S : Finset (Fin H)) (h : ∀ x ∈ S, x.1 ∈ Ico a (a+M) ∪ Ico (e-M) e) : S.card ≤ 2*M := by
    rw [← card_map Fin.valEmbedding]
    refine (card_le_card (t := Ico a (a+M) ∪ Ico (e-M) e) fun x hx => ?_).trans ((card_union_le _ _).trans (by rw [Nat.card_Ico, Nat.card_Ico]; omega))
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; exact h y hy
  have e4 : ∀ c : ℕ, c = 4 → c*(2*M) ≤ 8*M := fun c h => by subst h; omega
  refine (card_le_card (t := (univ : Finset (Fin 4)).biUnion fun k => ((univ : Finset (Fin H)).filter fun x : Fin H => if k = 3 then x.1 < I ∧ I-1-x.1 < M else (σ ≤ x.1 ∧ x.1-σ < I) ∧ (x.1-σ < M ∨ I-1-(x.1-σ) < M)).image (Prod.mk k)) fun z hz =>
    mem_biUnion.2 ⟨z.1, mem_univ _, mem_image.2 ⟨z.2, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩, rfl⟩⟩).trans ((card_biUnion_le_card_mul _ _ (2*M) fun k _ => card_image_le.trans ?_).trans (e4 _ rfl))
  by_cases hk : k = 3
  · refine key 0 I _ fun x hx => ?_
    have h := (mem_filter.1 hx).2; rw [if_pos hk] at h
    rw [mem_union, mem_Ico, mem_Ico]; omega
  · refine key σ (σ+I) _ fun x hx => ?_
    have h := (mem_filter.1 hx).2; rw [if_neg hk] at h
    rw [mem_union, mem_Ico, mem_Ico]; omega

section law
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
variable {B : SBun J E} {U A I σ H : ℕ} {Q : ℕ → ℕ} {η : ℕ → ℝ}
variable (B) (ok : B.Ok A) (hI0 : 0 < I) (hI : I + 2*σ = H) (h0 : 0 < H) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j)
variable {B}

def sbFamX (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) (j : ℕ) (hH : 0 < n j → 6*(A*(2^j*U)) + 1 < I) {Ix Ω : Type} [Fintype Ix] [DecidableEq Ix] [Fintype Ω] {P : Ix → Law Ω}
    (av : Fin 4 × Fin H → (Ix → Ω) → Prop) (tx : Fin 4 × Fin H → Finset Ix) (px : Fin 4 × Fin H → ℝ) {N r : ℕ} (dep : ∀ z, 0 < B.load U Q (eta U n) I σ j z → Depends (tx z) fun ω => ch (av z ω)) (mn : ∀ z, mean (product P) (fun ω => ch (av z ω)) = px z)
    (txc : ∀ z, 0 < B.load U Q (eta U n) I σ j z → (tx z).card ≤ r) (few : ∀ t, ((univ.filter fun z => 0 < B.load U Q (eta U n) I σ j z).filter fun z => t ∈ tx z).card ≤ r) {c p₀ : ℝ} (cl : Fin N) (W : Fin N → Fin 4 × Fin H → Prop)
    (hA : 1 ≤ A) (hn : n j ≤ r*(2^j*U)) (hr : 64*A ≤ r) (hr' : Fintype.card J + Fintype.card E ≤ r) (hc : 1 ≤ c) (hcQ : ((2^j*U : ℕ):ℝ) ≤ c*Q j)
    (cap : ∀ z, 0 < B.load U Q (eta U n) I σ j z → B.load U Q (eta U n) I σ j z ≤ px z ∧ p₀ ≤ px z ∧ px z ≤ 1) : Fam P H N r c p₀ ((2^j*U : ℕ) : ℝ) :=
  rowFamX (univ.filter fun z => 0 < B.load U Q (eta U n) I σ j z) av tx px (Fin (n j)) (fun _ => B.toRow) one_pos (fun _ => sbS B ok hI0 hI hU hQ0 j) (dumY h0) (fun _ => cl) W
    (by rw [Fintype.card_fin]; exact_mod_cast hn)
    (by
      have hU' : 1 ≤ A*(2^j*U) := Nat.mul_pos hA (Nat.mul_pos (pow_pos two_pos _) hU)
      refine le_trans (Nat.cast_le.2 ((card_le_card fun z hz => ?_).trans (slot_ends σ I (6*(A*(2^j*U)) + 1)))) (?_ : ((8*(6*(A*(2^j*U)) + 1) : ℕ) : ℝ) ≤ _)
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h := SBun.load_near ok hQ (mem_filter.1 hz).2.ne'
        split_ifs at h ⊢ with h1
        · omega
        · obtain ⟨-, h2, i, h4⟩ := h
          split_ifs at h4 <;> omega
      · have h2 : 8*(6*(A*(2^j*U)) + 1) ≤ r*(2^j*U) := by
          calc 8*(6*(A*(2^j*U)) + 1) ≤ 64*(A*(2^j*U)) := by omega
            _ = (64*A)*(2^j*U) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hr
        exact_mod_cast h2)
    (by rw [Fintype.card_eq_zero (α := Empty), zero_mul, add_zero]; exact hr')
    (fun z hz => (cap z (mem_filter.1 hz).2).2.1) (fun z hz => (cap z (mem_filter.1 hz).2).2.2) (fun z hz => dep z (mem_filter.1 hz).2) (fun z _ => mn z) (fun z hz => txc z (mem_filter.1 hz).2) few
    (fun _ e i i' σ τ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1]; exact ok.ne e)
    (fun _ e e' i i' σ τ k k' σ' τ' hee h h' => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h); obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj h')
      rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h2).1, ← (Prod.mk.inj h3).1, ← (Prod.mk.inj h4).1]; exact ok.inj e e' hee)
    (fun ρ => by
      have hH' := hH ρ.pos
      have f := (sb_fit ok hQ (j := j)).1
      have h1 := shp1_spread hI0 (hQ0 j) (fun i => (ok.a1 i).1) B.sd (T := Ico 1 (2*(2^j*U))) (W := fun t => wt U j t) (fun _ _ => wt_nn _ _ _) (tot_pos hU j) fun t ht i => (f t ht i).trans (by omega)
      have h1' : Spread 1 (1/(Q j : ℝ)) (sbS B ok hI0 hI hU hQ0 j) := h1.push (by positivity) (shf_inj hI)
      have h2 : Spread (1*1^Fintype.card Empty) (1/(Q j : ℝ)) (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) := h1'.glue (Spread.glues (fun s => s.elim) zero_le_one)
      refine h2.mono (by rw [one_pow, mul_one]; exact hc) ?_
      have q0 : (0:ℝ) < Q j := by exact_mod_cast hQ0 j
      rw [div_le_div_iff₀ q0 (pow_pos' hU j), one_mul]; exact hcQ)
    (fun ρ s => by
      have n0 : (0:ℝ) < n j := by exact_mod_cast ρ.pos
      have z0 : ∀ z ∉ univ.filter (fun z => 0 < B.load U Q (eta U n) I σ j z), pr (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos s).slot ω = some z) = 0 := fun z hz => by
        have h1 := sb_slot ok hI0 hI h0 hU hQ0 hQ n (hH ρ.pos) z
        have h2 : B.load U Q (eta U n) I σ j z ≤ 0 := not_lt.1 fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)
        have h3 : ∑ r, pr (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z) ≤ 0 := by
          exact not_lt.1 fun h4 => absurd (h1 ▸ h2) (not_le.2 (mul_pos n0 h4))
        exact le_antisymm ((single_le_sum (f := fun r => pr (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos r).slot ω = some z)) (fun r _ => pr_nn _) (mem_univ s)).trans h3) (pr_nn _)
      refine le_trans (pr_exists _ fun z ω => z ∉ univ.filter (fun z => 0 < B.load U Q (eta U n) I σ j z) ∧ (B.toRow.f one_pos s).slot ω = some z) ((sum_nonpos fun z _ => ?_).trans (by positivity))
      by_cases hz : z ∈ univ.filter (fun z => 0 < B.load U Q (eta U n) I σ j z)
      · refine le_of_eq (sum_eq_zero fun ω _ => ?_)
        exact (congrArg _ (ch_not fun h => h.1 hz)).trans (mul_zero _)
      · exact (pr_mono fun ω h => h.2).trans (z0 z hz).le)
    (fun z hz => by
      have hp := (mem_filter.1 hz).2
      by_cases h : 0 < n j
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sb_slot ok hI0 hI h0 hU hQ0 hQ n (hH h) z]; exact (cap z hp).1
      · haveI : IsEmpty (Fin (n j)) := ⟨fun ρ => h ρ.pos⟩
        rw [univ_eq_empty, sum_empty]; exact hp.le.trans (cap z hp).1)

theorem sbFamX_load (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) (j : ℕ) (hH : 0 < n j → 6*(A*(2^j*U)) + 1 < I) {Ix Ω : Type} [Fintype Ix] [DecidableEq Ix] [Fintype Ω] {P : Ix → Law Ω}
    (av : Fin 4 × Fin H → (Ix → Ω) → Prop) (tx : Fin 4 × Fin H → Finset Ix) (px : Fin 4 × Fin H → ℝ) {N r : ℕ} (dep : ∀ z, 0 < B.load U Q (eta U n) I σ j z → Depends (tx z) fun ω => ch (av z ω)) (mn : ∀ z, mean (product P) (fun ω => ch (av z ω)) = px z)
    (txc : ∀ z, 0 < B.load U Q (eta U n) I σ j z → (tx z).card ≤ r) (few : ∀ t, ((univ.filter fun z => 0 < B.load U Q (eta U n) I σ j z).filter fun z => t ∈ tx z).card ≤ r) {c p₀ : ℝ} (cl : Fin N) (W : Fin N → Fin 4 × Fin H → Prop)
    (hA : 1 ≤ A) (hn : n j ≤ r*(2^j*U)) (hr : 64*A ≤ r) (hr' : Fintype.card J + Fintype.card E ≤ r) (hc : 1 ≤ c) (hcQ : ((2^j*U : ℕ):ℝ) ≤ c*Q j)
    (cap : ∀ z, 0 < B.load U Q (eta U n) I σ j z → B.load U Q (eta U n) I σ j z ≤ px z ∧ p₀ ≤ px z ∧ px z ≤ 1) (z : Fin 4 × Fin H) :
    (sbFamX ok hI0 hI h0 hU hQ0 hQ n j hH av tx px dep mn txc few cl W hA hn hr hr' hc hcQ cap).load z = B.load U Q (eta U n) I σ j z := by
  show ∑ ρ : Fin (n j), ∑ s, pr (rowL (St := Empty) (sbS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos s).slot ω = some z) = _
  by_cases h : 0 < n j
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact sb_slot ok hI0 hI h0 hU hQ0 hQ n (hH h) z
  · have h1 : n j = 0 := by omega
    haveI : IsEmpty (Fin (n j)) := ⟨fun ρ => h ρ.pos⟩
    rw [univ_eq_empty, sum_empty, SBun.load_zero (by unfold eta; rw [h1]; simp)]
end law
end LargeTrees.LongChains

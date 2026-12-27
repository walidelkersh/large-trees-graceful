import LargeTrees.LongChains.Finish.ParityEnd
import LargeTrees.LongChains.Greedy.Order

/-!
# Classes 3/4: from the state after the repairs to all labels

**`lab_end`**: the packets outside `S` are labelled in the order: gadgets and hubs (root first), the leaf gadget `γ₀` (parity), the other packets, the holes.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

variable {V 𝓛 I Γ : Type} [Fintype V] [Fintype 𝓛] [Fintype I] [Fintype Γ] {H N : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {t : V} {rk : V → ℕ} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}

/-- Packet without a gadget that is not a hub. -/
def Pln (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (v : V) : Prop := (∀ γ, ctr γ ≠ v) ∧ (∀ γ σ, sd γ σ ≠ v) ∧ ¬ hub v

/-- **All remaining packets.** `S`: known packets; `S₃`: all packets except the inner packets of the holes; `γ₀`: leaf gadget. -/
theorem lab_end {S S₃ : Finset V} {q₁ : V → ℕ} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛} {γ₀ : Γ} {l₀ : 𝓛} {p₀ : V} {B nT : ℕ} (g : Completion.Draw H → Hue) {cut : ℕ} {XL XD : Finset ℕ} {c₁ ρ e : ℝ} (hH : 6 ≤ H) (hV : Fintype.card V = H)
    (fr : Frs H N a b t rk) (ga : Gads ctr sd) (hp : Part H a b S q₁) (us : Used a b S q₁ (Pl g) (Dl cut g) XL XD) (tS : t ∈ S)
    (cl : ∀ γ σ, sd γ σ ∈ S ↔ ctr γ ∈ S)
    (sid : ∀ γ σ l, (b l = sd γ σ → ∃ p, a l = .inr p ∧ Pln ctr sd hub p ∧ (p ∈ S → sd γ σ ∈ S)) ∧ (a l = .inr (sd γ σ) → Pln ctr sd hub (b l) ∧ (b l ∈ S → sd γ σ ∈ S)))
    (one : ∀ v, (Pln ctr sd hub v ∨ ∃ γ σ, sd γ σ = v) → ∃! l, a l = .inr v) (kid : ∀ v ∉ S, (univ.filter fun l => a l = .inr v ∧ b l ∈ S).card ≤ B) (hB : 1 ≤ B)
    (g₀ : ctr γ₀ ∉ S) (leaf : ∀ l, a l ≠ .inr (ctr γ₀)) (hl₀ : b l₀ = ctr γ₀ ∧ a l₀ = .inr p₀) (hp₀ : ¬ Pln ctr sd hub p₀ ∧ ∀ γ σ, sd γ σ ≠ p₀)
    (ho : Holes a b S₃ u ed) (sub : S ⊆ S₃) (inL : ∀ v, v ∉ S₃ → Pln ctr sd hub v) (hE0 : ∀ i, u i 0 ∈ S ∧ u i 7 ∈ S) (hE : ∀ i, ∀ x : Fin H, q₁ (u i 0) = x.val ∨ q₁ (u i 7) = x.val → x ∈ initE g)
    (L1 : ∀ C : Finset ℤ, C.card ≤ B+1 → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => x ∈ Pl g ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (L3 : ∀ C : Finset ℤ, C.card ≤ B+1 → (∀ c ∈ C, -(N:ℤ) ≤ c ∧ c ≤ H + N) →
      c₁*H ≤ ((range H).filter fun x => (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ (∀ c ∈ C, (c - x).natAbs ∈ Dl cut g) ∧ ∀ c ∈ C, ∀ c' ∈ C, (c - x).natAbs = (c' - x).natAbs → c = c').card)
    (Lp : ∀ c < H, ∀ ε < 2, c₁*H ≤ ((range H).filter fun x : ℕ => x % 2 = ε ∧ (10*x ≤ 4*H ∧ 3*H ≤ 10*x) ∧ (x ∈ Pl g ∧ H - x ∈ Pl g ∧ H - 1 - x ∈ Pl g) ∧ ((c:ℤ) - x).natAbs ∈ Dl cut g).card)
    (hT : (S₃ \ S).card + XD.card ≤ nT)
    (big : (((2*(B+1)+3)*((2*(B+1)+3)*(3*nT)) + (3*(3*(3*nT+1) + XL.card) + 2*(B+1+1)*((B+1+1)*(3*nT+1))) : ℕ) : ℝ) < c₁*H)
    (good : CompletionGood ρ g) (long : ∀ d, cut < d → d < H → ∃ l, Ins a b S l ∧ llen a b q₁ l = d) (hcut : 5*cut ≤ 4*H)
    (n1 : ((initE g).card : ℝ) ≤ 2*Fintype.card I + e) (n2 : (6*Fintype.card I : ℝ) ≤ (initP g).card + e) (n3 : (7*Fintype.card I : ℝ) ≤ (initD g).card + e)
    (n4 : ((3*(3*nT+1) + XL.card : ℕ) : ℝ) ≤ e) (n5 : (((B+1)*(3*nT) + 1 + (4*H/5 - cut) : ℕ) : ℝ) ≤ e) (he : 3*e ≤ ρ*H) :
    ∃ q, Full H a b q ∧ (∀ v ∈ S, q v = q₁ v) ∧ ∀ γ, ctr γ ∉ S → q (sd γ false) + q (ctr γ) = H ∧ q (sd γ true) + q (ctr γ) + 1 = H := by
  have Lc : ∀ {γ}, ¬ Pln ctr sd hub (ctr γ) := fun h => h.1 _ rfl
  have Ls : ∀ {γ σ}, ¬ Pln ctr sd hub (sd γ σ) := fun h => h.2.1 _ _ rfl
  have sS {γ σ} (h : ctr γ ∉ S) : sd γ σ ∉ S := fun h1 => h ((cl γ σ).1 h1)
  obtain ⟨F, hF⟩ : ∃ F : Finset (V ⊕ (V × V × V)), F = (univ.filter fun γ => ctr γ ∉ S ∧ γ ≠ γ₀).image (fun γ => .inr (ctr γ, sd γ false, sd γ true)) ∪ (univ.filter fun v => v ∉ S ∧ hub v ∧ (∀ γ, ctr γ ≠ v) ∧ ∀ γ σ, sd γ σ ≠ v).image .inl := ⟨_, rfl⟩
  have mF {k} : k ∈ F ↔ (∃ γ, (ctr γ ∉ S ∧ γ ≠ γ₀) ∧ .inr (ctr γ, sd γ false, sd γ true) = k) ∨ ∃ v, (v ∉ S ∧ hub v ∧ (∀ γ, ctr γ ≠ v) ∧ ∀ γ σ, sd γ σ ≠ v) ∧ .inl v = k := by
    rw [hF, mem_union, mem_image, mem_image]; simp only [mem_filter, mem_univ, true_and]
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (V ⊕ (V × V × V)), F' = (univ.filter fun v => v ∈ S₃ ∧ v ∉ S ∧ Pln ctr sd hub v).image .inl := ⟨_, rfl⟩
  have mF' {k} : k ∈ F' ↔ ∃ v, (v ∈ S₃ ∧ v ∉ S ∧ Pln ctr sd hub v) ∧ .inl v = k := by rw [hF', mem_image]; simp only [mem_filter, mem_univ, true_and]
  have mI {γ v} : v ∈ itS (.inr (ctr γ, sd γ false, sd γ true)) ↔ v = ctr γ ∨ ∃ σ, v = sd γ σ := by
    show v ∈ ({ctr γ, sd γ false, sd γ true} : Finset V) ↔ _
    rw [mem_insert, mem_insert, mem_singleton]
    exact or_congr Iff.rfl ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, fun ⟨σ, h⟩ => by cases σ; exacts [.inl h, .inr h]⟩
  have mJ {v w : V} : v ∈ itS (.inl w : V ⊕ (V × V × V)) ↔ v = w := mem_singleton
  have LF {v : V} (hv : Pln ctr sd hub v) : ∀ k ∈ F, v ∉ itS k := fun k hk h => by
    rcases mF.1 hk with ⟨γ, -, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases mI.1 h with rfl | ⟨σ, rfl⟩
      · exact Lc hv
      · exact Ls hv
    · rw [mJ.1 h] at hv; exact hv.2.2 hw.2.1
  -- gadgets and hubs
  obtain ⟨kd, its, e₁, m₁⟩ := fr.items (S := S) F (B := B) (fun k hk => disjoint_left.2 fun v hv => by
      rcases mF.1 hk with ⟨γ, h1, rfl⟩ | ⟨w, hw, rfl⟩
      · rcases mI.1 hv with rfl | ⟨σ, rfl⟩
        · exact h1.1
        · exact sS h1.1
      · rw [mJ.1 hv]; exact hw.1)
    (fun k hk k' hk' hne => disjoint_left.2 fun v hv hv' => hne (by
      rcases mF.1 hk with ⟨γ, h1, rfl⟩ | ⟨w, hw, rfl⟩ <;> rcases mF.1 hk' with ⟨γ', h1', rfl⟩ | ⟨w', hw', rfl⟩
      · have : γ = γ' := by
          rcases mI.1 hv with rfl | ⟨σ, rfl⟩ <;> rcases mI.1 hv' with h | ⟨σ', h⟩
          · exact ga.inj h
          · exact absurd h (ga.cs _ _ _)
          · exact absurd h.symm (ga.cs _ _ _)
          · exact (ga.sinj _ _ _ _ h).1
        rw [this]
      · rw [mJ.1 hv'] at hv
        rcases mI.1 hv with h | ⟨σ, h⟩
        · exact absurd h.symm (hw'.2.2.1 _)
        · exact absurd h.symm (hw'.2.2.2 _ _)
      · rw [mJ.1 hv] at hv'
        rcases mI.1 hv' with h | ⟨σ, h⟩
        · exact absurd h.symm (hw.2.2.1 _)
        · exact absurd h.symm (hw.2.2.2 _ _)
      · rw [← mJ.1 hv, ← mJ.1 hv']))
    (fun c s s' h => by
      rcases mF.1 h with ⟨γ, -, h⟩ | ⟨w, -, h⟩
      · obtain ⟨h1, h⟩ := Prod.mk.inj (Sum.inr.inj h); obtain ⟨h2, h3⟩ := Prod.mk.inj h
        subst h1 h2 h3
        exact ⟨ga.cs _ _ _, ga.cs _ _ _, fun h => absurd (ga.sinj _ _ _ _ h).2 (by decide)⟩
      · cases h)
    (fun k hk v hv hne l => by
      rcases mF.1 hk with ⟨γ, h1, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨σ, rfl⟩ := (mI.1 hv).resolve_left hne
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨p, h2, h3, h4⟩ := (sid γ σ l).1 h
          exact ⟨p, h2, fun h5 => sS h1.1 (h4 h5), LF h3⟩
        · obtain ⟨h3, h4⟩ := (sid γ σ l).2 h
          exact ⟨fun h5 => sS h1.1 (h4 h5), LF h3⟩
      · exact absurd (mJ.1 hv) hne)
    (fun k hk => by
      rcases mF.1 hk with ⟨γ, h1, rfl⟩ | ⟨w, hw, rfl⟩
      · exact kid _ h1.1
      · exact kid _ hw.1)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = S ∪ F.biUnion itS := ⟨_, rfl⟩
  have m1 {v} : v ∈ S₁ ↔ v ∈ S ∨ (∃ γ, (ctr γ ∉ S ∧ γ ≠ γ₀) ∧ (v = ctr γ ∨ ∃ σ, v = sd γ σ)) ∨ (v ∉ S ∧ hub v ∧ (∀ γ, ctr γ ≠ v) ∧ ∀ γ σ, sd γ σ ≠ v) := by
    rw [hS₁, mem_union, mem_biUnion]
    refine or_congr Iff.rfl ⟨fun ⟨k, hk, hv⟩ => ?_, fun h => ?_⟩
    · rcases mF.1 hk with ⟨γ, h1, rfl⟩ | ⟨w, hw, rfl⟩
      · exact .inl ⟨γ, h1, mI.1 hv⟩
      · rw [mJ.1 hv]; exact .inr hw
    · rcases h with ⟨γ, h1, h2⟩ | h
      · exact ⟨_, mF.2 (.inl ⟨γ, h1, rfl⟩), mI.2 h2⟩
      · exact ⟨_, mF.2 (.inr ⟨v, h, rfl⟩), mJ.2 rfl⟩
  have c₁' : ctr γ₀ ∉ S₁ := fun h => by
    rcases m1.1 h with h | ⟨γ, h1, h | ⟨σ, h⟩⟩ | h
    · exact g₀ h
    · exact h1.2 (ga.inj h).symm
    · exact ga.cs _ _ _ h
    · exact h.2.2.1 _ rfl
  have s₁' (σ) : sd γ₀ σ ∉ S₁ := fun h => by
    rcases m1.1 h with h | ⟨γ, h1, h | ⟨σ, h⟩⟩ | h
    · exact sS g₀ h
    · exact ga.cs _ _ _ h.symm
    · exact h1.2 (ga.sinj _ _ _ _ h).1.symm
    · exact h.2.2.2 _ _ rfl
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = S₁ ∪ {ctr γ₀, sd γ₀ false, sd γ₀ true} := ⟨_, rfl⟩
  have m2 {v} : v ∈ S₂ ↔ v ∈ S₁ ∨ v = ctr γ₀ ∨ ∃ σ, v = sd γ₀ σ := by rw [hS₂, mem_union]; exact or_congr Iff.rfl mI
  have L2 {v} (hv : Pln ctr sd hub v) (hv' : v ∉ S) : v ∉ S₂ := fun h => by
    rcases m2.1 h with h | rfl | ⟨σ, rfl⟩
    · rcases m1.1 h with h | ⟨γ, h1, rfl | ⟨σ, rfl⟩⟩ | h
      · exact hv' h
      · exact Lc hv
      · exact Ls hv
      · exact hv.2.2 h.2.1
    · exact Lc hv
    · exact Ls hv
  have nL {v} (hv : v ∉ S) (hv' : ¬ Pln ctr sd hub v) : v ∈ S₂ := by
    by_cases h1 : ∃ γ, ctr γ = v
    · obtain ⟨γ, rfl⟩ := h1
      by_cases h2 : γ = γ₀
      · rw [h2]; exact m2.2 (.inr (.inl rfl))
      · exact m2.2 (.inl (m1.2 (.inr (.inl ⟨γ, ⟨hv, h2⟩, .inl rfl⟩))))
    by_cases h2 : ∃ γ σ, sd γ σ = v
    · obtain ⟨γ, σ, rfl⟩ := h2
      by_cases h2 : γ = γ₀
      · rw [h2]; exact m2.2 (.inr (.inr ⟨σ, rfl⟩))
      · exact m2.2 (.inl (m1.2 (.inr (.inl ⟨γ, ⟨fun h => hv ((cl γ σ).2 h), h2⟩, .inr ⟨σ, rfl⟩⟩))))
    push_neg at h1 h2
    refine m2.2 (.inl (m1.2 (.inr (.inr ⟨hv, ?_, h1, h2⟩))))
    exact Classical.byContradiction fun h3 => hv' ⟨h1, h2, h3⟩
  -- the other packets
  obtain ⟨kd', its', e₃, m₃⟩ := fr.items (S := S₂) F' (B := B) (fun k hk => disjoint_left.2 fun v hv => by
      obtain ⟨w, hw, rfl⟩ := mF'.1 hk; rw [mJ.1 hv]; exact L2 hw.2.2 hw.2.1)
    (fun k hk k' hk' hne => disjoint_left.2 fun v hv hv' => hne (by
      obtain ⟨w, hw, rfl⟩ := mF'.1 hk; obtain ⟨w', hw', rfl⟩ := mF'.1 hk'; rw [← mJ.1 hv, ← mJ.1 hv']))
    (fun c s s' h => by obtain ⟨w, -, h⟩ := mF'.1 h; cases h)
    (fun k hk v hv hne l => by obtain ⟨w, hw, rfl⟩ := mF'.1 hk; exact absurd (mJ.1 hv) hne)
    (fun k hk => by
      obtain ⟨w, hw, rfl⟩ := mF'.1 hk
      obtain ⟨l, -, h2⟩ := one w (.inl hw.2.2)
      refine le_trans (card_le_one.2 fun x hx x' hx' => ?_) hB
      exact (h2 x (mem_filter.1 hx).2.1).trans (h2 x' (mem_filter.1 hx').2.1).symm)
  have e₃' : S₃ = S₂ ∪ F'.biUnion itS := by
    ext v
    rw [mem_union, mem_biUnion]
    constructor
    · intro hv
      by_cases h1 : v ∈ S
      · exact .inl (m2.2 (.inl (m1.2 (.inl h1))))
      by_cases h2 : Pln ctr sd hub v
      · exact .inr ⟨_, mF'.2 ⟨v, ⟨hv, h1, h2⟩, rfl⟩, mJ.2 rfl⟩
      · exact .inl (nL h1 h2)
    · rintro (h | ⟨k, hk, hv⟩)
      · refine Classical.byContradiction fun h1 => ?_
        exact L2 (inL v h1) (fun h2 => h1 (sub h2)) h
      · obtain ⟨w, hw, rfl⟩ := mF'.1 hk; rw [mJ.1 hv]; exact hw.1
  -- links at the packets outside `S`
  have in3 {v} (hv : v ∈ S₃) (hv' : v ∉ S) {l} (hl : b l = v ∨ a l = .inr v) : Ins a b S₃ l := by
    refine Classical.byContradiction fun h => ?_
    obtain ⟨⟨i, j⟩, -, rfl⟩ := ho.links.surjOn h
    have h1 : ∃ k : Fin 8, u i k = v := by
      rcases ho.ends i j with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hl with hl | hl
      · exact ⟨_, g2.symm.trans hl⟩
      · exact ⟨_, Sum.inr.inj (g1.symm.trans hl)⟩
      · exact ⟨_, g2.symm.trans hl⟩
      · exact ⟨_, Sum.inr.inj (g1.symm.trans hl)⟩
    obtain ⟨k, rfl⟩ := h1
    revert hv hv'
    refine Fin.cases (fun _ h => h (hE0 i).1) (fun k => ?_) k
    refine Fin.lastCases (fun _ h => h (hE0 i).2) (fun k hv _ => ?_) k
    exact ho.inner.mapsTo (Set.mem_univ (i, k)) (by show u i k.succ.castSucc ∈ S₃; rw [← Fin.succ_castSucc]; exact hv)
  have upl {v} (hv : v ∈ S₃) (hv' : v ∉ S) : (univ.filter fun l => Ins a b S₃ l ∧ b l = v).card = 1 := by
    obtain ⟨l, hl⟩ := (fr.up v).1 fun h => hv' (h ▸ tS)
    rw [card_eq_one]
    refine ⟨l, ext fun l' => ?_⟩
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => fr.inj (h.2.2.trans hl.symm), fun h => h ▸ ⟨mem_univ _, in3 hv hv' (.inl hl), hl⟩⟩
  have dv : ∀ v ∈ S₃, v ∉ S₁ → v ≠ ctr γ₀ → dgS a b S₃ v % 2 = 0 := fun v hv h1 h2 => by
    have hv' : v ∉ S := fun h => h1 (m1.2 (.inl h))
    have h3 : Pln ctr sd hub v ∨ ∃ γ σ, sd γ σ = v := by
      by_cases h : Pln ctr sd hub v
      · exact .inl h
      · rcases m2.1 (nL hv' h) with h | h | ⟨σ, h⟩
        · exact absurd h h1
        · exact absurd h h2
        · exact .inr ⟨_, σ, h.symm⟩
    obtain ⟨l, h4, h5⟩ := one v h3
    have h6 : (univ.filter fun l => Ins a b S₃ l ∧ a l = .inr v).card = 1 := by
      rw [card_eq_one]
      refine ⟨l, ext fun l' => ?_⟩
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => h5 l' h.2.2, fun h => h ▸ ⟨mem_univ _, in3 hv hv' (.inr h4), h4⟩⟩
    unfold dgS; rw [h6, upl hv hv']
  have c3 : ctr γ₀ ∈ S₃ := by rw [e₃']; exact mem_union_left _ (m2.2 (.inr (.inl rfl)))
  have dc : dgS a b S₃ (ctr γ₀) % 2 = 1 := by
    unfold dgS; rw [upl c3 g₀, card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ h => leaf l h.2)]
  have p1 : p₀ ∈ S₁ := by
    by_cases h : p₀ ∈ S
    · exact m1.2 (.inl h)
    · rcases m2.1 (nL h hp₀.1) with h | h | ⟨σ, h⟩
      · exact h
      · exact absurd (h ▸ hl₀.2) (leaf l₀)
      · exact absurd h.symm (hp₀.2 _ _)
  have hwl : ∀ l, Ins a b S₂ l → Ins a b S₁ l ∨ l = l₀ := fun l ⟨h1, h2⟩ => by
    by_cases h3 : b l = ctr γ₀
    · exact .inr (fr.inj (h3.trans hl₀.1.symm))
    refine .inl ⟨fun v hv => ?_, ?_⟩
    · rcases m2.1 (h1 v hv) with h | rfl | ⟨σ, rfl⟩
      · exact h
      · exact absurd hv (leaf l)
      · obtain ⟨h4, h5⟩ := (sid _ _ l).2 hv
        exact absurd h2 (L2 h4 fun h => sS g₀ (h5 h))
    · rcases m2.1 h2 with h | h | ⟨σ, h⟩
      · exact h
      · exact absurd h h3
      · obtain ⟨p, h4, h5, h6⟩ := (sid _ _ l).1 h
        exact absurd (h1 p h4) (L2 h5 fun h => sS g₀ (h6 h))
  -- numbers
  have N₀ : F.card + 2*XD.card ≤ 2*nT := by
    have h1 : (univ.filter fun γ => ctr γ ∉ S ∧ γ ≠ γ₀).card ≤ (S₃ \ S).card := card_le_card_of_injOn ctr (fun γ hγ => by
      have := (mem_filter.1 (mem_coe.1 hγ)).2.1; exact mem_coe.2 (mem_sdiff.2 ⟨Classical.byContradiction fun h => Lc (inL _ h), this⟩)) fun _ _ _ _ h => ga.inj h
    have h2 : (univ.filter fun v => v ∉ S ∧ hub v ∧ (∀ γ, ctr γ ≠ v) ∧ ∀ γ σ, sd γ σ ≠ v).card ≤ (S₃ \ S).card := card_le_card fun v hv => mem_sdiff.2 ⟨Classical.byContradiction fun h => (inL v h).2.2 (mem_filter.1 hv).2.2.1, (mem_filter.1 hv).2.1⟩
    rw [hF]
    exact (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h1) (card_image_le.trans h2))) _).trans (by omega)
  have N₁ : F'.card + XD.card ≤ nT := by
    rw [hF']
    exact (Nat.add_le_add_right (card_image_le.trans (card_le_card fun v hv => mem_sdiff.2 ⟨(mem_filter.1 hv).2.1, (mem_filter.1 hv).2.2.1⟩)) _).trans hT
  have M3 : F.card + F'.card + 3*XD.card ≤ 3*nT := by omega
  have M3' : F.card + F'.card ≤ 3*nT := by omega
  have M4 : F.card + 1 + XD.card ≤ 3*nT + 1 := by omega
  have M5 : (B+1+1)*(F.card + 1) + XD.card ≤ (B+1+1)*(3*nT+1) := (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _).trans ((Nat.mul_add _ _ _).symm.trans_le (Nat.mul_le_mul_left _ M4))
  have M6 : (B+1)*(F.card + F'.card) + 3*XD.card ≤ (B+1)*(3*nT) := (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _).trans ((Nat.mul_add _ _ _).symm.trans_le (Nat.mul_le_mul_left _ M3))
  obtain ⟨q, f1, f2, f3, f4, -⟩ := end_fin (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (e := e) g hH hV (fr.card.trans hV) hp us L1 L3 Lp its (hS₁.trans e₁.symm) c₁' (s₁' false) (s₁' true) (ga.cs _ _ _) (ga.cs _ _ _)
    (fun h => absurd (ga.sinj _ _ _ _ h).2 (by decide)) p1 (.inl ⟨hl₀.2, hl₀.1⟩) hS₂ hwl its' (e₃'.trans e₃.symm) dc dv
    (lt_of_le_of_lt (Nat.cast_le.2 (by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ M3')) (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ M5)))) big)
    ho hE0 hE good long hcut n1 n2 n3 ((Nat.cast_le.2 (by omega)).trans n4) ((Nat.cast_le.2 (by omega)).trans n5) he
  refine ⟨q, f1, f2, fun γ hγ => ?_⟩
  by_cases h : γ = γ₀
  · rw [h]; exact f4
  · obtain ⟨i, hi, h1⟩ := (m₁ _).1 (mF.2 (.inl ⟨γ, ⟨hγ, h⟩, rfl⟩))
    exact f3 i hi _ _ _ h1

end LargeTrees.LongChains

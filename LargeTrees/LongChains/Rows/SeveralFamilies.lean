import LargeTrees.LongChains.Rows.AllPlaced

/-!
# Classes 3/4: rows of several families

**`RowPk.sig`**: packets and links of several families together, if no packet and no link belongs to two families.
-/

namespace LargeTrees.LongChains

/-- **Several families.** -/
theorem RowPk.sig {V 𝓛 K : Type} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {𝓡 : K → Type} {J Req : ∀ k, 𝓡 k → Type} {f : ∀ k ρ, Req k ρ → Rq (J k ρ)} {pv : ∀ k ρ, J k ρ → Option Bool → V} {lk : ∀ k ρ, Req k ρ → 𝓛}
    (h : ∀ k, RowPk a b (f k) (pv k) (lk k)) (dj : ∀ k k' ρ ρ' i i' σ σ', Act (f k ρ) i σ → Act (f k' ρ') i' σ' → pv k ρ i σ = pv k' ρ' i' σ' → k = k')
    (sep : ∀ l k k' ρ ρ' i i' σ σ', Act (f k ρ) i σ → Act (f k' ρ') i' σ' → a l = .inr (pv k ρ i σ) → b l = pv k' ρ' i' σ' → k = k') :
    RowPk a b (fun ρ : (k : K) × 𝓡 k => f ρ.1 ρ.2) (fun ρ => pv ρ.1 ρ.2) (fun ρ => lk ρ.1 ρ.2) where
  inj := by
    rintro ⟨k, ρ⟩ ⟨k', ρ'⟩ i i' σ σ' h1 h2 e
    obtain rfl := dj k k' ρ ρ' i i' σ σ' h1 h2 e
    have e1 := (h k).inj ρ ρ' i i' σ σ' h1 h2 e
    obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e2)
    rfl
  ct l c ρ i σ h1 h2 h3 := by
    obtain ⟨ρ₀, q, i₀, σ₀, h4, h5⟩ := (h ρ.1).ct l c ρ.2 i σ h1 h2 h3
    exact ⟨⟨ρ.1, ρ₀⟩, q, i₀, σ₀, h4, h5⟩
  fix ρ q i σ c := (h ρ.1).fix ρ.2 q i σ c
  real ρ q i j σ τ := (h ρ.1).real ρ.2 q i j σ τ
  all := by
    rintro l ⟨k, ρ⟩ i σ ⟨k', ρ'⟩ j τ h1 h2 e1 e2
    obtain rfl := sep l k k' ρ ρ' i j σ τ h1 h2 e1 e2
    obtain ⟨ρ₀, q, i₀, j₀, σ₀, τ₀, h3, h4⟩ := (h k).all l ρ i σ ρ' j τ h1 h2 e1 e2
    exact ⟨⟨k, ρ₀⟩, q, i₀, j₀, σ₀, τ₀, h3, h4⟩

end LargeTrees.LongChains

import LargeTrees.Completion.Volume

/-! D.3 §4. Order of choices for one and two pair classes. The
one-class tolerance is chosen first, before the rarity threshold.
The only random inputs below are local row counts and the starting
weights. No probability statement is assumed for a matching. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open Filter

def StartLaw (q C : ℝ) :=
  ∀ δ : ℝ, 0 < δ → Secure q (OnPools (fun _ U => Start U δ C))

def ListLaw (q : ℝ) :=
  ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧
    Secure q (OnPools (fun _ U => ∀ m, LargePairs U m κ → Lists U m c))

variable {U V : Finset (Slot n)} {q β η θ χ r c c' C : ℝ} {ω : Colouring n}

theorem local_instances (hs : StartLaw q C) (hl : ListLaw q) (hr : 0 < r) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ HighProb q (OnInstances η (LocalData r c C)) := by
  obtain ⟨c,hc,hl'⟩ := hl r hr
  have hh : Secure q (OnPools (LocalData r c C)) := by
    apply ((hs _ (tolerance_pos hc)).and hl').mono
    filter_upwards with n
    exact fun _ h A ha => ⟨h.1 A ha,h.2 A ha⟩
  obtain ⟨η,hη,hh'⟩ := hh.instances
  exact ⟨c,η,hc,hη,hh'⟩

theorem rare_case (hi : Instance ω β U)
    (hw : OnInstances η (LocalData (q/4) c C) n ω)
    (hn : 0 < n) (hc : 0 < c) (he : Enough q n U)
    (hβ : 0 < β) (hb : β ≤ r) (hr : 128*r ≤ q) (ha : 64*r ≤ η)
    (j : Part) (hj : j = .ep ∨ j = .op) (hs : (profile U j:ℝ) < 2*r*n) : Core U β C := by
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)
  have h₄ : 0 ≤ β*n := by positivity
  have h₅ : β*n + 28*(group U j).card ≤ η*n := by
    change β*n + 28*(profile U j:ℝ) ≤ η*n
    linarith only [h₁,h₃,h₄,hs]
  obtain ⟨V,hv,hm,ht,hc'⟩ := hi.dispose hw (filter_subset _ _) h₅
  have hz := profile_removed hm
  have hV : (V.card:ℝ) ≤ 14*profile U j := by exact_mod_cast hc'
  have hcost : β*n + 2*V.card + 2*(β*n) ≤ η*n := by
    linarith only [h₁,h₃,h₄,hV,hs]
  unfold Enough rows at he
  rw [Nat.cast_add] at he
  rcases hj with rfl|rfl
  · refine core_after_disposal (m:=.odd) ?_ hv ht hi hw hn hc hβ ?_ hcost
    · intro j hj
      cases j <;> simp [live] at hj
      exact hz
    refine ⟨by simp [live],fun _ => ?_⟩
    linarith only [he,hs,h₁,h₂,h₄,hV,profile_loss (U:=U) (V:=V) .op]
  refine core_after_disposal (m:=.even) ?_ hv ht hi hw hn hc hβ ?_ hcost
  · intro j hj
    cases j <;> simp [live] at hj
    exact hz
  refine ⟨fun _ => ?_,by simp [live]⟩
  linarith only [he,hs,h₁,h₂,h₄,hV,profile_loss (U:=U) (V:=V) .ep]

theorem mixed_case (hi : Instance ω β U) (hw : OnInstances θ (LocalData r c' C) n ω)
    (hn : 0 < n) (hc : 0 < c') (hβ : 0 < β) (hb : β ≤ r) (ha : 3*β ≤ θ)
    (he : 2*r*n ≤ profile U .ep) (ho : 2*r*n ≤ profile U .op) : Core U β C := by
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)
  apply core_after_disposal (m:=.both) _ (empty_subset U) _ hi hw hn hc hβ
  · rw [sdiff_empty]
    exact ⟨fun _ => by linarith only [he,h₁],fun _ => by linarith only [ho,h₁]⟩
  · rw [card_empty,Nat.cast_zero]
    linarith only [h₂]
  · intro j hj
    cases j <;> simp [live] at hj
  simpa [bag] using (Tiled.empty (n:=n))

theorem core_at_draw (hn : 0 < n) (hw : OnInstances η (LocalData (q/4) c C) n ω)
    (hw' : OnInstances θ (LocalData r c' C) n ω) (he : OnInstances χ (Enough q) n ω)
    (hc : 0 < c) (hc' : 0 < c') (hβ : 0 < β)
    (hb : β ≤ r) (hr : 128*r ≤ q) (ha : 64*r ≤ η)
    (hb' : 3*β ≤ θ) (hb'' : β ≤ χ) : CoreGood β β C n ω := by
  intro E P D A hp hA _
  let U := resources A P D
  have hi : Instance ω β U := ⟨_,_,_,_,hp,hA,rfl⟩
  have hu := he U (hi.mono hb'')
  by_cases he' : 2*r*n ≤ profile U .ep
  · by_cases ho' : 2*r*n ≤ profile U .op
    · exact mixed_case hi hw' hn hc' hβ hb hb' he' ho'
    exact rare_case hi hw hn hc hu hβ hb hr ha .op (Or.inr rfl) (lt_of_not_ge ho')
  exact rare_case hi hw hn hc hu hβ hb hr ha .ep (Or.inl rfl) (lt_of_not_ge he')

theorem core_of_laws (hq : 0 < q) (hq' : q < 1/10000) (hs : StartLaw q C) (hl : ListLaw q) :
    ∃ β : ℝ, 0 < β ∧ HighProb q (CoreGood β β C) := by
  obtain ⟨c,η,hc,hη,h₁⟩ := local_instances hs hl (show 0 < q/4 by positivity)
  let r := min (q/128) (η/64)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨c',θ,hc',hθ,h₂⟩ := local_instances hs hl hr
  obtain ⟨χ,hχ,h₃⟩ := (secure_enough hq hq').instances
  let β := min r (min (θ/3) χ)
  have hβ : 0 < β := lt_min hr (lt_min (by positivity) hχ)
  refine ⟨β,hβ,((h₁.and h₂).and h₃).mono ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rintro ω ⟨⟨hw,hw'⟩,he⟩
  have hb : β ≤ min (θ/3) χ := min_le_right _ _
  exact core_at_draw hn hw hw' he hc hc' hβ (min_le_left _ _)
    (by linarith only [show r ≤ q/128 from min_le_left _ _])
    (by linarith only [show r ≤ η/64 from min_le_right _ _])
    (by linarith only [hb.trans (min_le_left _ _)]) (hb.trans (min_le_right _ _))

theorem completion_of_laws (hq : 0 < q) (hq' : q < 1/10000) (hC : 0 < C)
    (hs : StartLaw q C) (hl : ListLaw q) :
    ∃ ρ : ℝ, 0 < ρ ∧ HighProb q (fun _ ω => CompletionGood ρ ω) := by
  obtain ⟨β,hβ,h⟩ := core_of_laws hq hq' hs hl
  exact ⟨β,hβ,completion_of_core hβ hC h⟩

end LargeTrees.Completion

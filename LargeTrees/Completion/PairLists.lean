import LargeTrees.Completion.PairPatch
import LargeTrees.Completion.SixChoices

/-! D.3 §3. The two states remember all six parameters by the
second projection. This is the endpoint-pair input to Lists. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
variable {a c : ℝ} {ω : Colouring n} {A : Finset (Pair n)} {p r : Pair n}

theorem power_count {k : ℕ} (n : ℕ) (hc : c ≤ a^k) : c*(n:ℝ)^k ≤ (a*n)^k := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Fans.through (h : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hp : pair p ∈ poolSlots ω A) (v : Fin 6 → Fin 2) :
    Many ((a*n)^6) (fun x : Inside n => (∀ i, bit (x i) = v i) ∧
      (p,x) ∈ paths (poolSlots ω A)) := by
  have hR := (hA.outside hp).2
  apply (h.six (L:={p.1}) (R:={p.2}) ha ((unit_le_bag _).mpr hp)
    (by simp [amount_unit]) (by simp) (by simp) (by simpa using hR) v).mono
  rintro x ⟨hv,hx⟩
  refine ⟨hv,(mem_paths_iff _).mpr ?_⟩
  rw [strip_one] at hx
  change pathBag p x ≤ _
  rw [path_ends,add_comm (middle x) (unitSlot (pair p)),add_assoc]
  exact hx

theorem Fans.pair_patches (h : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hp : pair p ∈ poolSlots ω A)
    (hr : pair r ∈ poolSlots ω A) (he : part (pair p) = part (pair r))
    (hne : pair p ≠ pair r) :
    Many ((a*n)^6) (fun x : Inside n =>
      ∃ B, Patch (poolSlots ω A) 2 2 (pair p) (pair r) (p,x) (r,x) B) := by
  obtain ⟨h₁,h₂⟩ := hA.endpoints_apart hp hr hne
  have hR : ∀ z ∈ ({p.2,r.2} : Finset _), pos z ∉ poolSlots ω A := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (hA.outside hp).2
    exact (hA.outside hr).2
  apply (h.six (L:={p.1,r.1}) ha (two_units hp hr hne) (by simp [amount_add,amount_unit])
    card_le_two card_le_two hR (endBits p)).mono
  rintro x ⟨hv,hx⟩
  rw [strip_two h₁ h₂,add_comm,← add_assoc] at hx
  exact ⟨_,pair_patch (pair_parity_of_part he) hv hx⟩

theorem Fans.pair_lists (h : Fans (poolSlots ω A) a) (ha : 0 < a)
    (hA : IsPairing (initE ω) A) (hc : c ≤ a^6) : PairLists (poolSlots ω A) c := by
  intro s hs t ht he hk hne
  obtain ⟨p,rfl⟩ := pair_of_grade hk
  obtain ⟨r,rfl⟩ := pair_of_grade (he ▸ hk : grade (part t) = 2)
  obtain ⟨T,hT,hP⟩ := h.pair_patches ha hA hs ht he hne
  exact ⟨Inside n,T,fun x => (p,x),fun x => (r,x),(power_count n hc).trans hT,
    fun _ _ _ _ hxy => congrArg Prod.snd hxy,
    fun _ _ _ _ hxy => congrArg Prod.snd hxy,fun x hx => ⟨⟨rfl,rfl⟩,hP x hx⟩⟩

end LargeTrees.Completion

module

public import PhysicalTrace
@[expose] public section

noncomputable section
open Finset
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue
variable {n : ℕ}

abbrev SiteAlloc (q k : Profile n) (i : Fin n) :=
  {s : Finset (Fin (q i)) // s ∈ (univ : Finset (Fin (q i))).powersetCard (k i)}

abbrev Allocations (q k : Profile n) := (i : Fin n) → SiteAlloc q k i

theorem site_alloc_count (q k : Profile n) (i : Fin n) :
    Fintype.card (SiteAlloc q k i) = (q i).choose (k i) := by
  unfold SiteAlloc
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

theorem allocation_count (q k : Profile n) :
    Fintype.card (Allocations q k) = ∏ i, (q i).choose (k i) := by
  rw [Fintype.card_pi]
  simp only [site_alloc_count]

theorem allocation_weight (q k : Profile n) (h : ∀ i, k i ≤ q i) :
    (Fintype.card (Allocations q k):ℝ) / profileFactor q =
      ((∏ i, ((k i).factorial:ℝ))*(∏ i, ((q i-k i).factorial:ℝ)))⁻¹ := by
  rw [allocation_count,Nat.cast_prod,profileFactor,← prod_div_distrib,← prod_mul_distrib]
  simp only [← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  have he : k i+(q i-k i) = q i := Nat.add_sub_of_le (h i)
  simpa only [he] using cut_factorial (k i) (q i-k i)

def asPattern {q k : Profile n} (s : Allocations q k) : Pattern (OpenSlots q) :=
  fun j => decide (j.2 ∈ (s j.1).val)

theorem asPattern_injective {q k : Profile n} : Function.Injective (asPattern (q:=q) (k:=k)) := by
  intro a b hab
  funext i
  apply Subtype.ext
  ext j
  have he := congrFun hab ⟨i,j⟩
  exact decide_eq_decide.mp he

def usesLeft {q : Profile n} (b : Pattern (OpenSlots q)) (i : Fin n) :=
  (univ : Finset (Fin (q i))).filter (fun j => b ⟨i,j⟩ = true)

theorem pattern_count_of_allocation {q k : Profile n} (a : Allocations q k) (i : Fin n) :
    (usesLeft (asPattern a) i).card = k i := by
  have he : usesLeft (asPattern a) i = (a i).val := by ext j; simp [usesLeft,asPattern]
  rw [he]
  exact (mem_powersetCard.mp (a i).property).2

def allocationOfPattern {q : Profile n} (b : Pattern (OpenSlots q)) :
    Allocations q (fun i => (usesLeft b i).card) :=
  fun i => ⟨usesLeft b i, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem reconstitute_pattern {q : Profile n} (b : Pattern (OpenSlots q)) :
    asPattern (allocationOfPattern b) = b := by
  funext j
  cases h : b j <;> simp [asPattern,allocationOfPattern,usesLeft,h]

/-- Every calendar pattern has unique per-site counts and an allocation with those counts. -/
def patternAllocationEquiv (q : Profile n) :
    (Σ k : Profile n, Allocations q k) ≃ Pattern (OpenSlots q) :=
  Equiv.ofBijective (fun z => asPattern z.2) ⟨by
    intro a b he
    change asPattern a.2 = asPattern b.2 at he
    have hk : a.1 = b.1 := by
      funext i
      rw [← pattern_count_of_allocation a.2 i,← pattern_count_of_allocation b.2 i,he]
    obtain ⟨k,bk⟩ := a
    obtain ⟨j,bj⟩ := b
    dsimp at hk
    subst j
    exact congrArg (Sigma.mk k) (asPattern_injective he),by
    intro b
    exact ⟨⟨fun i => (usesLeft b i).card,allocationOfPattern b⟩,reconstitute_pattern b⟩⟩

#print axioms allocation_weight
#print axioms patternAllocationEquiv
end Paper3.OpenGlue


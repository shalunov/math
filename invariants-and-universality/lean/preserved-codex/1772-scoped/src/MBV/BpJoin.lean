import MBV.BpValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}

/-- The two diameter-three obstructions are recorded individually.
The numbers are compared using the very same degree scale and context. -/
def BipSpectrum (A : GroundScale κ 0) (S : Set (Index κ)) (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular →
    (∃ θ, ρ.ord.cof < θ ∧ θ < ρ ∧ (2 : Cardinal) ^ θ = succ θ ∧ ExactPower P θ (succ θ)) ∧
    Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
      (ℵ_ ρ.ord = ρ → Bip.Miss P l) ∧
      (BadCofinal A S ρ → Bip.Miss P l) ∧
      let n := if ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ then succ ρ else 1
      (Bip.number l (⊤ : PosetRO P) = namedValNumber l (⊤ : PosetRO P) ∧
        namedValNumber l (⊤ : PosetRO P) = n) ∧
      ∀ c : PosetRO P, c ≠ ⊥ → Bip.number l c = namedValNumber l c ∧ namedValNumber l c = n

theorem ProductConclusions.bip_spectrum {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (root : RootValencies A S (ProductOrder d))
    (vals : ValencySpectrum A S (ProductOrder d))
    (hκ : κ.IsSingular) (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    BipSpectrum A S (ProductOrder d) := by
  have hp : RegularProtection (ProductOrder d) := by
    intro _ _ hψ hlt
    exact product_protects (A := A) hκ g d hψ hlt
  have full : (⊤ : PosetRO (ProductOrder d)) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := pc.inhabited
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  intro ρ hr
  have point := pc.diameter_cut g hr
  refine ⟨point,(vals ρ hr).1,?_⟩
  intro l
  obtain ⟨θ,lo,hi,_,_⟩ := point
  have fixed : ℵ_ ρ.ord = ρ → Bip.Miss (ProductOrder d) l :=
    fun fix => Bip.fixed_miss hp hr fix lo hi l
  have cof : BadCofinal A S ρ → Bip.Miss (ProductOrder d) l :=
    fun bad => Bip.cofinal_miss hr bad ((pc.singular ρ hr).2.2.2.2.2 bad) l
  obtain ⟨J,_,cover⟩ := ((root ρ hr).2 l).1
  let n := if ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ then succ ρ else 1
  have both (c : PosetRO (ProductOrder d)) (hc : c ≠ ⊥) :
      Bip.number l c = namedValNumber l c ∧ namedValNumber l c = n := by
    have eq := ((vals ρ hr).2 l).2.1 c hc
    refine ⟨Bip.same_number hr hc ⟨J,cover.restrict le_top⟩ ?_,eq⟩
    by_cases bad : ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ
    · exact Or.inr ⟨eq.trans (ite_eq_left bad),bad.elim fixed cof⟩
    exact Or.inl (eq.trans (ite_eq_right bad))
  exact ⟨fixed,cof,both ⊤ full,both⟩

#print BipSpectrum
#print axioms ProductConclusions.bip_spectrum
end MixedBV
end

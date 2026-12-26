import MBV.FilValues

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
local notation "I" => CardTail ρ k true
open scoped Classical
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}

/-- The valency line of the prescribed local failures display,
simultaneously for every singular and every cofinal degree scale. -/
def ValencySpectrum (A : GroundScale κ 0) (S : Set (Index κ)) (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → Nonempty (Levels ρ) ∧ ∀ l : Levels ρ,
    let n := if ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ then succ ρ else 1
    namedValNumber l (⊤ : PosetRO P) = n ∧
      (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c = n) ∧
      (∀ p : P, valNumber l p = n) ∧ globalValNumber (P := P) l = n

theorem valency_spectrum (ne : Nonempty P) (root : RootValencies A S P)
    (fixed : FixedValencies P) (bounded : BoundedValencies A S P) :
    ValencySpectrum A S P := by
  intro ρ hr
  refine ⟨levels_exist hr,?_⟩
  intro l
  dsimp only
  by_cases bad : ℵ_ ρ.ord = ρ ∨ BadCofinal A S ρ
  · rw [ite_eq_left bad]
    exact (fixed.successor_case root hr bad l).2
  rw [ite_eq_right bad]
  obtain ⟨hn,no⟩ := not_or.mp bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,one⟩ := bounded ρ hr hn no
  obtain ⟨_,localN,mat,glo⟩ := one l
  have full : (⊤ : PosetRO P) ≠ ⊥ := by
    intro e
    obtain ⟨p⟩ := ne
    exact (condition_le_iff p ⊥).mp (le_top.trans_eq e)
  exact ⟨localN ⊤ full,localN,mat,glo⟩

#print ValencySpectrum
#print axioms valency_spectrum
end MixedBV
end

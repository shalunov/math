import ThreeTruth1639

/-! Attained minima on the full nonzero condition, for both index families and sets of W-names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

variable {θ μ : Cardinal.{u}} {V : Name B} {t : Bool}

def Attained (t : Bool) (p : B) (κ : Cardinal.{u}) (V : Name B) (μ : Cardinal.{u}) : Prop :=
  IsLeast {q | Family t p κ (readLaws V) q} μ ∧ number t p κ (readLaws V) = μ ∧
  IsLeast {q | p ≤ WfamilyGroups t κ V q} μ ∧ ∃ M, p ≤ WcoversGroups t κ V μ M

theorem attained (hk : ℵ₀ ≤ κ) (hp : ⊥ < p)
    (h : IsLeast {q | Family t p κ (readLaws V) q} μ) :
    Attained t p κ V μ := ⟨h,h.csInf_eq,Wminimum hk hp h⟩

def Prices (κ δ θ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (p : B), ⊥ < p → ∀ (V : Name B) (t : Bool),
    (p ⊓ nonabelian κ (readLaws V) = ⊥ → Attained t p κ V 1) ∧
    (⊥ < p ⊓ nonabelian κ (readLaws V) → p ⊓ failsTwo κ (readLaws V) = ⊥ →
      Attained t p κ V δ) ∧
    (⊥ < p ⊓ failsTwo κ (readLaws V) → Attained t p κ V θ)

theorem prices (hk : ℵ₀ < κ) (h : HypothesisA κ)
    (hc : Comparisons κ θ (AddFull κ)) : Prices κ (Order.succ κ) θ (AddFull κ) := by
  intro p hp V t
  refine ⟨fun ha => attained hk.le hp (((hc p V).2.2.1 hp ha t).1),
    fun ha ht => attained hk.le hp (minimum hk h _ ha ht t).1,
    fun hf => attained hk.le hp ((hc p V).2.2.2 hf t).1⟩

end IU1639.NamedGroup.Middle

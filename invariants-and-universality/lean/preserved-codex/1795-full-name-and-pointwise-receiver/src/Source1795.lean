import HostWitness1795

/-! Direct use of both branches of the exact public full-domain donor.
The source Boolean value is never coerced to ordinary truth. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
open scoped Ordinal
variable {B : Type u} [CompleteBooleanAlgebra B]

def Produced (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  dataValue κ (2 ^ κ) (ord B θ) = continuum B κ ∧
  ∀ n : ℕ, 2 ≤ n → ∃ (S : Type u) (_ : Fintype S) (_ : Nontrivial S)
    (A : S → Type u), Fintype.card S = n ∧ OnAxes B κ θ A ∧
      ∀ o : Ordinal.{u}, o < (2 ^ κ : Cardinal.{u}).ord →
        ∀ d : BitArray B S κ o,
          mem (arrayName d) (space (lengthName B o) (decoders B S κ)) = ⊤ ∧
          ∃ Z : Name B, continuum B κ ≤
            mem Z (tables B A) ⊓ (row A κ (lengthName B o) (arrayName d) Z)ᶜ

theorem produce (h : AllNames B κ θ) : Produced B κ θ := by
  refine ⟨dataOfNames h,fun n hn => ?_⟩
  obtain ⟨S,fi,nt,A,hn',axis⟩ := h.2.2 n hn
  exact ⟨S,fi,nt,A,hn',axis,fun _ ho d => ⟨arrayTyped d,bitArrayMiss axis ho d⟩⟩

def CohenSource (κ θ : Cardinal.{u}) : Prop :=
  CohenNames κ θ ∧ Produced (CohenAlgebra κ) κ θ ∧
    dataValue κ (2 ^ κ) (ord (CohenAlgebra κ) θ) = ⊤

theorem cohenSource (h : CohenNames κ θ) : CohenSource κ θ :=
  ⟨h,produce h.2.2.2,(dataOfNames h.2.2.2).trans h.2.2.1⟩

theorem source1795 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenSource (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanExtension B κ (theta κ.ord.cof) ∧
        AllNames B κ (theta κ.ord.cof) ∧ Produced B κ (theta κ.ord.cof)) ∧
      CohenSource κ (theta κ.ord.cof)) := by
  obtain ⟨jump,all⟩ := face_domain_17_9_4.{u}
  constructor
  · exact fun hg => cohenSource (jump hg)
  · intro k hk hs hc
    obtain ⟨family,cohen⟩ := all k hk hs hc
    refine ⟨fun C _ hp => ?_,cohenSource cohen⟩
    obtain ⟨m,d⟩ := family C hp
    exact ⟨m,d,produce d⟩

end IU1795.Full

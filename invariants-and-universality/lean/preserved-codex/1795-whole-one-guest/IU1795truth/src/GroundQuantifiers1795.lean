import ReflectionBind1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

namespace Fml
variable {ι : Type} [Countable ι]

def someIndex (f : ι → Fml B) : Fml B where
  val n ρ := ⨆ i : ULift.{u} ι, (f i.down).val n ρ
  run s n x := ∃ i, (f i).run s n x
  sound n ρ := by
    have h := Truth.someS fun i : ULift.{u} ι => Truth.atom ((f i.down).val n ρ)
    unfold Truth at h
    filter_upwards [h,each (fun M (i : ULift.{u} ι) => Has M i) (fun i : ULift.{u} ι => IU1794.Extension.has i),
      smallEach _ (fun i => (f i).sound n ρ)] with _ j l r s x t
    exact (j s.G).trans ⟨fun ⟨i,_,y⟩ => ⟨_,(r _ s x t).mp y⟩,
      fun ⟨i,y⟩ => ⟨⟨i⟩,l _,(r i s x t).mpr y⟩⟩

def allIndex (f : ι → Fml B) : Fml B where
  val n ρ := ⨅ i : ULift.{u} ι, (f i.down).val n ρ
  run s n x := ∀ i, (f i).run s n x
  sound n ρ := by
    have h := Truth.allS fun i : ULift.{u} ι => Truth.atom ((f i.down).val n ρ)
    unfold Truth at h
    filter_upwards [h,each (fun M (i : ULift.{u} ι) => Has M i) (fun i : ULift.{u} ι => IU1794.Extension.has i),
      smallEach _ (fun i => (f i).sound n ρ)] with _ j l r s x t
    exact (j s.G).trans ⟨fun h i => (r i s x t).mp (h ⟨i⟩ (l _)),
      fun h i _ => (r i.down s x t).mpr (h i.down)⟩

end Fml

end IU1795.Forcing
end

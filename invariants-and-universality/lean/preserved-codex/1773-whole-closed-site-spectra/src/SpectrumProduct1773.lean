import SpectrumMinima1773
import IU1772MixedBankDefault

/-! The particular internal products of prescribed local failures. The witnesses for the raw site family, greatest condition, carrier and order remain identifiable. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Fusion.Uniform Fusion.Uniformity Fusion.MixedBank

def ProductAt (d : Data M D L V T E J X Y) (O A Ξ : ZFSet.{u}) (om : O ∈ M)
    (o : Digits O) (s : Input M D) (Q : InternalForcing M) :=
  ∃ F ∈ M,
    let Θ := SiteFamily.pool X Y Ξ
    let U := reservoir X Y
    let A₀ := Data.choices M D L V T E X Y
    let R₀ := Data.ordering M D L V T E X Y
    let ρ := rangeSet D U Θ
    let c := MixedBank.domain M D U A₀ s.val F Θ
    let r := MixedBank.order M D U R₀ s.val F Θ
    SiteFamily.Family d.space (StationCode.code d.space om o)
      (D \ s.val) L V T E U A₀ R₀ O A F ∧
    ∃ b : Bank M D ρ c r, Q = b.forcing ∧
      Greatest Q (initialGraph D ρ s.val) ∧
      (∀ x, x ∈ Q.carrier ↔ Valid M D ρ c x) ∧
      (∀ x y, pair x y ∈ Q.orderCode ↔ Valid M D ρ c x ∧ Valid M D ρ c y ∧ Point D ρ r x y)

def SameProducts (d : Data M D L V T E J X Y) (P : Input M D → InternalForcing M) :=
  ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
    ∃ B ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O B) ∧
    ∃ Ξ, Relative.Pow M (prod L (prod L L)) Ξ ∧ Indexed M (SiteFamily.pool X Y Ξ) ∧
      ∀ s, ProductAt d O B Ξ om o s (P s)

theorem SameProducts.nonempty {d : Data M D L V T E J X Y}
    (p : SameProducts d P) (s : Input M D) : Nonempty (P s).Conditions := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u⟩ := p
  obtain ⟨_,_,_,_,_,top,_⟩ := u s
  exact ⟨⟨_,top.1⟩⟩

end ClosedSites.Model.Preparation
end

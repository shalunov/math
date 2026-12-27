import AbelianLists1796
import ConsistentPositive1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU1796.Ground

/-- The properties obtained here do not assert a lower bound for the extension lists. -/
def GroundAndUpper (E : CohenExtension.{0}) :=
  E.ground.GCH ∧ E.relationNames ∧ E.Preserves ∧
  E.ground.Next E.ground.omega E.ground.omegaOne ∧
  E.ground.IsAleph E.ground.omegaOne E.ground.K ∧
  UniversalMetric E.ground (fun _ => True) ∧ UniversalMetric E.ground Abelian ∧
  UniversalAbelianTopological E.ground ∧
  (∀ W, WordSystem E.ground W → UniversalMetric E.ground (fun G => Satisfies G W)) ∧
  PositiveBanach E.ground ∧
  E.extension.Next E.extension.omega E.extension.omegaOne ∧
  E.extension.IsAleph E.extension.omegaOne E.extension.K ∧
  E.includeGround E.ground.K = E.extension.K ∧
  E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K ∧
  AllUpperBounds E.extension

theorem same_filter_lists (V : ZFCModel.{0}) (count : CountableModel V) (gch : V.GCH)
    (F : GenericFilter V) :
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      GroundAndUpper E := by
  obtain ⟨E,eq,hit,names,pres,cont⟩ :=
    concrete_same_filter_preserved_continuum V count gch F
  have h : E.ground.GCH := eq ▸ gch
  obtain ⟨one,k,g,a,b,w,r⟩ := positive_17_9_6 E.ground h
  exact ⟨E.cohen names h,eq,hit,h,names,pres,one,k,g,a,b,w,r,
    E.extension.laws.omegaOne_spec,E.extension.laws.K_spec,pres.K,cont,
    extension_upper_bounds cont⟩

/-- The constructible model, countable hull and actual generic are supplied.
    In particular the positive witnesses live on the ground of this pair. -/
theorem positive_and_extension_upper (h : IU16410.ConZFC) :
    ∃ E : CohenExtension.{0}, GroundAndUpper E := by
  obtain ⟨V,g⟩ := IU16410.conZFC_to_consistent_gch h
  obtain ⟨F⟩ := generic_exists (IU16410.Hull.small V)
  obtain ⟨E,_,_,a⟩ := same_filter_lists (IU16410.Hull.model V) (IU16410.Hull.small V)
    (IU16410.Hull.gch g) F
  exact ⟨E,a⟩

end IU1796.History

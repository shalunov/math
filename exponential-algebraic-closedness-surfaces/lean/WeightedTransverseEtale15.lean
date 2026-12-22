module
public import WeightedAffineDivisor15
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Etale.Locus
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
attribute [local instance] Localization.AtPrime.algebraOfLiesOver
open Set
namespace EAC.ResultI.Weighted15

/-- A physical parameter of valuation one and separable residue suffice for
unramifiedness of the TOTAL chart (not just of its divisor). -/
theorem total_unramified_at {B A:Type} [CommRing B] [CommRing A] [IsDomain A]
    [Algebra B A] [Algebra.EssFiniteType B A] (Q:Ideal A) [Q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (t:B)
    (base:Q.under B=Ideal.span {t})
    (sep:Algebra.IsSeparable (Q.under B).ResidueField Q.ResidueField)
    (ord:Irreducible (algebraMap B (Localization.AtPrime Q) t)) :
    Algebra.IsUnramifiedAt B Q := by
  let p:=Q.under B
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  apply (Algebra.isUnramifiedAt_iff_map_eq B p Q).2
  refine ⟨sep,?_⟩
  change (Q.under B).map _=_
  rw [base,Ideal.map_span,Set.image_singleton,ord.maximalIdeal_eq]

/-- Over a one-dimensional Dedekind base (in particular K[t] after
passing to the generic slow/fast coordinate field), torsionfreeness of
the total branch already yields flatness. -/
theorem total_etale_open_over_curve {B A:Type} [CommRing B] [IsDedekindDomain B]
    [CommRing A] [IsDomain A] [Algebra B A] [Algebra.FinitePresentation B A]
    (inj:Function.Injective (algebraMap B A)) (Q:Ideal A) [Q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (t:B)
    (base:Q.under B=Ideal.span {t})
    (sep:Algebra.IsSeparable (Q.under B).ResidueField Q.ResidueField)
    (ord:Irreducible (algebraMap B (Localization.AtPrime Q) t)) :
    ∃f:A,f∉Q ∧ Algebra.Etale B (Localization.Away f) := by
  letI : Module.IsTorsionFree B A:=Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  letI : Algebra.IsUnramifiedAt B Q := total_unramified_at Q t base sep ord
  letI : Algebra.IsEtaleAt B Q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat Q
  exact Algebra.exists_etale_of_isEtaleAt Q
end EAC.ResultI.Weighted15
end

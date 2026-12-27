import ForcedAbelianGuest1795

set_option autoImplicit false
set_option warningAsError true
set_option pp.universes true
set_option pp.proofs false
set_option pp.fullNames true
set_option pp.maxSteps 500000
set_option maxHeartbeats 1200000

open IU1795.Forcing IU1794.Extension IU1794.Extension.Internal IU1795.Ordinary
namespace IU1795.Forcing.Client
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {s : Scene M B}
  {X l f a b p T H : S.{u}}

/-- Check the graph on precisely the witness carrying the period and omission. -/
theorem atTwo (v : Here.abelianGuests s X l f a b p T H) :
    ∃ Y ∈ s.V, ∃ e ∈ s.V, ∃ m ∈ s.V, ∃ r ∈ s.V, ∃ o ∈ s.V, ∃ D ∈ s.V, ∃ Z ∈ s.V,
      Here.omittedGuest s T H Y e m r o D Z ∧
      (∀ x ∈ s.V, ∀ y ∈ s.V, ∀ z ∈ s.V,
        pairSet (pairSet x y) z ∈ m → pairSet (pairSet y x) z ∈ m) ∧
      Here.period s 2 Y e m := booleanClause v

theorem atOddPrime (v : Here.abelianGuests s X l f a b p T H)
    (q : ℕ) (h : q.Prime ∧ Odd q) :
    ∃ Y ∈ s.V, ∃ e ∈ s.V, ∃ m ∈ s.V, ∃ r ∈ s.V, ∃ o ∈ s.V, ∃ D ∈ s.V, ∃ Z ∈ s.V,
      Here.omittedGuest s T H Y e m r o D Z ∧
      (∀ x ∈ s.V, ∀ y ∈ s.V, ∀ z ∈ s.V,
        pairSet (pairSet x y) z ∈ m → pairSet (pairSet y x) z ∈ m) ∧
      Here.period s q Y e m := primeClause v q h.1

theorem atReal (v : Here.abelianGuests s X l f a b p T H)
    (y : S.{u}) (hy : y ∈ X)
    (gt : s.N.tick (Scalar.enumeration 2) ∈ y) :
    Here.banach s X l f a b p T H y := banachClause v y hy gt

end IU1795.Forcing.Client

-- BEGIN EXPANSIONS
#print IU1795.Forcing.Fml.full
#print IU1795.Forcing.Fml.forallV
#print IU1795.Forcing.Fml.existsV
#print IU1795.Forcing.Fml.allIn
#print IU1795.Forcing.Fml.allIndex
#print IU1795.Forcing.Fml.both
#print IU1795.Forcing.Fml.op
#print IU1795.Forcing.Fml.translation
#print IU1795.Forcing.Here.translation
#print IU1795.Forcing.Fml.elementary
#print IU1795.Forcing.Fml.period
#print IU1795.Forcing.Here.period
#print IU1795.Forcing.Fml.omittedGuest
#print IU1795.Forcing.Fml.excluded
#print IU1795.Forcing.Fml.embedding
#print IU1795.Forcing.Fml.hosts
#print IU1795.Forcing.Fml.eligible
#print IU1795.Forcing.Fml.weightLE
#print IU1795.Forcing.Fml.complete
#print IU1795.Forcing.Fml.banach
#print IU1795.Forcing.Here.banach
#print IU1795.Forcing.Fml.clarkson
#print IU1795.Forcing.Fml.comparison
#print IU1795.Forcing.Fml.powerAt
#print IU1795.Forcing.Fml.field
#print IU1795.Forcing.Fml.moduleOver
#print IU1795.Forcing.Fml.metricNorm
#print IU1795.Forcing.Fml.cardinals
#print IU1795.Forcing.continuumTest
#print IU1795.Forcing.statement
#print IU1795.Forcing.Fml.commutes
#print IU1795.Forcing.Here.commutes
#print IU1795.Forcing.Runs.commutes
#print IU1795.Forcing.commutesOfMetricGuest
#print IU1795.Forcing.Here.guestCommutes
#print IU1795.Forcing.Here.omittedCommutes
#print IU1795.Forcing.Fml.expose
#print IU1795.Forcing.Fml.omittedLaw
#print IU1795.Forcing.Here.taggedAbelian
#print IU1795.Forcing.readsAbelianPrime
#print IU1795.Forcing.taggedExplicit
#print IU1795.Forcing.Fml.elementaryAbelian
#print IU1795.Forcing.Here.elementaryAbelian
#print IU1795.Forcing.Fml.abelian_eq
#print IU1795.Forcing.Here.abelian_iff
#print IU1795.Forcing.Runs.elementaryAbelian
#print IU1795.Forcing.Transfers.abelian
#print IU1795.Forcing.Fml.abelianGuests
#print IU1795.Forcing.Here.abelianGuests
#print IU1795.Forcing.Fml.printedAbelian
#print IU1795.Forcing.Here.printedAbelian
#print IU1795.Forcing.Fml.printedAbelian_eq
#print IU1795.Forcing.Here.printedAbelian_iff
#print IU1795.Forcing.Runs.printedAbelian
#print IU1795.Forcing.removeTagsAbelian
#print IU1795.Forcing.booleanClause
#print IU1795.Forcing.primeClause
#print IU1795.Forcing.banachClause
#print IU1795.Forcing.abelianStatement
#print IU1795.Forcing.abelianStatement_eq
#print IU1795.Forcing.gchCohenAbelian
#print IU1795.Forcing.arbitraryAbelian
#print IU1795.Forcing.singularCohenAbelian
#print IU1795.Forcing.forced_one_guest_abelian_17_9_5
#print IU1795.Forcing.Client.atTwo
#print IU1795.Forcing.Client.atOddPrime
#print IU1795.Forcing.Client.atReal
#check @IU1795.Forcing.Runs.commutes
#check @IU1795.Forcing.commutesOfMetricGuest
#check @IU1795.Forcing.Here.guestCommutes
#check @IU1795.Forcing.Here.omittedCommutes
#check @IU1795.Forcing.Fml.expose
#check @IU1795.Forcing.Fml.omittedLaw
#check @IU1795.Forcing.readsAbelianPrime
#check @IU1795.Forcing.taggedExplicit
#check @IU1795.Forcing.Fml.abelian_eq
#check @IU1795.Forcing.Here.abelian_iff
#check @IU1795.Forcing.Runs.elementaryAbelian
#check @IU1795.Forcing.Transfers.abelian
#check @IU1795.Forcing.Fml.printedAbelian_eq
#check @IU1795.Forcing.Here.printedAbelian_iff
#check @IU1795.Forcing.Runs.printedAbelian
#check @IU1795.Forcing.removeTagsAbelian
#check @IU1795.Forcing.booleanClause
#check @IU1795.Forcing.primeClause
#check @IU1795.Forcing.banachClause
#check @IU1795.Forcing.abelianStatement_eq
#check @IU1795.Forcing.gchCohenAbelian
#check @IU1795.Forcing.arbitraryAbelian
#check @IU1795.Forcing.singularCohenAbelian
#check @IU1795.Forcing.forced_one_guest_abelian_17_9_5
#check @IU1795.Forcing.Client.atTwo
#check @IU1795.Forcing.Client.atOddPrime
#check @IU1795.Forcing.Client.atReal
#print axioms IU1795.Forcing.Fml.commutes
#print axioms IU1795.Forcing.Here.commutes
#print axioms IU1795.Forcing.Runs.commutes
#print axioms IU1795.Forcing.commutesOfMetricGuest
#print axioms IU1795.Forcing.Here.guestCommutes
#print axioms IU1795.Forcing.Here.omittedCommutes
#print axioms IU1795.Forcing.Fml.expose
#print axioms IU1795.Forcing.Fml.omittedLaw
#print axioms IU1795.Forcing.Here.taggedAbelian
#print axioms IU1795.Forcing.readsAbelianPrime
#print axioms IU1795.Forcing.taggedExplicit
#print axioms IU1795.Forcing.Fml.elementaryAbelian
#print axioms IU1795.Forcing.Here.elementaryAbelian
#print axioms IU1795.Forcing.Fml.abelian_eq
#print axioms IU1795.Forcing.Here.abelian_iff
#print axioms IU1795.Forcing.Runs.elementaryAbelian
#print axioms IU1795.Forcing.Transfers.abelian
#print axioms IU1795.Forcing.Fml.abelianGuests
#print axioms IU1795.Forcing.Here.abelianGuests
#print axioms IU1795.Forcing.Fml.printedAbelian
#print axioms IU1795.Forcing.Here.printedAbelian
#print axioms IU1795.Forcing.Fml.printedAbelian_eq
#print axioms IU1795.Forcing.Here.printedAbelian_iff
#print axioms IU1795.Forcing.Runs.printedAbelian
#print axioms IU1795.Forcing.removeTagsAbelian
#print axioms IU1795.Forcing.booleanClause
#print axioms IU1795.Forcing.primeClause
#print axioms IU1795.Forcing.banachClause
#print axioms IU1795.Forcing.abelianStatement
#print axioms IU1795.Forcing.abelianStatement_eq
#print axioms IU1795.Forcing.gchCohenAbelian
#print axioms IU1795.Forcing.arbitraryAbelian
#print axioms IU1795.Forcing.singularCohenAbelian
#print axioms IU1795.Forcing.forced_one_guest_abelian_17_9_5
#print axioms IU1795.Forcing.Client.atTwo
#print axioms IU1795.Forcing.Client.atOddPrime
#print axioms IU1795.Forcing.Client.atReal

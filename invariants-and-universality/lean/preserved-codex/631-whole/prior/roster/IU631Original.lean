import IU631Determinacy
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}

open Presentation
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {w : U}

/-- The only unfilled input to the mixed necessity argument here is the
generic one-real ordered constancy result on this model. -/
theorem original_mixed_necessity (Z : TransitiveZF L) (ad : IU823.AD L)
    (h : κ.toZFSet ∈ L) (init : IU631.InitialIn Z h) (size : IU631.omega < κ)
    (hb : IU823.Num (K Z h) b)
    (law : SingleLaw (native Z) ((identification Z).inn h))
    (hw : IU631.Witness (X Z h) 3 (IU631.graph (X Z h)) w) :
    ∃ f, IU631.Criterion Z h 3 b f := by
  let I := identification Z
  exact I.mixed_necessity h (I.determinacy ad) (singleToCharts law) hb
    ⟨0,(Ordinal.natCast_lt_omega0 0).trans size⟩ (IU631.uncountable init size) hw

theorem criterion_of_witness (Z : TransitiveZF L) (ad : IU823.AD L)
    (h : κ.toZFSet ∈ L) (init : IU631.InitialIn Z h) {n : ℕ} (hn : 3 ≤ n)
    (branch : IU631.Case Z h n b)
    (law : IU631.omega < κ → IU631.CofinalOmega Z h →
      SingleLaw (native Z) ((identification Z).inn h))
    (hw : IU631.Witness (X Z h) n (IU631.graph (X Z h)) w) :
    ∃ f, IU631.Criterion Z h n b f := by
  cases branch with
  | countable size single =>
    rw [funext single]
    exact IU631.oneBlockNecessity Z h (le_of_eq size.symm) hn hw
  | high size _ single =>
    rw [funext single]
    exact IU631.oneBlockNecessity Z h size.le hn hw
  | low size cf arity part =>
    subst n
    exact original_mixed_necessity Z ad h init size part.1 (law size cf) hw

end IU631FO

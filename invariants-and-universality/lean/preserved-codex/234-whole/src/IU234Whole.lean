import IU234Graph
import IU234Witness

/-! Least-Supports.tex, ls:cor:resamplebudgets, lines 777–870.
The first-free density schedule, arbitrary weighted fusion, and both
identity competitors on the original tape relations. -/
open InvariantsUniversality.ThirdPower
namespace IU234.Direct
universe u v

/-- Corollary 2.3.4, Simultaneous separation. No unfilled provider remains. -/
theorem printed_simultaneous_separation_2_3_4 :
    Simultaneous.{u,v} Ed SigmaProduct ∧
    (∀ w : Weights, Simultaneous.{u,v} (Ew w) VProduct) ∧
    Perp Ed (Ew harmonic) ∧ Perp (Ew harmonic) Ed :=
  ⟨density,weighted,directed inputs.dock graphs.dock⟩

end IU234.Direct

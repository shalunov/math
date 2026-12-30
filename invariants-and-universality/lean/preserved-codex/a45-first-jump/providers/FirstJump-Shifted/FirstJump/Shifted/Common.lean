import FirstJump.Minima
import FirstJump.Shifted.Projection
import FirstJump.Shifted.Lex

/-! A fixed random stays random on conull adjoining. One witness to the
projected minimum gives randomness at every regular successful shift. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open FirstJump.Minima (RandomMinimum)

theorem minimum_exists (b : Tape) (p : Point) : ∃ m, Least (K b p) m :=
  least_exists (closed_K continuous_const continuous_const continuous_id).isCompact (nonempty_K _ _)

def minimum (b : Tape) (p : Point) : Tape := (minimum_exists b p).choose

theorem minimum_spec (b : Tape) (p : Point) : Least (K b p) (minimum b p) :=
  (minimum_exists b p).choose_spec

theorem minimum_borel : Measurable (fun z : Tape × Point => minimum z.1 z.2) :=
  least_measurable (S:=fun z => K z.1 z.2)
    (closed_K continuous_fst.fst continuous_fst.snd continuous_snd) (fun _ => minimum_spec _ _)

theorem common_minimum (b : Tape) (p : Point) :
    ∀ᵐ t ∂fairHaar, Regular p t ∧ RandomMinimum (Y b p t) (minimum b p) := by
  obtain ⟨c,hc,uh⟩ := (minimum_spec b p).1
  have r := Minima.ae_random (RR.Universal.avoid uh)
  filter_upwards [regular_ae p, r] with t ht v
  obtain ⟨g,hg,e⟩ := effective_K (b:=b) (nameTape_correct p t)
  have least := minimum_spec b p
  exact ⟨ht,fun f hf => v f (recursive_oracle_mono (read_Y hc ht) hf),K b p,
    ⟨g,hg,(e 0).symm⟩,least.1,fun z hz => (lex_iff _ _).mp (least.2 z hz)⟩

end
end FirstJump.Shifted

import I8111Transfer
import IU8111Families

/-! Theorem 8.11.1, Cone content (inv:t:content). Both hypotheses and both
cuts are interpreted in the original model. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4700


def graph_incidence (M : Model.{u}) (G : M.obj) (x y : Real M) :=
  ∃ U, M.atPair G (degree x) U ∧ M.mem y.v U

/-- Application to an actual graph on the degree quotient. The regularity
conditions here are imposed directly on the graph's incidences. -/
theorem cone_content_graph_dc (M : Model.{u}) (dc : DC M) (G : M.obj)
    (b : (square M).Borel (fun z => graph_incidence M G z.1 z.2))
    (t : ∀ x, AtMostCountable M (graph_incidence M G x)) :
    ∃ F : M.obj, IncidenceOf M G F ∧
      ∃ r : Real M, HasCut r (Delta M F) ∧
        ∃ c : Real M, ∀ d, TLe c d → HasCut r (Content M F d) := by
  obtain ⟨F,v⟩ := incidence_set M G
  have e : Member M F = graph_incidence M G := funext fun x => funext fun y => propext (v x y)
  refine ⟨F,v,cone_content_internal_dc M dc F ?_ ?_⟩
  · unfold BorelIncidence
    rwa [e]
  unfold Sections
  rwa [e]

/-- The full cone law for families represented by membership pairs of
whole degrees and reals. Each clause supplies a single real for the common
strict upper cut and one base for all precisions on the cone. -/
theorem cone_content_8_11_1 (M : Model.{u}) :
    (AD M → ∀ F : M.obj,
      ∃ r : Real M, HasCut r (Delta M F) ∧
        ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b)) ∧
    (DC M → ∀ F : M.obj, BorelIncidence M F → Sections M F →
      ∃ r : Real M, HasCut r (Delta M F) ∧
        ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b)) :=
  ⟨cone_content_internal_ad M,cone_content_internal_dc M⟩

end IU8111

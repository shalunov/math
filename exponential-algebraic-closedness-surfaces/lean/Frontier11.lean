module
public import Transfer11
public import Frontier10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local

theorem residue_actual [Tame] (a : ℝ) : ResidueAt a :=
  fun t z ht n y hy => Residue.residue_field t z ht n y hy

theorem finite_residues : FiniteResidues :=
  fun a _ => residue_actual a

theorem log_independence : LogIndependence :=
  log_of_residues finite_residues

theorem rows_ax : RowsAx := rows_of_log log_independence

variable {k : ℕ} {S E : Set (Point k)}
  {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {D : Display (q := q) F} {P : Pattern (ExpIndex k)}

theorem exclude11 [Tame] (sg : GraphSigns)
    (hc : ClosedG E) (he : ¬AtLeast E coords k)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S) :
    ¬ WitnessArc D P E :=
  exclude rows_ax (signs_of_plane sg) hc he hs hq hd hf

theorem parent11 (charts : ChartInput) (sg : GraphSigns) : ¬Geo.Parent9 :=
  parent rows_ax (signs_of_plane sg) charts

/-- The differential part is discharged. All geometric inputs remain explicit. -/
theorem conditional11 (charts : ChartInput) (sg : GraphSigns)
    (sp : RelativeGeometry) (win : StrictGeometry) : Target :=
  conditional charts (signs_of_plane sg) rows_ax sp win
end EAC.ResultI.Count.HP.Path
end

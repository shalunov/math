module
public import Residue10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path

def RelativeGeometry :=
  ∀ (n k : ℕ) (V : Set (Point n)) (A : Rows k n) (R : Point n → Prop) f,
    Surface V → Low V → Maximal V A → Request V R → Principal V R f →
    Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
    AtLeast V (EAC.joint A) (k+1) → ¬AtLeast V (EAC.joint A) (k+2) → Specializes V A f

def StrictGeometry :=
  ∀ (n : ℕ), 0 < n → ∀ (V : Set (Point n)) (R : Point n → Prop) f,
    Surface V → Strict V → SelectorRanks V → Request V R → Principal V R f →
    ∃ W : Window V R, ∃ᶠ j in atTop, ∃ᶠ p in 𝓝[V] (W.v j), GoodRegular V p

/-- Conditional composition only. Each geometric or differential input
is an explicit argument. The consequent is the original result (i). -/
theorem conditional (charts : ChartInput) (sg : PeriodSigns) (ax : RowsAx)
    (sp : RelativeGeometry) (win : StrictGeometry) : Target := by
  by_contra hn
  obtain ⟨n,hpos,V,s,R,req,hno,f,hp,branch⟩ :=
    (Geo.resultI_failure_iff.mp hn).resolve_left (parent ax sg charts)
  apply hno
  cases branch with
  | parent_curve e _ _ => exact (e.2 s.2.2.1).elim
  | @specialization k A _ low hm hv hf hc lo hi _ =>
    exact relative ax sg charts hp hm.1.1 hv hf hc
      (sp n k V A R f s low hm req hp hv hf hc lo hi)
  | scaling _ st ranks _ =>
    obtain ⟨W,hW⟩ := win n hpos V R f s st ranks req hp
    exact W.lift hW

/-- Two explicit ways of providing the logarithmic derivative estimate. -/
theorem conditional_via_forms (charts : ChartInput) (sg : GraphSigns)
    (differentials : LogIndependence ∨ DifferentialAx)
    (sp : RelativeGeometry) (win : StrictGeometry) : Target :=
  by
    rcases differentials with h|h
    · exact conditional charts (signs_of_plane sg) (rows_of_log h) sp win
    exact conditional charts (signs_of_plane sg) (rows_of_ax h) sp win

/-- This route avoids taking any differential Ax statement as input. -/
theorem conditional_via_residues (charts : ChartInput) (sg : GraphSigns)
    (res : FiniteResidues) (sp : RelativeGeometry) (win : StrictGeometry) : Target :=
  conditional charts (signs_of_plane sg) (rows_of_log (log_of_residues res)) sp win
end EAC.ResultI.Count.HP.Path
end

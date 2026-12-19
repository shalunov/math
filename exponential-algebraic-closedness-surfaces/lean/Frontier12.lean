module
public import Open12
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path

/-- Remaining specialization in the original coordinates. Only the graph points
    in a principal open of the projected base need the component. -/
def RelativeComponents :=
  ∀ (n k : ℕ) (V : Set (Point n)) (A : Rows k n) (R : Point n → Prop) f,
    Surface V → Low V → Maximal V A → Request V R → Principal V R f →
    Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
    AtLeast V (EAC.joint A) (k+1) → ¬AtLeast V (EAC.joint A) (k+2) →
    ∃ g, Principal (imageClosure V A)
      (fun p => ∀ u, p = graph u → Relative.Component V A f u) g

theorem relative_of_components (components : RelativeComponents) : RelativeGeometry := by
  intro n k V A R f hv low hm req hf hbase hfold hdim lo hi
  obtain ⟨g,hg,hne,good⟩ := components n k V A R f hv low hm req hf hbase hfold hdim lo hi
  refine ⟨g,hg,hne,?_⟩
  intro p hp hgp u hu
  exact Relative.to_factor hm.1.2.2.2.1 hf.1 (good p hp hgp u hu)

theorem conditional_of_components (charts : ChartInput) (components : RelativeComponents)
    (win : StrictGeometry) : Target :=
  conditional12 charts (relative_of_components components) win
end EAC.ResultI.Count.HP.Path
end
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
open Local
variable {k : ℕ} {S E : Set (Point k)} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {D : Display (q := q) F} {P : Pattern (ExpIndex k)}

theorem exclude12 [Tame] (hc : ClosedG E) (he : ¬AtLeast E coords k)
    (hs : E ⊆ S) (hq : Generic S q) (hd : AddDim S 1) (hf : Free S) :
    ¬ WitnessArc D P E :=
  exclude rows_ax period_signs hc he hs hq hd hf
end EAC.ResultI.Count.HP.Path
end

module
public import Sample11
@[expose] public section
noncomputable section
namespace EAC.ResultI.Count.HP.Path
open RealSigns

theorem signs_of_query (tq : TarskiQuery) : GraphSigns :=
  RealSigns.graph (projection tq)

theorem parent_of_query (charts : ChartInput) (tq : TarskiQuery) : ¬ Geo.Parent9 :=
  parent_of_projection charts (projection tq)

theorem conditional_of_query (charts : ChartInput) (tq : TarskiQuery)
    (sp : RelativeGeometry) (win : StrictGeometry) : Target :=
  conditional_of_projection charts (projection tq) sp win
end EAC.ResultI.Count.HP.Path
end

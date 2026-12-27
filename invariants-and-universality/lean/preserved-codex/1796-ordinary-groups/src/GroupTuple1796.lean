import DiagramValues1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

/-- Extend the original four-part code by the inverse graph and the topology. -/
def tupleName (D : WTests.{u}) := pair (pack D) (pair (inverseName D) (topologyName D))

def groupTuple (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) :=
  pairSet (pairSet (car H D) (pairSet (read H D.unit)
    (pairSet (read H (multGraph D)) (read H (graph D.U)))))
    (pairSet (read H (inverseName D)) (opens H D))

def CodedGroups (H : FilterOn M Cube.Condition.{u}) :=
  ∀ D, Own M D → Based D → Own M (tupleName D) ∧
    (read H (tupleName D)).Equiv (groupTuple H D) ∧ groupTuple H D ∈ extension H

theorem coded_groups (l : Linked H m) (k : Ready G) (r : RealizesAll H G) :
    CodedGroups H := by
  intro D h b
  have n := k.code D h
  have t := (k.top D h).1
  have w := m.laws.pairs _ n.inverse _ t
  have o := m.laws.pairs _ n.packaged _ w
  have e := (l.toChart.pair n.packaged w).trans
    (pairSet_congr (r.1 D h b).1.decode (l.toChart.pair n.inverse t))
  exact ⟨o,e,(PSet.Mem.congr_left e).mp (inside l o)⟩

/-- All the ordinary conclusions for a single pair of projections. -/
def Results (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) :=
  RealizesAll H G ∧ CodedGroups H ∧ DiagramValues H G ∧
    dom M WordHost.powerIndex ∈ extension H ∧ FourLists H G

theorem realize_on_link :
    ∀ᶠ M in club, ∀ H : FilterOn M Cube.Condition.{u}, ∀ G : Generic M C.{u},
      ∀ m : Interpretation G K fixedTheta, Linked H m → Extended G → WordHost.AllGroups G →
        Results H G := by
  filter_upwards [ready.{u},sequence_data.{u},list_data.{u},bit_names.{u}]
    with M k q b t H G m l x a
  have r := realize_all l (k G) q.1 q.2
  exact ⟨r,coded_groups l (k G) r,diagram_values l (k G) b.1 t r x.2.2.1,
    dom_mem l b.1,four_lists l r b (k G) a⟩

end IU1796.OrdinaryGroups

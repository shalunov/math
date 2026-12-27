import CountableBasis1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open InvariantsUniversality.ModelHistory

/-- Data in the ordinary extension, with equality of sets understood extensionally. -/
structure OrdinaryGroup (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) : Prop where
  code : read H (pack D) ∈ extension H
  decode : (read H (pack D)).Equiv (pairSet (car H D) (pairSet (read H D.unit)
    (pairSet (read H (multGraph D)) (read H (graph D.U)))))
  one : read H D.unit ∈ extension H
  square : read H (Internal.product D.carrier D.carrier) ∈ extension H
  labels : axisSet M Label.{u} ∈ extension H
  indexing : Indexed H D
  ops : MapsIn H (Internal.product D.carrier D.carrier) D.carrier (multGraph D) ∧
    MapsIn H D.carrier D.carrier (inverseName D) ∧
    MapsIn H (keys C Label.{u}) (Internal.powers D.carrier) (graph D.U)
  group : SetGroup (car H D) (read H D.unit) (read H (Internal.product D.carrier D.carrier))
    (read H (multGraph D)) (read H (inverseName D))
  top : SetTopology (extension H) (car H D) (opens H D)
  generated : Generated (extension H) (car H D) (opens H D) (axisSet M Label.{u})
    (read H (graph D.U)) (read H (multGraph D))
  basis : AtOne (extension H) (read H D.unit) (opens H D) (axisSet M Label.{u})
    (read H (graph D.U))
  separated : HausdorffSet (car H D) (opens H D)
  inv : ContinuousInverse (car H D) (opens H D) (read H (inverseName D))
  mul : ContinuousProduct (car H D) (opens H D) (read H (multGraph D))
  firstCountable : CountableBased D → CountableBase H D
  comm : Commuting D → ∀ x ∈ car H D, ∀ y ∈ car H D, ∀ z,
    MulAt (read H (multGraph D)) x y z ↔ MulAt (read H (multGraph D)) y x z
  laws : ∀ T : Set GroupIdentity, Laws T D →
    Identities (car H D) (read H D.unit) (read H (multGraph D)) (read H (inverseName D)) T

/-- Agreement with the quotient on points, operations, and the topology it generates. -/
structure Corresponds (H : FilterOn M Cube.Condition.{u}) (s : Base G d) : Prop where
  range : Spans (car H D) (fun x : Points G d => pt H x)
  injective : Distinct (fun x : Points G d => pt H x)
  unit : (pt H (1 : Points G d)).Equiv (read H D.unit)
  product : Edges (read H (multGraph D))
    (both (fun x : Points G d => pt H x) (fun y : Points G d => pt H y))
    (fun i => pt H (i.1 * i.2))
  inverse : Edges (read H (inverseName D)) (fun x : Points G d => pt H x) (fun x => pt H x⁻¹)
  neighborhoods : Edges (read H (graph D.U)) (slot (M := M)) (nb H D)
  test : ∀ i, ∀ x : Points G d, pt H x ∈ nb H D i ↔ x ∈ Points.U G d i
  opened : ∀ z : SetObj.{u}, letI := s.basis.topology
    z ∈ opens H D ↔ z ∈ extension H ∧ z ⊆ car H D ∧ IsOpen (pull H G d z)
  refines : Refines H s
  metric : CountableBased D → IsMetric s

def Realization (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) (D : WTests.{u}) :=
  OrdinaryGroup H D ∧ ∃ (d : Local M D) (s : Base G d), Corresponds H s

def RealizesAll (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) :=
  (∀ D, Own M D → Based D → Realization H G D) ∧
    ∀ A, Own M A → Based A → ∀ D, Own M D → Based D →
      (ByMap G D A ↔ ReceivesOrdinary H A D)

theorem realize_all (l : Linked H m) (k : Ready G) (ax : Axis M omegaIndex)
    (q : ∀ D, Own M D → CountableBased D → SequenceData M D) : RealizesAll H G := by
  refine ⟨fun D ho b => ?_,fun _ ha ba _ hd bd => maps_iff l k ha ba hd bd⟩
  obtain ⟨d,s,en,mt,comm,laws,_⟩ := k.interp _ ho b
  have n := k.code D ho
  have r := k.top D ho
  have f := refines l k.move ho s k.int r
  have z := at_one l s b ho n k.index k.int r
  have lab : read H (keys C Label.{u}) = axisSet M Label.{u} := eval_check _ _ _
  refine ⟨?_,d,s,⟨reps l d,unique l d,read_unit l d,prod_edges l d n,inv_edges l d,
    basis_edges l n k.index,fun i x => read_nb l i x,topology_iff l s r,f,mt⟩⟩
  exact ⟨inside l n.packaged,packed l d n k.index,inside l d.one,
    inside l (m.laws.prod _ d.car _ d.car).1,lab ▸ inside l k.index.named,indexed l k.index en,
    operations l d b n k.index,group_laws l d b n k.index,topology_laws l s r k.empty k.forms,
    generated_set l s b n k.index r,z,hausdorff l s r f,inverse_continuous l s r f,
    product_continuous l s r f n,fun h => countable_base l d b ax (q D ho h) n k.index z,
    fun h => abelian l n (comm h),fun T h => identities l n (laws T h)⟩

end IU1796.OrdinaryGroups

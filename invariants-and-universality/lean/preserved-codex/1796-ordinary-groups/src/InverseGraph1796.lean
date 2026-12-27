import ProductGraph1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

variable (l : Linked H m)
include l

theorem inv_edges (d : Local M D) : Edges (read H (inverseName D))
    (fun x : Points G d => pt H x) (fun x => pt H x⁻¹) := by
  have eq (i : D.carrier.idx) (hi : Has M i) (x : Points G d)
      (e : Same G x.raw (D.carrier.item i)) :
      (read H ((inverseName D).item i)).Equiv (pairSet (pt H x) (pt H x⁻¹)) := by
    have h := l.cl.item _ d.car _ hi
    have u := d.inv _ h
    have v : Same G (x⁻¹).raw (D.inv (D.carrier.item i)) :=
      (Points.inv x).trans (G.mono (D.icong _ _) e)
    exact (l.toChart.pair h u).trans (pairSet_congr ((equal l x.owned h).mpr e).symm
      ((equal l (x⁻¹).owned u).mpr v).symm)
  intro z
  rw [read,eval_mem]
  constructor
  · rintro ⟨i,hi,hp,e⟩
    have h := l.cl.item _ d.car i hi
    have t := G.mono (entry_mem D.carrier i) ((l.proj _).mpr hp)
    exact ⟨Points.make d _ h t,e.trans (eq i hi _ (Points.raw_make _ _ _ _))⟩
  · rintro ⟨x,e⟩
    obtain ⟨i,hi,w,t⟩ := l.cl.entry _ d.car _ x.owned G x.full
    exact ⟨i,hi,(l.proj _).mp w,e.trans (eq i hi x t).symm⟩

theorem basis_edges (n : Names M D) (ac : Access G Label.{u}) :
    Edges (read H (graph D.U)) (slot (M := M)) (nb H D) := by
  intro z
  exact (l.graph_mem ac n.family z).trans
    ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨_,i.property,h⟩⟩

def MapsIn (H : FilterOn M Cube.Condition.{u}) (x y f : W.{u}) :=
  read H f ∈ extension H ∧ SetFunction (read H x) (read H y) (read H f) ∧
    read H f ∈ read H (space x y)

theorem maps_in {x y f : W.{u}} (hx : Own M x) (hy : Own M y) (hf : Own M f)
    (u : SetFunction (read H x) (read H y) (read H f)) : MapsIn H x y f :=
  ⟨inside l hf,u,(l.funSpace hx hy _ (inside l hf)).mpr u⟩

theorem operations (d : Local M D) (b : Based D) (n : Names M D) (ac : Access G Label.{u}) :
    MapsIn H (Internal.product D.carrier D.carrier) D.carrier (multGraph D) ∧
    MapsIn H D.carrier D.carrier (inverseName D) ∧
    MapsIn H (keys C Label.{u}) (Internal.powers D.carrier) (graph D.U) := by
  refine ⟨maps_in l (m.laws.prod _ d.car _ d.car).1 d.car n.product
    ((prod_edges l d n).function (product_range l d d)
      ((unique l d).both (unique l d)) (fun _ => (reps l d).mem _)),
    maps_in l d.car d.car n.inverse ((inv_edges l d).function (reps l d) (unique l d)
      (fun _ => (reps l d).mem _)),maps_in l ac.named (m.laws.pow _ d.car).1 (ac.code _ n.family).1 ?_⟩
  have same : read H (keys C Label.{u}) = axisSet M Label.{u} := eval_check _ _ _
  rw [same]
  exact (basis_edges l n ac).function (slot_range M) (slot_unique l ac) (fun i =>
    (l.subsets d.car _ (inside l (d.test _ i.property))).mpr (nb_sub l d b i))

end IU1796.OrdinaryGroups

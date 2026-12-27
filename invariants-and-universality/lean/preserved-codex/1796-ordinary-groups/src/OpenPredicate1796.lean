import InverseGraph1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

/-- A Boolean test on a candidate member of the internal powerset. -/
def testOpen (D : WTests.{u}) (v : W.{u}) :=
  ⨅ x, (mem x D.carrier ⊓ mem x v) ⇨
    ⨆ i, ⨅ y, (mem y D.carrier ⊓ mem y (D.U i)) ⇨ mem (D.prod x y) v

def isLocal (G : Generic M C.{u}) (D : WTests.{u}) (v : W.{u}) :=
  ∀ x, Own M x → In G x D.carrier ∧ In G x v →
    ∃ i, Has M i ∧ ∀ y, Own M y → In G y D.carrier ∧ In G y (D.U i) → In G (D.prod x y) v

def topologyName (D : WTests.{u}) := Internal.cut (Internal.powers D.carrier) (testOpen D)

theorem test_read (D : WTests.{u}) (v : W.{u}) :
    Truth (testOpen D v) (fun _ G => isLocal G D v) :=
  Truth.all fun x => ((Truth.atom (mem x D.carrier)).and (Truth.atom (mem x v))).imp
    (Truth.someS fun i => Truth.all fun y =>
      ((Truth.atom (mem y D.carrier)).and (Truth.atom (mem y (D.U i)))).imp
        (Truth.atom (mem (D.prod x y) v)))

def ReadsOpen (G : Generic M C.{u}) (D : WTests.{u}) :=
  Own M (topologyName D) ∧ ∀ v, Own M v → (G.holds (testOpen D v) ↔ isLocal G D v)

theorem reads_open : ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ D, Own M D → ReadsOpen G D := by
  have r := @test_read.{u}
  unfold Truth at r
  filter_upwards [IU1794.Extension.diagonal fun D =>
    (own (topologyName D)).and (IU1794.Extension.diagonal (r D))] with M k G D hd
  exact ⟨(k _ hd).1,fun v hv => (k _ hd).2 _ hv G⟩

def pull (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) (d : Local M D)
    (z : SetObj.{u}) : Set (Points G d) := {x | pt H x ∈ z}

theorem pulls {z w : SetObj.{u}} (h : z.Equiv w) :
    pull H G d z = pull H G d w := by
  ext
  exact PSet.Mem.congr_right h

theorem generated (s : Base G d) (V : Set (Points G d)) :
    letI := s.basis.topology
    IsOpen V ↔ ∀ x ∈ V, ∃ i, ∀ y ∈ Points.U G d i, x*y ∈ V := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  rw [isOpen_iff_mem_nhds]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← map_mul_left_nhds_one x,Filter.mem_map,s.basis_at.mem_iff]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,fun _ h' => h h'⟩,fun ⟨i,h⟩ => ⟨i,trivial,fun _ h' => h _ h'⟩⟩

theorem local_iff (l : Linked H m) (s : Base G d) {v : W.{u}} (hv : Own M v) :
    letI := s.basis.topology
    isLocal G D v ↔ IsOpen (pull H G d (read H v)) := by
  let _ := s.basis.topology
  rw [generated s]
  constructor
  · intro h x hx
    obtain ⟨i,hi,f⟩ := h _ x.owned ⟨x.full,(member l x.owned hv).mp hx⟩
    refine ⟨⟨i,hi⟩,fun y hy => (member l (x*y).owned hv).mpr ?_⟩
    exact (f _ y.owned ⟨y.full,hy⟩).move (Points.mul x y).symm (reflexive _ _)
  · intro h x hx p
    let X := Points.make d x hx p.1
    have ex : Same G X.raw x := Points.raw_make _ _ _ _
    obtain ⟨i,t⟩ := h X ((member l X.owned hv).mpr (p.2.move ex.symm (reflexive _ _)))
    refine ⟨_,i.property,fun y hy q => ?_⟩
    let Y := Points.make d y hy q.1
    have ey : Same G Y.raw y := Points.raw_make _ _ _ _
    have u := (member l (X*Y).owned hv).mp (t Y (q.2.move ey.symm (reflexive _ _)))
    exact u.move (Points.mul_congr ex ey) (reflexive _ _)

end IU1796.OrdinaryGroups

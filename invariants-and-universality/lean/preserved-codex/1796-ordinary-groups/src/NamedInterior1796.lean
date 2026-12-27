import TraceCut1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def innerTest (D : WTests.{u}) (V x : W.{u}) :=
  ⨆ i, ⨅ y, (mem y D.carrier ⊓ mem y (D.U i)) ⇨ mem (D.prod x y) V

def Interiors (G : Generic M C.{u}) :=
  ∀ D : WTests.{u}, Own M D → ∀ V, Own M V →
    Own M (Internal.cut D.carrier (innerTest D V)) ∧ ∀ x, Own M x →
    (G.holds (innerTest D V x) ↔ ∃ i, Has M i ∧
      ∀ y, Own M y → In G y D.carrier ∧ In G y (D.U i) → In G (D.prod x y) V)

theorem interiors : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Interiors G := by
  have t (D : WTests.{u}) (V x : W.{u}) := Truth.someS fun i => Truth.all fun y =>
    ((Truth.atom (mem y D.carrier)).and (Truth.atom (mem y (D.U i)))).imp
      (Truth.atom (mem (D.prod x y) V))
  unfold Truth at t
  filter_upwards [IU1794.Extension.diagonal fun D => IU1794.Extension.diagonal fun V =>
    (own (Internal.cut D.carrier (innerTest D V))).and (IU1794.Extension.diagonal (t D V))]
    with M u G D hd V hv
  exact ⟨(u _ hd _ hv).1,fun _ hx => (u _ hd _ hv).2 _ hx G⟩

theorem named_interior (l : Linked H m) (s : Base G d) (ho : Own M D) (k : Interiors G)
    {V : SetObj.{u}} (hv : V ∈ extension H) :
    letI := s.basis.topology
    InternalSet H G d (interior (pull H G d V)) := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  obtain ⟨W,hw,e⟩ := (l.toChart.range l.code l.read l.faithful _).mp hv
  obtain ⟨o,u⟩ := k _ ho _ hw
  rw [pulls e]
  refine trace_cut l _ o _ (fun x w h eq => ?_)
  rw [u _ h,mem_interior_iff_mem_nhds,← map_mul_left_nhds_one x,Filter.mem_map,s.basis_at.mem_iff]
  constructor
  · rintro ⟨i,hi,t⟩
    refine ⟨⟨i,hi⟩,trivial,fun y hy => (member l (x*y).owned hw).mpr ?_⟩
    exact (t _ y.owned ⟨y.full,hy⟩).move (Points.mul_congr eq (reflexive _ _)).symm (reflexive _ _)
  · rintro ⟨i,_,t⟩
    refine ⟨_,i.property,fun y hy p => ?_⟩
    let Y := Points.make d y hy p.1
    have ey : Same G Y.raw y := Points.raw_make _ _ _ _
    have yn : Y ∈ Points.U G d i := p.2.move ey.symm (reflexive _ _)
    have v := (member l (x*Y).owned hw).mp (t yn)
    exact v.move (Points.mul_congr eq ey) (reflexive _ _)

theorem named_interior_of (l : Linked H m) (s : Base G d) (ho : Own M D) (k : Interiors G)
    (r : ReadsOpen G D) {S : Set (Points G d)} (w : InternalSet H G d S) :
    letI := s.basis.topology
    ∃ Z ∈ opens H D, pull H G d Z = interior S := by
  let _ := s.basis.topology
  obtain ⟨V,hv,_,rfl⟩ := w
  exact open_of_trace l s r (named_interior l s ho k hv) isOpen_interior

end IU1796.OrdinaryGroups

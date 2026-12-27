import OrdinaryBasis1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def shiftName (D : WTests.{u}) (x : W.{u}) (i : Label.{u}) :=
  Internal.cut D.carrier (fun w => mem (D.prod x w) (D.U i))

def Shifts (M : Hull.{u}) :=
  ∀ D : WTests.{u}, Own M D → ∀ x, Own M x → ∀ i, Has M i → Own M (shiftName D x i)

theorem shifts : ∀ᶠ M in club, Shifts.{u} M :=
  IU1794.Extension.diagonal fun D => IU1794.Extension.diagonal fun x =>
    diagonalS fun i => own (shiftName D x i)

theorem shifted (l : Linked H m) (k : Shifts M) (ho : Own M D) (x : Points G d) (i : ids M) :
    InternalSet H G d {y | x⁻¹ * y ∈ Points.U G d i} := by
  refine trace_cut l (fun w => mem (D.prod (x⁻¹).raw w) (D.U i.val))
    (k _ ho _ (x⁻¹).owned _ i.property) _ ?_
  intro y w _ e
  have g := Points.mul_congr (x := x⁻¹) (y := y) (reflexive _ _) e
  exact ⟨fun t => In.move t g.symm (reflexive _ _),fun t => In.move t g (reflexive _ _)⟩

def Refines (H : FilterOn M Cube.Condition.{u}) (s : Base G d) :=
  letI := s.basis.topology
  ∀ x : Points G d, ∀ V ∈ 𝓝 x, ∃ O ∈ opens H D, pt H x ∈ O ∧ pull H G d O ⊆ V

theorem generic_refine {X I : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (B : I → Set X) (b : (𝓝 (1 : X)).HasBasis (fun _ : I => True) B)
    (x : X) (V : Set X) (hv : V ∈ 𝓝 x) :
    ∃ i, x ∈ interior {y | x⁻¹*y ∈ B i} ∧ interior {y | x⁻¹*y ∈ B i} ⊆ V := by
  rw [← map_mul_left_nhds_one x,Filter.mem_map,b.mem_iff] at hv
  obtain ⟨i,_,h⟩ := hv
  refine ⟨i,?_,interior_subset.trans ?_⟩
  · rw [mem_interior_iff_mem_nhds,← map_mul_left_nhds_one x,Filter.mem_map,b.mem_iff]
    refine ⟨i,trivial,fun y hy => ?_⟩
    change x⁻¹*(x*y) ∈ B i
    rwa [inv_mul_cancel_left]
  · intro y hy
    have t : x*(x⁻¹*y) ∈ V := h (a := x⁻¹*y) hy
    rwa [mul_inv_cancel_left] at t

theorem refines (l : Linked H m) (k : Shifts M) (ho : Own M D) (s : Base G d)
    (w : Interiors G) (r : ReadsOpen G D) : Refines H s := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  intro x V hv
  obtain ⟨i,t,b⟩ := generic_refine _ s.basis_at x V hv
  obtain ⟨O,u,e⟩ := named_interior_of l s ho w r (shifted l k ho x i)
  refine ⟨O,u,?_,?_⟩
  · change x ∈ pull H G d O
    rw [e]
    exact t
  · rw [e]
    exact b

theorem open_point (l : Linked H m) (s : Base G d) (r : ReadsOpen G D)
    {O x : SetObj.{u}} (o : O ∈ opens H D) (h : x ∈ O) :
    ∃ i : Points G d, x.Equiv (pt H i) ∧ i ∈ pull H G d O := by
  let _ := s.basis.topology
  obtain ⟨i,e⟩ := (reps l d _).mp (PSet.subset_iff.mp ((topology_iff l s r _).mp o).2.1 h)
  exact ⟨_,e,(PSet.Mem.congr_left e).mp h⟩

end IU1796.OrdinaryGroups

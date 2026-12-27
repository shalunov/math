import NamedInterior1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def AtOne (U E T J B : SetObj.{u}) :=
  ∀ V ∈ U, (∃ O ∈ T, E ∈ O ∧ O ⊆ V) ↔
    ∃ i ∈ J, ∃ W, pairSet i W ∈ B ∧ W ⊆ V

def Generated (U X T J B R : SetObj.{u}) :=
  ∀ O : SetObj.{u}, O ∈ T ↔ O ∈ U ∧ O ⊆ X ∧
    ∀ x ∈ O, ∃ i ∈ J, ∃ V, pairSet i V ∈ B ∧
      ∀ y ∈ V, ∀ z, MulAt R x y z → z ∈ O

theorem at_one (l : Linked H m) (s : Base G d) (b : Based D) (ho : Own M D)
    (n : Names M D) (ac : Access G Label.{u}) (k : Interiors G) (r : ReadsOpen G D) :
    AtOne (extension H) (read H D.unit) (opens H D) (axisSet M Label.{u})
      (read H (graph D.U)) := by
  let _ := s.basis.topology
  intro V _
  constructor
  · rintro ⟨O,hO,t,w⟩
    have u := (topology_iff l s r O).mp hO
    have e : (1 : Points G d) ∈ pull H G d O := (PSet.Mem.congr_left (read_unit l d)).mpr t
    obtain ⟨i,_,f⟩ := s.basis_at.mem_iff.mp (u.2.2.mem_nhds e)
    refine ⟨_,(slot_range M).mem i,nb H D i,?_,subset_of_pull l (d := d) (nb_sub l d b i) ?_⟩
    · exact (basis_edges l n (m := m) ac _).mpr ⟨i,.refl _⟩
    intro x hx
    exact PSet.subset_iff.mp w (f ((read_nb l i x).mp hx))
  · rintro ⟨i,hi,W,p,v⟩
    obtain ⟨j,h⟩ := (basis_edges l n ac _).mp p
    have e := (groundPair_inj h).2
    have f : pull H G d (nb H D j) = Points.U G d j := Set.ext fun x => read_nb l j x
    have w := named_interior l s ho k (inside l (d.test _ j.property))
    obtain ⟨O,g,c⟩ := open_of_trace l s r w isOpen_interior
    change pull H G d O = interior (pull H G d (nb H D j)) at c
    rw [f] at c
    refine ⟨O,g,(PSet.Mem.congr_left (read_unit l d)).mp ?_,
      subset_of_pull l (d := d) ((topology_iff l s r _).mp g).2.1 ?_⟩
    · change (1 : Points G d) ∈ pull H G d O
      rw [c,mem_interior_iff_mem_nhds]
      exact s.basis_at.mem_of_mem (i := j) trivial
    · intro x hx
      rw [c] at hx
      exact PSet.subset_iff.mp v ((PSet.Mem.congr_right e).mpr ((read_nb l j x).mpr
        (interior_subset hx)))

theorem generated_set (l : Linked H m) (s : Base G d) (b : Based D) (n : Names M D)
    (ac : Access G Label.{u}) (r : ReadsOpen G D) :
    Generated (extension H) (car H D) (opens H D) (axisSet M Label.{u})
      (read H (graph D.U)) (read H (multGraph D)) := by
  intro O
  rw [topo_generated l s r]
  refine and_congr_right fun _ => and_congr_right fun sub => ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨i,e⟩ := (reps l d x).mp (PSet.subset_iff.mp sub hx)
    obtain ⟨j,u⟩ := h i ((PSet.Mem.congr_left e).mp hx)
    refine ⟨_,(slot_range M).mem j,_,(basis_edges l n ac _).mpr ⟨j,.refl _⟩,?_⟩
    intro y hy z hz
    obtain ⟨w,t⟩ := (reps l d y).mp (PSet.subset_iff.mp (nb_sub l d b j) hy)
    exact (PSet.Mem.congr_left ((mul_at l n e t _).mp hz)).mpr
      (u w ((PSet.Mem.congr_left t).mp hy))
  · intro h x hx
    obtain ⟨_,_,_,p,u⟩ := h _ hx
    obtain ⟨j,e⟩ := (basis_edges l n ac _).mp p
    exact ⟨j,fun y hy => u _ ((PSet.Mem.congr_right (groundPair_inj e).2).mpr hy)
      _ (prod_at l n x y)⟩

end IU1796.OrdinaryGroups

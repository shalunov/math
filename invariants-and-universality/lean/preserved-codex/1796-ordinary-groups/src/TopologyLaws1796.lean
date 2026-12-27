import RelativeSubsets1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def SetTopology (U X T : SetObj.{u}) :=
  X ∈ U ∧ T ∈ U ∧ (∀ O ∈ T, O ⊆ X) ∧ X ∈ T ∧ (∅ : SetObj.{u}) ∈ T ∧
  (∀ Y ∈ T, ∀ Z ∈ T, ∃ O ∈ T, ∀ z : SetObj.{u}, z ∈ O ↔ z ∈ Y ∧ z ∈ Z) ∧
  ∀ Y ∈ U, Y ⊆ T → ∃ O ∈ T, ∀ z : SetObj.{u}, z ∈ O ↔ ∃ V ∈ Y, z ∈ V

theorem empty_inside (l : Linked H m) (e : Own M (∅ : PSet.{u})) :
    (∅ : SetObj.{u}) ∈ extension H := by
  have b := PSet.subset_iff.mp (l.toChart.base_in l.code)
  refine b ((base_mem _).mpr ⟨_,e,?_⟩)
  apply PSet.Mem.ext
  intro z
  rw [old_mem]
  exact ⟨fun t => (PSet.notMem_empty _ t).elim,fun ⟨i,_,_⟩ => nomatch i⟩

theorem topology_laws (l : Linked H m) (s : Base G d) (r : ReadsOpen G D)
    (e : Own M (∅ : PSet.{u})) (v : Available G) : SetTopology (extension H) (car H D) (opens H D) := by
  let _ := s.basis.topology
  have u := inside l d.car
  have w := inside l r.1
  have q := topology_iff l s r
  have sub (Y) (hy : Y ∈ opens H D) := (q _).mp hy
  refine ⟨u,w,fun _ hy => (sub _ hy).2.1,(q _).mpr ⟨u,le_rfl,?_⟩,
    (q _).mpr ⟨empty_inside l e,?_,?_⟩,?_,?_⟩
  · have c : pull H G d (car H D) = Set.univ := Set.eq_univ_of_forall (reps l d).mem
    rw [c]; exact isOpen_univ
  · exact PSet.subset_iff.mpr fun _ h => (PSet.notMem_empty _ h).elim
  · have c : pull H G d ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ => PSet.notMem_empty _
    rw [c]; exact isOpen_empty
  · intro Y hy Z hz
    obtain ⟨O,ho,c⟩ := form_meet l v (sub _ hy).1 (sub _ hz).1
    have eq : pull H G d O = pull H G d Y ∩ pull H G d Z := Set.ext fun _ => c _
    refine ⟨O,(q _).mpr ⟨ho,PSet.subset_iff.mpr fun _ h =>
      PSet.subset_iff.mp (sub _ hy).2.1 ((c _).mp h).1,?_⟩,c⟩
    rw [eq]
    exact (sub _ hy).2.2.inter (sub _ hz).2.2
  · intro Y hy h
    obtain ⟨O,ho,c⟩ := form_union l v u hy
    have op (V) (hv : V ∈ Y) := sub V (PSet.subset_iff.mp h hv)
    have eq (z : SetObj.{u}) : z ∈ O ↔ ∃ V ∈ Y, z ∈ V := by
      rw [c]
      exact and_iff_right_of_imp fun ⟨V,hv,mz⟩ => PSet.subset_iff.mp (op _ hv).2.1 mz
    refine ⟨O,(q _).mpr ⟨ho,PSet.subset_iff.mpr fun _ e' => ((c _).mp e').1,?_⟩,eq⟩
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V,hv,hx'⟩ := (eq _).mp hx
    exact mem_of_superset ((op _ hv).2.2.mem_nhds hx') fun _ hz => (eq _).mpr ⟨_,hv,hz⟩

end IU1796.OrdinaryGroups

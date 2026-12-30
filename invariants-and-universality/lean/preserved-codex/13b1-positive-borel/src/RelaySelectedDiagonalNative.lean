import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem SelectedCoordinates.start {ℓ K I O N D P X : M.obj}
    (c : SelectedCoordinates M ℓ K I O N D P X) : M.mem M.empty I := by
  have em : M.Map M.empty M.empty ℓ :=
    ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
  exact (c.members _).mpr ⟨⟨_,M.laws.infinity.1.1,LevyGraph.of_map em⟩,
    fun _ _ _ h _ => (M.laws.empty_spec _ h).elim⟩

theorem SelectedCoordinates.start_le {ℓ K I O N D P X i : M.obj}
    (c : SelectedCoordinates M ℓ K I O N D P X) (ii : M.mem i I) :
    M.atPair O M.empty i := by
  apply (c.compare _ _ c.start ii).mpr
  rintro _ ⟨_,h⟩
  exact (M.laws.empty_spec _ h).elim

/-- Compose the empty-support diagonal with its map into the limit.
Every other support gives the same value on any constant representative. -/
theorem actual_selected_diagonal {ℓ K I O N D P F X A L J Q S T C B : M.obj}
    (tx : M.isTrans X) (a0 : ∃ b, M.mem b A)
    (seeds : SelectedShortSeeds M ℓ K I O N D P F X)
    (d : SelectedDiagram M X I O D P F A L J Q S)
    (mt : ActualDirectedLimitMount M I O L J T C B) :
    ∃ f, Elementary M A T f ∧ ∀ i, M.mem i I → ∀ g x, M.mem x A →
      SeedConstant M (M.app D i) A g x →
      M.app f x = M.app (M.app B i) (M.app (M.app Q i) g) := by
  have c := seeds.coordinates
  have base := c.start
  have bd i (ii : M.mem i I) : M.sub (M.app L i) X := tx _ (d.models.2 _ ii).1
  have mount := actual_directed_limit_mount_elementary c.order d.diagram mt d.models bd base
  have q := (d.rows _ base).2
  obtain ⟨j,el,val⟩ := intrinsic_seed_diagonal_elementary (seeds.ultra _ base) a0
    q.stock q.map q.onto q.atomic
  obtain ⟨f,ef,read⟩ := actual_elementary_composition el mount
  refine ⟨f,ef,?_⟩
  intro i ii g x xa cg
  have edge := c.start_le ii
  obtain ⟨k,ar⟩ := d.diagram.arrow _ _ base ii edge
  have km := (d.diagram.admissible _ _ _ base ii edge ar).1
  have code := d.factors _ _ _ base ii edge ar
  obtain ⟨_,_,_,pm,_⟩ := c.read _ _ base ii edge
  have r := (d.rows _ ii).2
  obtain ⟨j',_,val'⟩ := intrinsic_seed_diagonal_elementary (seeds.ultra _ ii) a0
    r.stock r.map r.onto r.atomic
  have factor := actual_selected_anchor_factor q r pm km code val val' x xa
  rw [read _ xa,← mt.commute _ _ _ _ base ii edge ar (el.1.2 _ xa).1,
    factor,val' _ _ xa cg]

end IU13B2.Dyadic.InternalTree.Loom.RankSets

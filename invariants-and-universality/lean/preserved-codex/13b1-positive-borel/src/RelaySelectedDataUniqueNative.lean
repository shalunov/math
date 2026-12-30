import RelaySelectedStrengthComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The two graph bounds may lie in different transitive ranks. -/
private theorem selected_graph_ext {I X X' f f' : M.obj}
    (fm : M.Map f I X) (fm' : M.Map f' I X')
    (read : ∀ s, M.mem s I → M.app f s = M.app f' s) : f = f' := by
  have typed : M.Map f I X' := by
    refine ⟨fm.1,fun s si => ⟨?_,(fm.2 _ si).2⟩⟩
    rw [read _ si]
    exact (fm'.2 _ si).1
  exact M.map_ext typed fm' read

/-- A fixed length bound and base determine all the coordinate data.
The position map is determined by the two labels, and the projections
agree even on tuples with repeated entries. -/
theorem actual_selected_coordinates_unique {ℓ K I O N D P X I' O' N' D' P' X' : M.obj}
    (c : SelectedCoordinates M ℓ K I O N D P X)
    (c' : SelectedCoordinates M ℓ K I' O' N' D' P' X') :
    I = I' ∧ O = O' ∧ N = N' ∧ D = D' ∧ P = P' := by
  have indices : I = I' := M.laws.ext _ _ fun s => (c.members s).trans (c'.members s).symm
  subst I'
  have edges : O = O' := by
    apply M.laws.ext
    intro z
    constructor
    · intro zo
      obtain ⟨s,t,si,ti,rfl⟩ := c.edges _ zo
      exact (c'.compare _ _ si ti).mpr ((c.compare _ _ si ti).mp zo)
    · intro zo
      obtain ⟨s,t,si,ti,rfl⟩ := c'.edges _ zo
      exact (c.compare _ _ si ti).mpr ((c'.compare _ _ si ti).mp zo)
  subst O'
  have lengths : N = N' := by
    apply M.map_ext c.lengths c'.lengths
    intro s si
    have m := c.labels _ si
    have m' := c'.labels _ si
    exact M.laws.ext _ _ fun i =>
      ⟨fun ii => (pair_domain m' (m.2 i ii).2).1,
       fun ii => (pair_domain m (m'.2 i ii).2).1⟩
  subst N'
  have domains : D = D' := by
    apply selected_graph_ext c.domains c'.domains
    intro s si
    exact M.laws.ext _ _ fun u => (c.stock _ si u).trans (c'.stock _ si u).symm
  subst D'
  refine ⟨rfl,rfl,rfl,rfl,selected_graph_ext c.projections c'.projections ?_⟩
  intro z zo
  obtain ⟨s,t,si,ti,rfl⟩ := c.edges _ zo
  obtain ⟨r,rm,pos,pm,proj⟩ := c.read _ _ si ti zo
  obtain ⟨r',rm',pos',pm',proj'⟩ := c'.read _ _ si ti zo
  have same : r = r' := by
    apply M.map_ext rm rm'
    intro i ii
    exact map_at rm ((pos _ _).mpr ((pos' _ _).mp (rm'.2 _ ii).2))
  subst r'
  apply M.map_ext pm pm'
  intro u ut
  have um := (c.stock _ ti _).mp ut
  have vm := (c.stock _ si _).mp (pm.2 _ ut).1
  have vm' := (c.stock _ si _).mp (pm'.2 _ ut).1
  exact M.map_ext vm vm' fun _ ii =>
    (seed_pull_function_read rm um vm (proj _ _ (pm.2 _ ut).2) ii).trans
      (seed_pull_function_read rm um vm' (proj' _ _ (pm'.2 _ ut).2) ii).symm

/-- For the same issuing map the selected measure roster is unique as
an internal graph, independently of the ambient bounds of the two choices. -/
theorem actual_selected_data_unique {ℓ K I O N D P X I' O' N' D' P' X' j F F' : M.obj}
    (c : SelectedCoordinates M ℓ K I O N D P X)
    (c' : SelectedCoordinates M ℓ K I' O' N' D' P' X')
    (fm : M.Map F I X) (fm' : M.Map F' I' X')
    (sec : ∀ s, M.mem s I → SeedSection M j (M.app D s) s (M.app F s))
    (sec' : ∀ s, M.mem s I' → SeedSection M j (M.app D' s) s (M.app F' s)) :
    I = I' ∧ O = O' ∧ N = N' ∧ D = D' ∧ P = P' ∧ F = F' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := actual_selected_coordinates_unique c c'
  exact ⟨rfl,rfl,rfl,rfl,rfl,selected_graph_ext fm fm'
    (fun _ si => (sec _ si).unique (sec' _ si))⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

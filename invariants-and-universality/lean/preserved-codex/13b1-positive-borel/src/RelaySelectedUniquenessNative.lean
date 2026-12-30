import RelaySelectedDataUniqueNative
import RelaySelectedMountUniqueNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Arrows only have to agree on actual support inclusions. The
underlying relations can differ on irrelevant ordered pairs. -/
theorem actual_selected_diagram_unique
    {X I O D P F A L J Q S T C B L' J' Q' S' T' C' B' : M.obj}
    (dr : CodedDirected M I O)
    (d : SelectedDiagram M X I O D P F A L J Q S)
    (d' : SelectedDiagram M X I O D P F A L' J' Q' S')
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (mt' : ActualDirectedLimitMount M I O L' J' T' C' B')
    (tx : M.isTrans T) (ty : M.isTrans T') :
    S = S' ∧ L = L' ∧ Q = Q' ∧ T = T' ∧ B = B' ∧
    ∀ s t g, M.mem s I → M.mem t I → M.atPair O s t →
      (StageArrow M J s t g ↔ StageArrow M J' s t g) := by
  have eq i (ii : M.mem i I) := actual_selected_row_unique (d.rows _ ii).1 (d'.rows _ ii).1
    (d.rows _ ii).2 (d'.rows _ ii).2
  have stocks := M.map_ext d.stocks d'.stocks fun _ ii => (eq _ ii).1
  have models := M.map_ext d.models d'.models fun _ ii => (eq _ ii).2.1
  have quotients := M.map_ext d.quotients d'.quotients fun _ ii => (eq _ ii).2.2
  subst L' S' Q'
  have same s t g (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t) :
      StageArrow M J s t g ↔ StageArrow M J' s t g := by
    have uniq f g (ff : StageArrow M J s t f) (gg : StageArrow M J' s t g) :=
      seed_factor_code_unique (d.factors _ _ _ si ti st ff) (d'.factors _ _ _ si ti st gg)
        (d.diagram.admissible _ _ _ si ti st ff).1 (d'.diagram.admissible _ _ _ si ti st gg).1
    constructor
    · intro gg
      obtain ⟨k,kk⟩ := d'.diagram.arrow _ _ si ti st
      exact (uniq _ _ gg kk).symm ▸ kk
    · intro gg
      obtain ⟨k,kk⟩ := d.diagram.arrow _ _ si ti st
      exact (uniq _ _ kk gg) ▸ kk
  have mt'' : ActualDirectedLimitMount M I O L J T' C' B' :=
    ⟨mt'.maps,mt'.stage,fun _ _ _ _ si ti st ar =>
       mt'.commute _ _ _ _ si ti st ((same _ _ _ si ti st).mp ar),mt'.cover⟩
  obtain ⟨te,be⟩ := actual_selected_mount_unique dr d.diagram mt mt'' tx ty
  exact ⟨rfl,rfl,rfl,te,be,same⟩

/-- The issuer and the short support bound fix the actual successor
and arrow, even if the two constructions make independent choices. -/
theorem actual_selected_original_unique
    {X H κ ℓ θ A R Y j I O N D P F L J Q S T C B f
      I' O' N' D' P' F' L' J' Q' S' T' C' B' f' : M.obj}
    (orig : SelectedOriginal M X H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (new : SelectedOriginal M X H κ ℓ θ A R Y j I' O' N' D' P' F' L' J' Q' S' T' C' B' f') :
    T = T' ∧ f = f' ∧ I = I' ∧ O = O' ∧ D = D' ∧ P = P' ∧ F = F' ∧
    S = S' ∧ L = L' ∧ Q = Q' ∧ B = B' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := actual_selected_data_unique orig.seeds.coordinates
    new.seeds.coordinates orig.seeds.filters new.seeds.filters
    (fun _ si => (orig.sections _ si).2) (fun _ si => (new.sections _ si).2)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := actual_selected_diagram_unique orig.seeds.coordinates.order
    orig.diagrams new.diagrams orig.mount new.mount orig.target new.target
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply M.map_ext orig.arrow.1 new.arrow.1
  intro x xa
  have ii := orig.seeds.coordinates.start
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app D M.empty) xa
  exact (orig.constants _ ii _ _ xa cg).trans (new.constants _ ii _ _ xa cg).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets

import RelayAlignedFactorNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

/-- Transport a directed diagram and the very same limit mount. Entries
of the included order and arrow graphs have old coordinates, even where
the order and uniqueness laws are quantified without index bounds. -/
theorem actual_aligned_old_diagram {V M : ZFCModel.{0}} {I O L J T C B X : V.obj}
    (e : Inclusion V M) (dr : CodedDirected V I O)
    (d : ActualDirectedElementaryDiagram V I O L J)
    (mt : ActualDirectedLimitMount V I O L J T C B) (lm : V.Map L I X) :
    CodedDirected M (e.j I) (e.j O) ∧
    ActualDirectedElementaryDiagram M (e.j I) (e.j O) (e.j L) (e.j J) ∧
    ActualDirectedLimitMount M (e.j I) (e.j O) (e.j L) (e.j J) (e.j T) (e.j C) (e.j B) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨lift_map e mt.maps,?_,?_,?_⟩⟩
  · intro i ii
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    exact (e.graph _ _ _).mpr (dr.reflexive _ ai)
  · intro i k l ik kl
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ik
    obtain ⟨b',c,bb,rfl,bc⟩ := actual_inclusion_graph_entry e kl
    obtain rfl := e.inj _ _ bb
    exact (e.graph _ _ _).mpr (dr.transitive _ _ _ ab bc)
  · intro i k ii ki
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨b,bi,rfl⟩ := (e.members _ _).mp ki
    obtain ⟨c,ci,ac,bc⟩ := dr.directed _ _ ai bi
    exact ⟨_,(e.mem _ _).mpr ci,(e.graph _ _ _).mpr ac,(e.graph _ _ _).mpr bc⟩
  · intro i ii
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    rw [lift_app e lm ai]
    exact IU13B1.Large.trans_image e (d.ranks _ ai)
  · intro i k ii ki ik
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨b,bi,rfl⟩ := (e.members _ _).mp ki
    obtain ⟨u,p,eq,pu⟩ := d.arrow _ _ ai bi ((e.graph _ _ _).mp ik)
    exact ⟨_,_,(congrArg e.j eq).trans (e.ordered _ _),(e.graph _ _ _).mpr pu⟩
  · intro i k f ii ki ik ff
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨b,bi,rfl⟩ := (e.members _ _).mp ki
    obtain ⟨u,rfl,uu⟩ := actual_inclusion_known_arrow e ff
    rw [lift_app e lm ai,lift_app e lm bi]
    exact actual_inclusion_elementary e (d.admissible _ _ _ ai bi ((e.graph _ _ _).mp ik) uu)
  · intro i k f g ff gg
    obtain ⟨a,b,u,rfl,rfl,rfl,uu⟩ := actual_inclusion_stage_arrow e ff
    obtain ⟨v,rfl,vv⟩ := actual_inclusion_known_arrow e gg
    exact congrArg e.j (d.unique _ _ _ _ uu vv)
  · intro i k l f g h ii ki li ik kl ff gg hh x xx
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨b,bi,rfl⟩ := (e.members _ _).mp ki
    obtain ⟨c,ci,rfl⟩ := (e.members _ _).mp li
    obtain ⟨u,rfl,uu⟩ := actual_inclusion_known_arrow e ff
    obtain ⟨v,rfl,vv⟩ := actual_inclusion_known_arrow e gg
    obtain ⟨w,rfl,ww⟩ := actual_inclusion_known_arrow e hh
    rw [lift_app e lm ai] at xx
    obtain ⟨y,yy,rfl⟩ := (e.members _ _).mp xx
    have ab := (e.graph _ _ _).mp ik
    have bc := (e.graph _ _ _).mp kl
    have um := (d.admissible _ _ _ ai bi ab uu).1
    have vm := (d.admissible _ _ _ bi ci bc vv).1
    have wm := (d.admissible _ _ _ ai ci (dr.transitive _ _ _ ab bc) ww).1
    rw [lift_app e wm yy,lift_app e um yy,lift_app e vm (um.2 _ yy).1,
      d.cocycle _ _ _ _ _ _ ai bi ci ab bc uu vv ww _ yy]
  · intro i ii
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    rw [lift_app e mt.maps ai,lift_app e lm ai]
    have atom := mt.stage _ ai
    refine ⟨LevyGraph.of_map (lift_map e atom.1.map),?_⟩
    intro x y u v xu yv
    obtain ⟨s,r,rfl,rfl,sr⟩ := actual_inclusion_graph_entry e xu
    obtain ⟨t,q,rfl,rfl,tq⟩ := actual_inclusion_graph_entry e yv
    obtain ⟨same,edge⟩ := atom.2 _ _ _ _ sr tq
    rw [e.mem,e.mem]
    exact ⟨⟨fun h => congrArg e.j (same.mp (e.inj _ _ h)),
      fun h => congrArg e.j (same.mpr (e.inj _ _ h))⟩,edge⟩
  · intro i k f x ii ki ik ff xx
    obtain ⟨a,ai,rfl⟩ := (e.members _ _).mp ii
    obtain ⟨b,bi,rfl⟩ := (e.members _ _).mp ki
    obtain ⟨u,rfl,uu⟩ := actual_inclusion_known_arrow e ff
    rw [lift_app e lm ai] at xx
    obtain ⟨y,yy,rfl⟩ := (e.members _ _).mp xx
    have ab := (e.graph _ _ _).mp ik
    have um := (d.admissible _ _ _ ai bi ab uu).1
    rw [lift_app e mt.maps ai,lift_app e mt.maps bi,lift_app e um yy,
      lift_app e (mt.stage _ bi).1.map (um.2 _ yy).1,lift_app e (mt.stage _ ai).1.map yy,
      mt.commute _ _ _ _ ai bi ab uu yy]
  · intro y yt
    obtain ⟨z,zt,rfl⟩ := (e.members _ _).mp yt
    obtain ⟨a,x,ai,xx,read⟩ := mt.cover _ zt
    refine ⟨e.j a,e.j x,(e.mem _ _).mpr ai,?_,?_⟩
    · rw [lift_app e lm ai]
      exact (e.mem _ _).mpr xx
    · rw [lift_app e mt.maps ai,lift_app e (mt.stage _ ai).1.map xx,read]

end IU13B2.Dyadic.InternalTree.Loom.RankSets

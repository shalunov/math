import RelayAlignedGeneratorsNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

private def AlignedGap (M : ZFCModel.{0}) (L O J i c p v : M.obj) :=
  ∃ g u x y z t, TreeStep M O v i ∧ StageArrow M J v i g ∧
    M.atPair L v u ∧ M.mem x u ∧ M.atPair g x y ∧ M.atPair c y z ∧ M.atPair p y t ∧ z ≠ t

/-- The set of historical stages where the two charts disagree is
internal to M even if the charts themselves are new. -/
theorem actual_aligned_gaps {L O J F U I i : V.obj} {X Y p Q c : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F) (lm : V.Map L V.omega U)
    (sub : V.sub I V.omega) (iw : V.mem i V.omega) (tx : M.isTrans X)
    (pm : M.Map p X Y) (aq : M.atPair p (e.j (V.app L i)) Q)
    (cm : M.Map c (e.j (V.app L i)) Q) :
    ∃ D, M.sub D (e.j I) ∧ ∀ v, V.mem v I → (M.mem (e.j v) D ↔
      ∃ g x, TreeStep V O v i ∧ StageArrow V J v i g ∧ V.mem x (V.app L v) ∧
        M.app c (e.j (V.app g x)) ≠ M.app p (e.j (V.app g x))) := by
  obtain ⟨D,dd⟩ := M.cut (e.j I) (push (e.j L) (push (e.j O) (push (e.j J)
    (push (e.j i) (push c (M.env p)))))) (fun z =>
      AlignedGap M (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0))
    (by unfold AlignedGap TreeStep StageArrow; sets16410)
  change ∀ v, M.mem v D ↔ M.mem v (e.j I) ∧
    AlignedGap M (e.j L) (e.j O) (e.j J) (e.j i) c p v at dd
  refine ⟨D,fun _ dv => ((dd _).mp dv).1,?_⟩
  intro v vi
  have vw := sub _ vi
  rw [dd,and_iff_right ((e.mem _ _).mpr vi)]
  constructor
  · rintro ⟨g,u,x,y,z,t,st,gg,vu,xu,xy,yz,yt,ne⟩
    obtain ⟨g₀,rfl,ff⟩ := actual_inclusion_known_arrow e gg
    rw [← map_at (lift_map e lm) vu,lift_app e lm vw] at xu
    obtain ⟨x₀,xv,rfl⟩ := (e.members _ _).mp xu
    have edge : TreeStep V O v i := st.imp (e.inj _ _) (e.graph _ _ _).mp
    have gm := (orig.admissible _ _ _ vw iw edge ff).1
    rw [← map_at (lift_map e gm) xy,lift_app e gm xv] at yz yt
    exact ⟨g₀,x₀,edge,ff,xv,by rwa [map_at cm yz,map_at pm yt]⟩
  · rintro ⟨g,x,st,gg,xv,ne⟩
    have gm := (orig.admissible _ _ _ vw iw st gg).1
    have hit := gm.2 _ xv
    have yi := (e.mem _ _).mpr hit.1
    have step : TreeStep M (e.j O) (e.j v) (e.j i) :=
      st.imp (congrArg e.j) (e.graph _ _ _).mpr
    obtain ⟨u,rfl,gu⟩ := gg
    exact ⟨e.j g,_,_,_,_,_,step,⟨_,e.ordered _ _,(e.graph _ _ _).mpr gu⟩,
      (e.graph _ _ _).mpr (lm.2 _ vw).2,(e.mem _ _).mpr xv,(e.graph _ _ _).mpr hit.2,
      (cm.2 _ yi).2,(pm.2 _ (tx _ (pair_domain pm aq).1 _ yi)).2,ne⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

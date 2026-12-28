import IU13BNativeMSWeakTraceFields

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_weak_global_relation_retains_stock_shape
    {π H l r I k S C V QMap Tests ST W Y N : M.obj}
    (grid : Grid M π)
    (candidates : ∀ z a, real M z → real M a → Inputs M π l r z a →
      M.mem (M.ordered z a) I)
    (cm : M.Map C S V)
    (stageShape : ∀ t, M.mem t S → ∃ j n z a, WeakStageKey M t j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a)
    (legal : ∀ s j n z a g, M.mem s S → WeakStageKey M s j n z a →
      M.mem g (M.app C s) → GlobalEarlierCandidateTests M I Tests M.omega z a j n g)
    (tests : M.Map Tests I ST)
    (bad : ∀ t, M.mem t I → FailingTests M k (M.app QMap t) W
      (M.app Tests t) (M.app Y t) (M.app N t) M.omega)
    (domain : ∀ z a, real M z → real M a → Inputs M π l r z a →
      ∃ S₀ VS d, M.Map S₀ M.omega VS ∧ M.Map d (M.app QMap (M.ordered z a)) M.omega ∧
      (∀ n, M.mem n M.omega → NumberCut M (M.app QMap (M.ordered z a)) d n (M.app S₀ n)) ∧
      ∀ s j n z' a' g, M.mem s S → WeakStageKey M s j n z' a' → M.mem g (M.app C s) →
        same M n z z' → same M n a a' → M.Map g (M.app S₀ j) k) :
    ∃ U R, (∀ s g, M.mem (M.ordered s g) U ↔ M.mem s S ∧ M.mem g (M.app C s)) ∧
      (∀ u, M.mem u U → ∃ s g, u = M.ordered s g ∧ M.mem s S ∧ M.mem g (M.app C s)) ∧
      M.Rel U U R (WeakLabelRankEdge M) ∧ InternallyWellFounded M U R := by
  obtain ⟨U,R,uRead,uShape,r⟩ := actual_weak_global_rank_stock cm
  refine ⟨U,R,uRead,uShape,r,?_⟩
  classical
  by_contra no
  obtain ⟨B,P,sub,pm,edge⟩ := internal_descending_sequence no
  have pu : M.Map P M.omega U := ⟨pm.1,fun j jw => ⟨sub _ (pm.2 _ jw).1,(pm.2 _ jw).2⟩⟩
  obtain ⟨K,key⟩ := M.cartesian S (M.sUnion V)
  have pk : M.Map P M.omega K := ⟨pm.1,fun j jw => by
    obtain ⟨s,g,e,ss,gC⟩ := uShape _ (pu.2 _ jw).1
    exact ⟨(key _).mpr ⟨_,_,ss,(M.laws.union_spec _ _).mpr ⟨_,(cm.2 _ ss).1,gC⟩,e⟩,(pm.2 _ jw).2⟩⟩
  obtain ⟨F,fm,fR⟩ := actual_pair_component_map .left key pk
  obtain ⟨G,gm,gR⟩ := actual_pair_component_map .right key pk
  have fg j (jw : M.mem j M.omega) :
      M.app P j = M.ordered (M.app F j) (M.app G j) ∧ M.mem (M.app G j) (M.app C (M.app F j)) := by
    obtain ⟨s,g,e,ss,gC⟩ := uShape _ (pu.2 _ jw).1
    rw [show M.app F j = s from fR _ _ _ jw e,show M.app G j = g from gR _ _ _ jw e]
    exact ⟨e,gC⟩
  obtain ⟨J,L,Z,A,jm,lm,zm,am,stage⟩ := exact_weak_candidate_stage_projection fm stageShape
  have rDom {x y} (h : M.atPair R x y) : M.mem x U ∧ M.mem y U := by
    obtain ⟨a,b,au,bu,e⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨au,bu⟩
  have rTrans x y z (a : M.atPair R x y) (b : M.atPair R y z) : M.atPair R x z := by
    obtain ⟨s,t,g,h,ex,ey,st,gh⟩ := (r.2 _ _ (rDom a).1 (rDom a).2).mp a
    obtain ⟨u,s',f,g',ey',ez,us,fg⟩ := (r.2 _ _ (rDom b).1 (rDom b).2).mp b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (ey'.symm.trans ey)
    have tS := ((uRead _ _).mp (ex ▸ (rDom a).1)).1
    exact (r.2 _ _ (rDom a).1 (rDom b).2).mpr ⟨_,_,_,_,ex,ez,
      earlier_weak_candidate_trans (stageShape _ tS) us st,fun a h => gh _ (fg _ h)⟩
  have all := internal_order_descent_all pu rTrans edge
  have parts j (jw : M.mem j M.omega) i (ij : M.mem i j) :
      M.mem (M.app J i) (M.app J j) ∧ M.mem (M.app L i) (M.app L j) ∧
        same M (M.app L i) (M.app Z i) (M.app Z j) ∧
        same M (M.app L i) (M.app A i) (M.app A j) ∧ M.sub (M.app G i) (M.app G j) := by
    have iw := M.omega_ord.1 _ jw _ ij
    obtain ⟨s,t,g,g',ex,ey,p,q⟩ := (r.2 _ _ (pu.2 _ jw).1 (pu.2 _ iw).1).mp (all _ jw _ ij)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (ex.symm.trans (fg _ jw).1)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (ey.symm.trans (fg _ iw).1)
    obtain ⟨j',n,z,a,k,m,z',a',ps,pt,hj,hn,hz,ha⟩ := p
    obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique ps (stage _ iw).1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique pt (stage _ jw).1
    exact ⟨hj,hn,hz,ha,q⟩
  have inj {D : M.obj} (h : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      M.mem (M.app D i) (M.app D j)) : M.InjOn D M.omega := by
    intro a b aw bw e
    rcases M.omega_ord.2.2 _ _ aw bw with rfl | ab | ba
    · rfl
    · exact (not_self M _ (e ▸ h _ bw _ ab)).elim
    · exact (not_self M _ (e.symm ▸ h _ aw _ ba)).elim
  refine weak_global_cofinal_trace_impossible grid candidates jm (inj fun j jw i ij => (parts _ jw _ ij).1)
    lm (inj fun j jw i ij => (parts _ jw _ ij).2.1) zm am gm tests
    (fun i iw => ⟨(stage _ iw).2,legal _ _ _ _ _ _ (fm.2 _ iw).1 (stage _ iw).1 (fg _ iw).2⟩)
    (fun j jw i ij => (parts _ jw _ ij).2.2) bad ?_
  intro z a zr ar inp pref
  obtain ⟨S₀,V₀,d,sm,dm,nc,read⟩ := domain _ _ zr ar inp
  refine ⟨S₀,V₀,d,sm,dm,nc,fun i iw => ?_⟩
  exact read _ _ _ _ _ _ (fm.2 _ iw).1 (stage _ iw).1 (fg _ iw).2 (pref _ iw).1 (pref _ iw).2

end IU13B1.NativeProjection

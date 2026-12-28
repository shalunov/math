import RelayProjectionFamilyRebaseNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private def FamilyAmalgamThrough (V : ZFCModel.{0}) (j Len Words ell Stock w : V.obj) :=
  ∃ k Z Q, V.mem k w ∧ SupportMap V Z k ell ∧ SupportMap V Q j Stock ∧
    ProjectedFamily V j Len Words Q k Z

/-- Every internally coded family of internally finite ordinal seeds
indexed by an arbitrary model-natural length has a common finite
support. Its entire projection family is model-coded as well. -/
theorem all_internal_finite_seeds_amalgam
    {n Len Words ell U : V.obj}
    (nn : V.mem n V.omega) (lm : V.Map Len n V.omega) (wm : V.Map Words n U)
    (rows : ∀ i, V.mem i n → V.Map (V.app Words i) (V.app Len i) ell) :
    ∃ k Z Q P, V.mem k V.omega ∧ V.Map Z k ell ∧
      V.Product V.omega V.omega P ∧ V.Map Q n (V.power P) ∧
      ProjectedFamily V n Len Words Q k Z := by
  obtain ⟨P,prod⟩ := V.cartesian V.omega V.omega
  have all : ∀ j, V.mem j V.omega →
      (∃ b, b = V.succ n ∧ V.mem j b) →
      FamilyAmalgamThrough V j Len Words ell (V.power P) V.omega := by
    refine V.induct (push n (push Len (push Words (push ell (push (V.power P) (V.env V.omega))))))
      (fun z => (∃ b, b = V.succ (z 1) ∧ V.mem (z 0) b) →
        FamilyAmalgamThrough V (z 0) (z 2) (z 3) (z 4) (z 5) (z 6)) (by
        unfold FamilyAmalgamThrough SupportMap ProjectedFamily ComposedGraph
        apply ZFCModel.D.imp
        · apply ZFCModel.D.some
          apply ZFCModel.D.both
          · apply ZFCModel.D.succEq
          · sets16410
        · sets16410) ?_ ?_
    · intro _
      have eZ : V.Map V.empty V.empty ell :=
        ⟨fun w h => (V.laws.empty_spec _ h).elim,fun w h => (V.laws.empty_spec _ h).elim⟩
      have eQ : V.Map V.empty V.empty (V.power P) :=
        ⟨fun w h => (V.laws.empty_spec _ h).elim,fun w h => (V.laws.empty_spec _ h).elim⟩
      exact ⟨V.empty,V.empty,V.empty,V.laws.infinity.1.1,supportMap_iff.mpr eZ,
        supportMap_iff.mpr eQ,fun _ h => (V.laws.empty_spec _ h).elim⟩
    · intro j jj ih jm
      change (∃ b, b = V.succ n ∧ V.mem (V.succ j) b) at jm
      obtain ⟨_,rfl,jm⟩ := jm
      have jn : V.mem j n :=
        ((V.mem_succ _ _).mp jm).elim
          (fun j' => (ord_mem V.omega_ord nn).1 _ j' _ (at_top _ _))
          (fun j' => j' ▸ at_top V j)
      obtain ⟨k,Z,Q,kk,Zs,Qs,old⟩ := ih ⟨_,rfl,below_top jn⟩
      have km := supportMap_iff.mp Zs
      have qm := supportMap_iff.mp Qs
      have len := (lm.2 _ jn).1
      obtain ⟨k',Z',p,q,k'ω,zm,pm,qm',oldZ,newZ⟩ :=
        internal_finite_seed_amalgam kk len km (rows _ jn)
      have ksub := V.omega_ord.1 _ k'ω
      obtain ⟨Q',r,rebased⟩ := rebase_projected_family lm old qm pm oldZ prod ksub
      have qp : V.mem q (V.power P) := (V.laws.power_spec _ _).mpr (by
        intro w qw
        obtain ⟨i,il,rfl⟩ := qm'.1 _ qw
        exact (prod _).mpr ⟨i,_,V.omega_ord.1 _ len _ il,ksub _ (qm'.2 _ il).1,rfl⟩)
      obtain ⟨F,fm,last,stays⟩ := gstar_append r qp
      refine ⟨k',Z',F,k'ω,supportMap_iff.mpr zm,supportMap_iff.mpr fm,?_⟩
      intro x xj
      rcases (V.mem_succ _ _).mp xj with lt|rfl
      · obtain ⟨l,z,b,ll,ww,qb,bs,bc⟩ := rebased _ lt
        have same := (stays _ lt).trans (map_at r qb)
        exact ⟨l,z,b,ll,ww,same.symm ▸ (fm.2 _ xj).2,bs,bc⟩
      · exact ⟨_,_,q,(lm.2 _ jn).2,(wm.2 _ jn).2,last ▸ (fm.2 _ xj).2,
          supportMap_iff.mpr qm',newZ⟩
  obtain ⟨k,Z,Q,kk,z,q,proj⟩ := all _ nn ⟨_,rfl,at_top _ _⟩
  exact ⟨k,Z,Q,P,kk,supportMap_iff.mp z,prod,supportMap_iff.mp q,proj⟩

end IU13B2.Dyadic.InternalTree.Loom

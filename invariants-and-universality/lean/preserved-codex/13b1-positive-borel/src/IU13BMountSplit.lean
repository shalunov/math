import IU13BMountPairs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x a A : M.obj}

private def Coord (M : ZFCModel.{0}) (b : Bool) (X u i y : M.obj) :=
  ∃ z, M.mem z X ∧ graphIn M X u i z ∧ ∃ w, M.mem w X ∧
    if b then OrderedIn M X z y w else OrderedIn M X z w y

private theorem coord_test (M : ZFCModel.{0}) (b : Bool) : AdmittedTest M (Coord M b) := by
  have e := graphIn_adm M 2 4 0 (by decide) (by decide) (by decide)
  cases b
  · exact (e.and ((ordered_test M 0 1 5 (by decide) (by decide) (by decide)).some 1)).some 0
  exact (e.and ((ordered_test M 0 5 1 (by decide) (by decide) (by decide)).some 1)).some 0

private theorem project_coord (h : Local M Q) (b : Bool) (aq : M.mem A Q)
    (dq : M.mem D Q) (xq : M.mem x Q) (mx : M.Map x D Q)
    (pairs : ∀ i, M.mem i D → ∃ u v, M.mem u A ∧ M.mem v A ∧ M.app x i = M.ordered u v) :
    ∃ f, M.mem f Q ∧ M.Map f D Q ∧ ∀ i, M.mem i D → ∀ u v, M.app x i = M.ordered u v →
      M.app f i = if b then u else v := by
  obtain ⟨f,fq,m,e⟩ := h.choice _ (coord_test M b) _ dq _ aq _ xq (by
    intro i hi
    obtain ⟨u,v,ua,va,eq⟩ := pairs _ hi
    have y := (mx.2 _ hi).1
    have g := (graphIn_iff h.trans xq (h.trans _ dq _ hi) y).mpr (mx.2 _ hi).2
    have z := (ordered_in_iff h.trans y (h.trans _ aq _ ua) (h.trans _ aq _ va)).mpr eq
    cases b
    · exact ⟨_,va,_,y,g,_,h.trans _ aq _ ua,z⟩
    exact ⟨_,ua,_,y,g,_,h.trans _ aq _ va,z⟩)
  refine ⟨_,fq,⟨m.1,fun _ i => ⟨h.trans _ aq _ (m.2 _ i).1,(m.2 _ i).2⟩⟩,?_⟩
  intro i hi u v eq
  obtain ⟨z,zq,g,w,wq,k⟩ := e _ hi
  have eq' := (map_at mx ((graphIn_iff h.trans xq (h.trans _ dq _ hi) zq).mp g)).symm.trans eq
  have y := h.trans _ aq _ (m.2 _ hi).1
  cases b
  · exact (ordered_inj (M := M) (((ordered_in_iff h.trans zq wq y).mp k).symm.trans eq')).2
  exact (ordered_inj (M := M) (((ordered_in_iff h.trans zq y wq).mp k).symm.trans eq')).1

theorem Local.split (h : Local M Q) (b : Bounds M Q) (dq : M.mem D Q)
    (xq : M.mem x Q) (mx : M.Map x D Q) (pairs : ∀ i, M.mem i D → ∃ u v, M.app x i = M.ordered u v) :
    ∃ f g, M.mem f Q ∧ M.mem g Q ∧ M.Map f D Q ∧ M.Map g D Q ∧
      ∀ i, M.mem i D → M.app x i = M.ordered (M.app f i) (M.app g i) := by
  obtain ⟨B,bq,xb,t⟩ := b _ xq
  have bound i (hi : M.mem i D) : ∃ u v, M.mem u B ∧ M.mem v B ∧ M.app x i = M.ordered u v := by
    obtain ⟨u,v,e⟩ := pairs _ hi
    have z := edge_mem t xb (mx.2 _ hi).2
    rw [e] at z
    have p := t _ z (M.pair u v) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact ⟨u,v,t _ p _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      t _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),e⟩
  obtain ⟨f,fq,m,a⟩ := project_coord h true bq dq xq mx bound
  obtain ⟨g,gq,n,c⟩ := project_coord h false bq dq xq mx bound
  refine ⟨_,_,fq,gq,m,n,?_⟩
  intro i hi
  obtain ⟨u,v,e⟩ := pairs _ hi
  rw [a i hi u v e,c i hi u v e]
  exact e

end IU13B1.Neeman

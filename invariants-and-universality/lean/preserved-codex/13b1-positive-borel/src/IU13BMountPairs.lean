import IU13BMountAtomic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G D f g x a A : M.obj}

private def PairsAt (M : ZFCModel.{0}) (X p i y : M.obj) :=
  ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧ OrderedIn M X p f g ∧
    ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧ graphIn M X f i u ∧ graphIn M X g i v ∧ IsPair M X u v y

private theorem pairs_test (M : ZFCModel.{0}) : AdmittedTest M (PairsAt M) := by
  have k := ((member M 8 5).iff ((equal M 8 6).or (equal M 8 7))).all 8
  have l := (graphIn_adm M 0 4 6 (by decide) (by decide) (by decide)).and
    ((graphIn_adm M 1 4 7 (by decide) (by decide) (by decide)).and k)
  exact (((ordered_test M 2 0 1 (by decide) (by decide) (by decide)).and
    ((l.some 7).some 6)).some 1).some 0

theorem Local.pairs (h : Local M Q) (z : Bounds M Q) (dq : M.mem D Q)
    (fq : M.mem f Q) (gq : M.mem g Q) (mf : M.Map f D Q) (mg : M.Map g D Q) :
    ∃ x, M.mem x Q ∧ M.Map x D Q ∧ ∀ i, M.mem i D → M.app x i = M.pair (M.app f i) (M.app g i) := by
  obtain ⟨B,b,c,t⟩ := z _ (h.pair fq gq)
  have fb := t _ c _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have gb := t _ c _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨U,u,p⟩ := h.powers _ b
  have a := h.ordered fq gq
  obtain ⟨y,yq,m,k⟩ := h.choice _ (pairs_test M) _ dq _ u _ a (by
    intro i h'
    have l := (mf.2 _ h').1
    have r := (mg.2 _ h').1
    have e := h.pair l r
    have iq := h.trans _ dq _ h'
    refine ⟨_,(p _ e).mpr ?_,_,fq,_,gq,(ordered_in_iff h.trans a fq gq).mpr rfl,_,l,_,r,
      (graphIn_iff h.trans fq iq l).mpr (mf.2 _ h').2,(graphIn_iff h.trans gq iq r).mpr (mg.2 _ h').2,
      (isPair_iff h.trans l r e).mpr rfl⟩
    intro w we
    rcases (M.laws.pair_spec _ _ _).mp we with rfl|rfl
    · exact edge_mem t fb (mf.2 _ h').2
    exact edge_mem t gb (mg.2 _ h').2)
  refine ⟨_,yq,⟨m.1,fun _ hi => ⟨h.trans _ u _ (m.2 _ hi).1,(m.2 _ hi).2⟩⟩,?_⟩
  intro i hi
  obtain ⟨_,l,_,r,e,_,q,_,v,x',z',read⟩ := k _ hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans a l r).mp e)
  have iq := h.trans _ dq _ hi
  rw [map_at mf ((graphIn_iff h.trans l iq q).mp x'),map_at mg ((graphIn_iff h.trans r iq v).mp z')]
  exact (isPair_iff h.trans q v (h.trans _ u _ (m.2 _ hi).1)).mp read

theorem Plane.ordered (p : Plane M Q κ Λ E F H T R P G)
    (u : Entry M Q κ Λ E f a) (v : Entry M Q κ Λ E g a)
    (dq : M.mem D Q) (dk : M.sub D κ) (ad : M.atPair E D A) (aa : M.mem a A)
    (mf : M.Map f D Q) (mg : M.Map g D Q) (xq : M.mem x Q) (mx : M.Map x D Q)
    (read : ∀ i, M.mem i D → M.app x i = M.ordered (M.app f i) (M.app g i)) :
    ev M G x a = M.ordered (ev M G f a) (ev M G g a) := by
  obtain ⟨s,sq,ms,sf⟩ := p.loc.pairs p.bounds dq u.1 u.1 mf mf
  obtain ⟨t,tq,mt,tf⟩ := p.loc.pairs p.bounds dq u.1 v.1 mf mg
  have l := p.pair u u sq ms dk ad aa sf
  have r := p.pair u v tq mt dk ad aa tf
  have es : Entry M Q κ Λ E s a := ⟨sq,u.2.1,_,_,⟨dk,LevyGraph.of_map ms⟩,ad,aa⟩
  have et : Entry M Q κ Λ E t a := ⟨tq,u.2.1,_,_,⟨dk,LevyGraph.of_map mt⟩,ad,aa⟩
  have pp := p.pair es et xq mx dk ad aa (by
    intro i hi
    rw [sf _ hi,tf _ hi,read _ hi]
    rfl)
  rw [pp,l,r]
  rfl

end IU13B1.Neeman

import RelayActualFactorCollapseNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

theorem compose_rep_graph {p q r f g h : V.obj}
    (c₁ : ComposedGraph V p q r) (c₂ : ComposedGraph V q f g)
    (c₃ : ComposedGraph V p g h) : ComposedGraph V r f h := by
  intro x z
  constructor
  · intro hx
    obtain ⟨y,p_y,g_z⟩ := (c₃ _ _).mp hx
    obtain ⟨w,q_w,f_z⟩ := (c₂ _ _).mp g_z
    exact ⟨w,(c₁ _ _).mpr ⟨y,p_y,q_w⟩,f_z⟩
  · rintro ⟨w,rw,fz⟩
    obtain ⟨y,py,qw⟩ := (c₁ _ _).mp rw
    exact (c₃ _ _).mpr ⟨y,py,(c₂ _ _).mpr ⟨w,qw,fz⟩⟩

def ProjectedFamily (V : ZFCModel.{0}) (J Len Words Proj k Z : V.obj) :=
  ∀ i, V.mem i J → ∃ n f p,
    V.atPair Len i n ∧ V.atPair Words i f ∧ V.atPair Proj i p ∧
    SupportMap V p n k ∧ ComposedGraph V p Z f

/-- Rebase every old projection in one actual represented internal
family when the common support changes. The new projection family
is one constructively coded model map, not a Lean meta-level family. -/
theorem rebase_projected_family
    {J Big Len Words Proj k Z k' Z' p A : V.obj}
    (lm : V.Map Len Big V.omega)
    (pj : ProjectedFamily V J Len Words Proj k Z)
    (jp : V.Map Proj J A) (pm : V.Map p k k') (project : ComposedGraph V p Z' Z)
    {P : V.obj} (prod : V.Product V.omega V.omega P)
    (kω : V.sub k' V.omega) :
    ∃ Q, V.Map Q J (V.power P) ∧ ProjectedFamily V J Len Words Q k' Z' := by
  obtain ⟨Q,r⟩ := V.relate J (V.power P) (push Proj (V.env p))
    (fun s => ∃ q, V.atPair (s 2) (s 0) q ∧ ComposedGraph V q (s 3) (s 1))
    (by unfold ComposedGraph; sets16410)
  change V.Rel J (V.power P) Q (fun i a => ∃ q, V.atPair Proj i q ∧ ComposedGraph V q p a) at r
  obtain ⟨m,c⟩ := r.map (by
    intro i ii
    obtain ⟨n,f,q,ln,wf,jq,qs,old⟩ := pj _ ii
    have qm := supportMap_iff.mp qs
    obtain ⟨T,pr⟩ := V.cartesian n k'
    obtain ⟨b,bm,_,bq⟩ := internal_compose_graph qm pm pr
    have nω := V.omega_ord.1 _ (pair_domain lm ln).2
    have bP : V.mem b (V.power P) := (V.laws.power_spec _ _).mpr fun u hu => by
      obtain ⟨x,xn,rfl⟩ := bm.1 _ hu
      exact (prod _).mpr ⟨x,_,nω _ xn,kω _ (bm.2 _ xn).1,rfl⟩
    refine ⟨b,bP,⟨q,jq,bq⟩,?_⟩
    rintro a ap ⟨q',jq',aq⟩
    have eq := (map_at jp jq).symm.trans (map_at jp jq')
    subst q'
    apply V.laws.ext
    intro x
    constructor
    · intro xa
      have xx := ((V.laws.power_spec _ _).mp ap) _ xa
      obtain ⟨u,w,_,_,rfl⟩ := (prod _).mp xx
      exact (bq _ _).mpr ((aq _ _).mp xa)
    · intro xb
      obtain ⟨u,_,rfl⟩ := bm.1 _ xb
      exact (aq _ _).mpr ((bq _ _).mp xb))
  refine ⟨Q,m,?_⟩
  intro i ii
  obtain ⟨n,f,q,ln,wf,jq,qs,old⟩ := pj _ ii
  obtain ⟨q',jp',cc⟩ := c _ ii
  have e := (map_at jp jq).symm.trans (map_at jp jp')
  subst q'
  have qm := supportMap_iff.mp qs
  obtain ⟨T,pT⟩ := V.cartesian n k'
  obtain ⟨b,bm,_,spec⟩ := internal_compose_graph qm pm pT
  have read : ∀ x y, V.atPair (V.app Q i) x y ↔ V.atPair b x y :=
    fun x y => (cc x y).trans (spec x y).symm
  have eq : V.app Q i = b := V.laws.ext _ _ (fun p => by
    constructor
    · intro ph
      have pprod := ((V.laws.power_spec _ _).mp (m.2 _ ii).1) _ ph
      obtain ⟨x,y,_,_,rfl⟩ := (prod _).mp pprod
      exact (read _ _).mp ph
    · intro ph
      obtain ⟨x,_,rfl⟩ := bm.1 _ ph
      exact (read _ _).mpr ph)
  have bm' : V.Map (V.app Q i) n k' := eq.symm ▸ bm
  have old' := compose_rep_graph cc project old
  exact ⟨n,f,_,ln,wf,(m.2 _ ii).2,supportMap_iff.mpr bm',old'⟩

end IU13B2.Dyadic.InternalTree.Loom

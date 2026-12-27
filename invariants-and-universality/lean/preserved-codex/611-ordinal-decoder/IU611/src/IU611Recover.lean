import IU611Coding

/-! Recovery by internal foundation on a set of disagreements. This
does not use external well-foundedness of the model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}
variable {p h η ξ c w b u s : M.obj}

theorem differentTags (M : Sets.{u}) [Z : ZF M] : M.two ≠ M.one :=
  fun h => irreflexive M.one ((congrArg (M.mem M.one) h).mp (succMem.mpr (.inr rfl)))

theorem readRoot (hp : PairOrd M p) (ha : M.mem a t) (hb : M.mem b u)
    (hf : Ranked M t r f) (hg : Ranked M u s g) (hξ : M.mem ξ M.omegaOne)
    (hc : Code M p a t f η c) (hd : Code M p b u g ξ c) : f ◃ a = g ◃ b := by
  obtain ⟨h0,h1,h2⟩ := tags M
  have k := (hc _).mpr (.inr (.inl rfl))
  rcases (hd _).mp k with e|e|⟨i,j,hi,hj,_,e⟩
  · exact (nonzero M.empty (hp.2 _ _ _ _ h1 (getVal hf.1 ha) h0 hξ e).1).elim
  · exact (hp.2 _ _ _ _ h1 (getVal hf.1 ha) h1 (getVal hg.1 hb) e).2
  exact (differentTags M (hp.2 _ _ _ _ h1 (getVal hf.1 ha) h2
    (hp.1 _ _ (getVal hg.1 hi) (getVal hg.1 hj)) e).1.symm).elim

theorem readEdge (hp : PairOrd M p) (hb : M.mem b u)
    (hf : Ranked M t r f) (hg : Ranked M u s g) (hξ : M.mem ξ M.omegaOne)
    (hc : Code M p a t f η c) (hd : Code M p b u g ξ c)
    (hi : M.mem i t) (hj : M.mem j t) (ij : M.mem i j) :
    ∃ v w, M.mem v u ∧ M.mem w u ∧ M.mem v w ∧ f ◃ i = g ◃ v ∧ f ◃ j = g ◃ w := by
  obtain ⟨h0,h1,h2⟩ := tags M
  have h := hp.1 _ _ (getVal hf.1 hi) (getVal hf.1 hj)
  have k := (hc _).mpr (.inr (.inr ⟨i,j,hi,hj,ij,rfl⟩))
  rcases (hd _).mp k with e|e|⟨v,w,hv,hw,vw,e⟩
  · exact (nonzero M.one (hp.2 _ _ _ _ h2 h h0 hξ e).1).elim
  · exact (differentTags M (hp.2 _ _ _ _ h2 h h1 (getVal hg.1 hb) e).1).elim
  have e' := (hp.2 _ _ _ _ h2 h h2 (hp.1 _ _ (getVal hg.1 hv) (getVal hg.1 hw)) e).2
  exact ⟨v,w,hv,hw,vw,hp.2 _ _ _ _ (getVal hf.1 hi) (getVal hf.1 hj)
    (getVal hg.1 hv) (getVal hg.1 hw) e'⟩

theorem recover (hp : PairOrd M p) (ha : TC M a t) (hb : TC M b u)
    (hr : WellOrder M r t) (hs : WellOrder M s u)
    (hf : Ranked M t r f) (hg : Ranked M u s g)
    (hη : M.mem η M.omegaOne) (hξ : M.mem ξ M.omegaOne)
    (hc : Code M p a t f η c) (hd : Code M p b u g ξ c) : a = b := by
  have e := readRoot hp ha.1 hb.1 hf hg hξ hc hd
  apply Classical.byContradiction
  intro ne
  let P := fun x => ∃ y, M.mem y u ∧ f ◃ x = g ◃ y ∧ x ≠ y
  have dp : DefPred M P := by
    refine ⟨ex (conj (.mem 0 2) (conj (T.eq (.app 3 1) (.app 4 0)) (neg (.eq 1 0)))),
      push u (push f (env g)),fun x => ?_⟩
    simp [P,eval,push,env]
  obtain ⟨x,hx,⟨y,hy,xy,diff⟩,hm⟩ := minimal dp ha.1 ⟨b,hb.1,e,ne⟩
  apply diff
  apply z.ext
  intro i
  constructor
  · intro hi
    have ht := ha.2.1 _ hx _ hi
    obtain ⟨v,w,hv,hw,vw,iv,xw⟩ := readEdge hp hb.1 hf hg hξ hc hd ht hx hi
    have wy := rankInj hs (fullDown _ _) hg hw hy (xw.symm.trans xy)
    have eq : i = v := Classical.byContradiction (fun k => hm _ ht hi ⟨v,hv,iv,k⟩)
    rw [eq,←wy]
    exact vw
  intro hi
  have hu := hb.2.1 _ hy _ hi
  obtain ⟨v,w,hv,hw,vw,iv,yw⟩ := readEdge hp ha.1 hg hf hη hd hc hu hy hi
  have wx := rankInj hr (fullDown _ _) hf hw hx (yw.symm.trans xy.symm)
  rw [wx] at vw
  have eq : v = i := Classical.byContradiction (fun k => hm _ hv vw ⟨i,hu,iv.symm,k⟩)
  exact eq ▸ vw

theorem tcUnique (h : TC M a t) (k : TC M a u) : t = u :=
  subExt (h.2.2 _ k.1 k.2.1) (k.2.2 _ h.1 h.2.1)

theorem assignedUnique (h0 : GraphOn M h s) (hs : M.mem a s)
    (well : ∀ x, M.mem x s → ∃ t, TC M x t ∧ WellOrder M (M.app h x) t)
    (hb : Assigned M p h a b) (hc : Assigned M p h a c) : b = c := by
  obtain ⟨t,r,f,η,ht,hr,hf,_,hη,hb⟩ := hb
  obtain ⟨u,v,g,ξ,hu,hv,hg,_,hξ,hc⟩ := hc
  obtain ⟨d,k,hk⟩ := well a hs
  have rt := (val h0 hr).2
  have vt := (val h0 hv).2
  have tu := tcUnique ht hu
  have dt := tcUnique k ht
  subst r v u d
  have fg := streamEq hf.1 hg.1 (fun x hx =>
    rankCompatible hk (fullDown _ _) (fullDown _ _) hf hg hx hx)
  subst g
  have eq := z.ext η ξ (fun x => (hη x).trans (hξ x).symm)
  subst ξ
  exact z.ext _ _ (fun x => (hb x).trans (hc x).symm)

theorem codeGraph (hp : PairOrd M p) (hw : IsW M w) (hsc : SubHC M s)
    (h0 : GraphOn M h s)
    (well : ∀ x, M.mem x s → ∃ t, TC M x t ∧ WellOrder M (M.app h x) t) :
    ∃ g, M.Map g s w ∧ (∀ a, M.mem a s → Assigned M p h a (M.app g a)) ∧ M.InjOn g s := by
  have tot (a) (ha : M.mem a s) : ∃ c, M.mem c w ∧ Assigned M p h a c := by
    obtain ⟨t,ht,hr⟩ := well a ha
    obtain ⟨u,hu,k⟩ := hsc a ha
    have tu := tcUnique ht hu
    subst u
    obtain ⟨f,η,hf,hη,hi⟩ := countableRank hr k
    obtain ⟨c,hc,hcode⟩ := codeExists hp hw ht.1 hf hη k
    exact ⟨c,hc,t,_,f,η,ht,h0.2 _ ha,hf,hη,hi,hcode⟩
  obtain ⟨g,hg,k⟩ := makeGraph (assignedDef p h) tot
    (fun _ ha _ _ _ _ => assignedUnique h0 ha well)
  refine ⟨g,hg,k,fun a b ha hb e => ?_⟩
  obtain ⟨t,r,f,η,ht,hr,hf,hη,_,hc⟩ := k a ha
  obtain ⟨u,v,j,ξ,hu,hv,hj,hξ,_,hd⟩ := k b hb
  obtain ⟨d,td,wd⟩ := well _ ha
  obtain ⟨d',td',wd'⟩ := well _ hb
  have rt := (val h0 hr).2
  have vt := (val h0 hv).2
  have dt := tcUnique td ht
  have dt' := tcUnique td' hu
  subst r v d d'
  rw [e] at hc
  exact recover hp ht hu wd wd' hf hj hη hξ hc hd

/-- The entire coding direction. The same pairing is fixed independently
of S and the assignment. Its defining order is maximum, then lexicographic. -/
theorem qhc_two_to_three (hw : IsW M w) (hsc : SubHC M s)
    (h : Simultaneous M s) : M.AtMost s w := by
  obtain ⟨p,_,hp⟩ := canonicalPair (M := M)
  obtain ⟨_,hg,well⟩ := h
  obtain ⟨f,hf,_,hi⟩ := codeGraph hp hw hsc hg well
  exact ⟨f,hf,hi⟩

end IU611

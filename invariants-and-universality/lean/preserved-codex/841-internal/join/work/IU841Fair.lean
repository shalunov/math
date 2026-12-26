import IU841CoinLaw
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {μ L : M}

theorem epsGrid (h : d.Inputs K) (i : NatI h.zf) (t : matchCut d x (grid h i 1).val) :
    d.eps i.val x := by
  obtain ⟨hx,_,f⟩ := (matchIff h).mp t
  have fa : fits h hx.1 (grid h i 1) := f
  have e : dig h.zf hx.1 i = 1 :=
    floorUnique h (grid h i 1) i _ 1 (fa i) ⟨le_rfl,(gridLt h i _ _).mpr (NN.nextGt _)⟩
  have eq (j : NatI h.zf) (ij : i ≤ j) : low h hx.1 j = grid h i 1 := by
    apply le_antisymm (fa j).1
    have l := lowMono h hx ij
    unfold low at l
    rw [e] at l
    exact l
  refine ⟨hx,?_,?_⟩
  · have ip := digitAt h.zf hx.1 i
    rw [e,oneVal] at ip
    exact ip
  · intro n nn inn
    let j : NatI h.zf := ⟨n,nn⟩
    apply (roundStep h hx.1 j).mpr
    have a := (eq j.next (le_trans (show i ≤ j from inn) (NN.nextGt j).le)).trans
      (eq j inn).symm
    unfold low at a
    rw [← gridStep h j] at a
    exact le_antisymm ((gridLe h j.next _ _).mp a.le) ((gridLe h j.next _ _).mp a.ge)

theorem epsilons (h : d.Inputs K) :
    ∀ i, d.N i → ∃ v, d.eps i v := by
  intro i ni
  let j : NatI h.zf := ⟨i,ni⟩
  obtain ⟨x,t,_⟩ := matchBack h (grid h j 1).ok
  exact ⟨x,epsGrid h j t⟩

theorem coinCompletion (h : d.Inputs K) (hp : IU822Internal.borelProbability μ) :
    ∃ m, IU842.law d.z d.w (IU842.allY d.C) m ∧ ∀ a v, ap μ a v → ap m a v := by
  have z := zf842 h.zf
  have lm := coinLaw h hp
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨p,lp,tr⟩ := lawF h c lm
  obtain ⟨q,lq,bq⟩ := z.completedLaw (ad842 h.zf h.ad) c.space lp
  have extends' : ∀ U v, ap p U v → ap q U v := by
    intro U v pv
    have bu := (lp.1.typed pv).1
    obtain ⟨r,ur⟩ := lq.1.val bu.1
    obtain ⟨a,b,ar,br,au,ub⟩ := bq U r ur
    have e := z.antisymm (z.lawMono (z.borelField P) lp ar pv au)
      (z.lawMono (z.borelField P) lp pv br ub)
    exact e ▸ ur
  have meas : ∀ a, IU842.allY d.C a → pulls g (IU842.allY P) a := by
    intro a _
    obtain ⟨U,iv⟩ := z.inverseExists (fn842.mpr c.toGraph) a
    exact ⟨U,iv,invInside c.toGraph iv⟩
  obtain ⟨m,ll,tt⟩ := mapLaw h.zf (z.fullField P) (allNamed h.zf d.C) c.toGraph meas
    (fun _ t => (z.empty _ t).elim) lq
  refine ⟨m,ll,?_⟩
  intro a v av
  have ba := (lm.1.typed av).1
  obtain ⟨U,iu,bu⟩ := borG h c a ba
  have iv := invOther c.toGraph c.toSubset
    (fun x y => (c.reverse _ _).trans (c.forward _ _).symm) ba.1 iu
  exact (tt a U v ba.1 iu).mpr (extends' U v ((tr _ _ _ bu iv).mpr av))

theorem fair (h : d.Inputs K) : ∃ L, d.fair L := by
  obtain ⟨μ,p,_,cyl⟩ := fairBorel h
  obtain ⟨m,lm,ext⟩ := coinCompletion h p.1
  obtain ⟨L,c⟩ := fromCuts h (allNamed h.zf d.C) lm.1
  obtain ⟨u,ou,cu⟩ := (coinProb h p.1).2
  refine ⟨L,(c.prob h ((zf842 h.zf).fullField d.C)).mpr
    ⟨lm,u,ou,ext _ _ cu⟩,?_⟩
  intro n s nn fs
  obtain ⟨a,v,k,ca,av,ik,rv⟩ := cyl n s nn fs
  have mv := ext _ _ av
  obtain ⟨x,mx,_⟩ := matchBack h (lm.1.typed mv).2
  refine ⟨a,x,ca,c.backward h mv mx,epsGrid h ⟨n,nn⟩ ?_⟩
  rw [← rationalGrid h nn ik rv]
  exact mx
end
end IU841.Link

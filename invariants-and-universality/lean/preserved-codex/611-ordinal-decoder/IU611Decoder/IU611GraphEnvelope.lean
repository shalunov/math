import IU611RealCollapseOD

/-! A real-surjective transitive set containing the pattern graph. It is enough to include the actual range of subsets of the ordinal, not the full power set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

theorem allHCTrans (h : AllHC M b) : M.isTrans b := by
  intro x hx y hy
  obtain ⟨t,ht,k⟩ := (h _).mp hx
  obtain ⟨_,g⟩ := tcInside ht.2.1 (ht.2.1 _ ht.1 _ hy)
  exact (h _).mpr ⟨_,g,atMostTrans (subsetInj (g.2.2 _ (ht.2.1 _ ht.1 _ hy) ht.2.1)) k⟩

theorem tcHC (ht : TC M a t) (hc : HC M a) : HC M t := by
  obtain ⟨_,g,k⟩ := hc
  obtain rfl := tcUnique ht g
  obtain ⟨_,q⟩ := tcInside (succTrans ht.2.1)
    (show M.mem t (M.succ t) from succMem.mpr (.inr rfl))
  exact ⟨_,q,atMostTrans (subsetInj (q.2.2 _ (succMem.mpr (.inr rfl))
    (succTrans ht.2.1))) (countableSucc k)⟩

theorem familyEnvelope (hc : Cantor M c) (hs : SubHC M s) (o : M.Ordinal d)
    (sm : RealImage M c d) (hb : M.Map b s (M.power d)) (h : ClosureGraph M s b g) :
    ∃ a, RealImage M c a ∧ M.isTrans a ∧ Square M b a ∧ Square M g a := by
  obtain ⟨u,hu,su⟩ := allHCExists hc
  obtain ⟨v,hv⟩ := rangeExists (graph hb)
  have m : M.Map b s v := ⟨hb.1,fun _ l =>
    ⟨(hv _).mpr ⟨_,l,(hb.2 _ l).2⟩,(hb.2 _ l).2⟩⟩
  have onto : M.Onto b s v := by
    intro y hy
    obtain ⟨_,k,e⟩ := (hv _).mp hy
    exact ⟨_,k,(val (graph hb) e).2.symm⟩
  have sv := (subHCRealImage hc hs).forward m onto
  refine ⟨_,(su.union sm hc).union sv hc,?_,?_,?_⟩
  · intro y hy x hx
    apply joinH.mpr
    left
    apply joinH.mpr
    rcases joinH.mp hy with k|k
    · exact (joinH.mp k).imp (fun l => allHCTrans hu _ l _ hx) (fun l => o.1 _ l _ hx)
    obtain ⟨_,l,rfl⟩ := onto _ k
    exact .inr ((z.power_spec ..).mp (hb.2 _ l).1 _ hx)
  · intro p hp
    obtain ⟨_,k,rfl⟩ := hb.1 _ hp
    exact ⟨_,_,joinH.mpr (.inl (joinH.mpr (.inl ((hu _).mpr (hs _ k))))),
      joinH.mpr (.inr ((hv _).mpr ⟨_,k,(hb.2 _ k).2⟩)),rfl⟩
  intro p hp
  obtain ⟨_,_,_,k,l,e,rfl⟩ := (h _).mp hp
  exact ⟨_,_,joinH.mpr (.inr ((hv _).mpr ⟨_,k,l⟩)),
    joinH.mpr (.inl (joinH.mpr (.inl ((hu _).mpr (tcHC e (hs _ k)))))),rfl⟩

theorem pairEnvelope (hc : Cantor M c) (h : RealImage M c a) :
    ∃ p, RealImage M c p ∧ ∀ t, M.mem t p ↔ ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.pair x y := by
  obtain ⟨p,hp⟩ := separate (M.power a)
    (P:=fun t => ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.pair x y) (by fo)
  have eq (t) : M.mem t p ↔ ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.pair x y := by
    rw [hp]
    apply and_iff_right_of_imp
    rintro ⟨_,_,hx,hy,rfl⟩
    apply (z.power_spec ..).mpr
    intro x h
    rcases (z.pair_spec ..).mp h with rfl|rfl <;> assumption
  obtain ⟨u,k⟩ := productExists a a
  let R := fun i t => ∃ x y, i = M.ordered x y ∧ t = M.pair x y
  refine ⟨p,?_,eq⟩
  apply partialRange (R:=R) (by apply D.binary;unfold R;fo) (h.product h hc k)
  · intro t ht
    obtain ⟨_,_,l,e,rfl⟩ := (eq _).mp ht
    exact ⟨_,(k _).mpr ⟨_,_,l,e,rfl⟩,_,_,rfl,rfl⟩
  rintro _ _ _ _ _ _ ⟨_,_,rfl,rfl⟩ ⟨_,_,e,rfl⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  rfl

theorem squareEnvelope (hc : Cantor M c) (h : RealImage M c a) (tr : M.isTrans a)
    (sq : Square M g a) : ∃ t, RealImage M c t ∧ M.isTrans t ∧ M.mem g t := by
  obtain ⟨u,hu⟩ := productExists a a
  have sg := (h.product h hc hu).sub (a:=g) (fun _ e => (hu _).mpr (sq _ e))
  obtain ⟨p,sp,k⟩ := pairEnvelope hc h
  refine ⟨_,((h.union sp hc).union sg hc).union (imageSingleton hc g) hc,
    ?_,joinH.mpr (.inr (single.mpr rfl))⟩
  intro x hx y hy
  apply joinH.mpr
  left
  apply joinH.mpr
  rcases joinH.mp hx with prev|l
  · left
    apply joinH.mpr
    rcases joinH.mp prev with m|m
    · left
      rcases joinH.mp m with n|n
      · exact tr _ n _ hy
      obtain ⟨_,_,u,v,rfl⟩ := (k _).mp n
      rcases (z.pair_spec ..).mp hy with rfl|rfl <;> assumption
    right
    obtain ⟨_,_,l,r,rfl⟩ := sq _ m
    rcases (z.pair_spec ..).mp hy with rfl|rfl
    · exact (k _).mpr ⟨_,_,l,l,rfl⟩
    exact (k _).mpr ⟨_,_,l,r,rfl⟩
  obtain rfl := single.mp l
  exact .inr hy

theorem patternGraphOD (ad : ADPlus M) (hc : Cantor M c) (hs : SubHC M s) (o : M.Ordinal d)
    (sm : RealImage M c d) (hb : M.Map b s (M.power d)) (h : ClosureGraph M s b g) :
    ∃ u, Ordinals M u ∧ RelativeOD M u u g := by
  obtain ⟨_,k,l,_,r⟩ := familyEnvelope hc hs o sm hb h
  obtain ⟨_,v,t,e⟩ := squareEnvelope hc k l r
  exact realCollapseOD ad hc t v e

theorem injectionOD (ad : ADPlus M) (hc : Cantor M c) (hs : SubHC M s) (o : M.Ordinal d)
    (sm : RealImage M c d) (hb : M.Map b s (M.power d)) :
    ∃ u, Ordinals M u ∧ RelativeOD M u u b := by
  obtain ⟨_,h⟩ := closureGraphExists (graph hb)
  obtain ⟨_,k,l,r,_⟩ := familyEnvelope hc hs o sm hb h
  obtain ⟨_,v,t,e⟩ := squareEnvelope hc k l r
  exact realCollapseOD ad hc t v e

end IU611.L

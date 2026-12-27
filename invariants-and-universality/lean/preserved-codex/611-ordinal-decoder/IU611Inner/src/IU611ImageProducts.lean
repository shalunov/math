import IU611Transport

/-! Shared relations on real images, including all graphs with
domain and codomain such images. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

theorem streamsSmall (h : ∀ f, M.mem f b → Baire M f) : Small M b := by
  obtain ⟨t,ht⟩ := productExists M.omega M.omega
  have le : M.AtMost t M.omega := countableSquare (subsetInj (subRefl _)) (fun _ k => (ht _).mp k)
  have sub : M.sub b (M.power t) := by
    intro x hx
    apply (z.power_spec ..).mpr
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (h x hx).1 _ hy
    exact (ht _).mpr ⟨_,_,hi,((h x hx).2 _ hi).1,rfl⟩
  exact atMostTrans (subsetInj sub) (powersMono le)

theorem twoSub (M : Sets.{u}) [Z : ZF M] : M.sub M.two M.omega :=
  omegaTrans M _ (Z.infinity.1.2 _ (Z.infinity.1.2 _ Z.infinity.1.1))

theorem cantorBaire (hc : Cantor M c) (hx : M.mem x c) : Baire M x :=
  ⟨((hc x).mp hx).1,fun _ hi => ⟨twoSub M _ (((hc x).mp hx).2 _ hi).1,
    (((hc x).mp hx).2 _ hi).2⟩⟩

theorem cantorSmall (hc : Cantor M c) : Small M c := streamsSmall (fun _ => cantorBaire hc)

theorem realSelf (a : M.obj) : RealImage M a a := by
  obtain ⟨f,hf,k⟩ := identity a
  exact ⟨_,_,subsetInj (subRefl _),hf,fun _ h => ⟨_,h,(k _ h).symm⟩⟩

theorem Small.real (h : Small M a) (hc : Cantor M c) : RealImage M c a := by
  obtain ⟨f,hf,k⟩ := identity a
  exact ⟨_,_,atMostTrans h (powerToCantor hc),hf,fun _ e => ⟨_,e,(k _ e).symm⟩⟩

theorem RealImage.product (h : RealImage M c a) (k : RealImage M c b)
    (hc : Cantor M c) (ht : Product M a b t) : RealImage M c t := by
  obtain ⟨d,f,df,hf,of'⟩ := h
  obtain ⟨e,g,eg,hg,og⟩ := k
  obtain ⟨u,hu⟩ := productExists d e
  let R := fun i q => ∃ x y v w, i = M.ordered x y ∧ M.atPair f x v ∧
    M.atPair g y w ∧ q = M.ordered v w
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (i) (hi : M.mem i u) : ∃ q, M.mem q t ∧ R i q := by
    obtain ⟨x,y,hx,hy,rfl⟩ := (hu _).mp hi
    exact ⟨_,(ht _).mpr ⟨_,_,(hf.2 _ hx).1,(hg.2 _ hy).1,rfl⟩,
      x,y,_,_,rfl,(hf.2 _ hx).2,(hg.2 _ hy).2,rfl⟩
  have un (i) (_ : M.mem i u) (p q) (_ : M.mem p t) (_ : M.mem q t)
      (l : R i p) (m : R i q) : p = q := by
    obtain ⟨x,y,v,w,rfl,hv,hw,rfl⟩ := l
    obtain ⟨x',y',v',w',e,hv',hw',rfl⟩ := m
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    rw [(val (graph hf) hv).2,(val (graph hf) hv').2,
      (val (graph hg) hw).2,(val (graph hg) hw').2]
  obtain ⟨p,hp,k⟩ := makeGraph dr ex un
  have le := smallProduct (atMostTrans df (cantorSmall hc)) (atMostTrans eg (cantorSmall hc)) hu
  refine ⟨_,_,atMostTrans le (powerToCantor hc),hp,fun q hq => ?_⟩
  obtain ⟨v,w,hv,hw,rfl⟩ := (ht _).mp hq
  obtain ⟨x,hx,rfl⟩ := of' _ hv
  obtain ⟨y,hy,rfl⟩ := og _ hw
  have hi := (hu _).mpr ⟨_,_,hx,hy,rfl⟩
  exact ⟨_,hi,un _ hi _ _ (hp.2 _ hi).1 hq (k _ hi) ⟨_,_,_,_,rfl,(hf.2 _ hx).2,(hg.2 _ hy).2,rfl⟩⟩

end IU611.L

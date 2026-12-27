import IU611FlatSides

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {a' : N.obj → Prop}
theorem flatSmall (k : Flat N C U A S V G) (cl : LocalClosure J C) :
    ∃ H, Trio N V G S H ∧ SmallUp J H ∧ SmallUp J (N.power H) := by
  have sv := cl.2.2 _ _ cl.1 k.prod
  obtain ⟨v,w⟩ := productExists V C
  have st : SmallUp J v := pairSmall sv cl.1 (productUp J w)
  obtain ⟨h,e,l⟩ := k.trio w
  have sh := SmallUp.sub J (cl.2.1 _ st) l
  exact ⟨_,e,sh,cl.2.1 _ sh⟩

theorem readFromThree (k : Flat N C U A S V G) (tri : Trio N V G S H)
    (m : Meets N H a') (hc : Cantor M c)
    (hv : M.mem v c) (hw : M.mem w c)
    (left : Records J G (Image N H (SideLe N false) a') x v)
    (right : Records J G (Image N H (SideLe N true) a') y w) :
    v = w ∧ Records J G (Image N H (PairLe N) a') x y := by
  have hits := (k.vertical tri).meets m
  have total (i) (hi : N.mem i N.omega) :
      ∃ p j l, N.mem p G ∧ Image N H (PairLe N) a' p ∧
        N.mem j N.two ∧ N.mem l N.two ∧ Locks N p i j l := by
    obtain ⟨_,d,u⟩ := decideGrid k.hc k.inside k.cond k.grid hi
    obtain ⟨_,p,l⟩ := hits.dense _ d
    obtain ⟨_,_,j,b,x⟩ := u _ p
    exact ⟨_,_,_,d.1 _ p,l,j,b,x⟩
  have bits (p i j l) (pt : N.mem p G) (h : Image N H (PairLe N) a' p) (hi : N.mem i N.omega)
      (e : Locks N p i j l) : M.app v (J.up i) = M.app w (J.up i) ∧
      M.atPair x (J.up i) (J.up j) ∧ M.atPair y (J.up i) (J.up l) := by
    obtain ⟨_,_,_,a,b,_,_,u⟩ := left.total _ hi
    obtain ⟨_,_,_,d,f,_,_,z'⟩ := right.total _ hi
    obtain ⟨x',y',v',uv,yv,xy⟩ := tripleCommon tri m b f h
    obtain ⟨xc,yc⟩ := (productPair k.prod).mp (k.pairs pt _ xy)
    have uc : N.mem v' C := by
      obtain ⟨_,_,_,z,_,prod⟩ := (k.grid _).mp a
      exact within k.inside k.cond z _ ((productPair prod).mp uv).2
    obtain ⟨xj,vj⟩ := u _ _ uv
    obtain ⟨yl,vl⟩ := z' _ _ yv
    obtain ⟨xa,ya⟩ := e _ _ xy
    obtain ⟨xj',vj'⟩ := left.sound _ _ _ _ a b hi u
    obtain ⟨yl',vl'⟩ := right.sound _ _ _ _ d f hi z'
    rw [sameBit k.hc xc xj xa] at xj'
    rw [sameBit k.hc yc yl ya] at yl'
    rw [sameBit k.hc uc vj vl] at vj'
    exact ⟨(val (graph ((hc _).mp hv)) vj').2.symm.trans
      (val (graph ((hc _).mp hw)) vl').2,xj',yl'⟩
  refine ⟨?_,total,fun _ _ _ _ p h hi l => (bits _ _ _ _ p h hi l).2⟩
  apply graphExt (graph ((hc _).mp hv)) (graph ((hc _).mp hw))
  intro i hi
  rw [←J.omega] at hi
  obtain ⟨_,l,rfl⟩ := (J.members _ _).mp hi
  obtain ⟨_,_,_,p,j,_,_,t⟩ := total _ l
  exact (bits _ _ _ _ p j l t).1

end IU611.Fusion

import IU611TriangleSize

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

variable {a' : N.obj → Prop} {v' w' : M.obj}

theorem pairDecides (hc : Cantor M c) (co : Conditions M u a g)
    (pa : Pairs M c a) (hi : M.mem i M.omega) :
    ∃ d, Dense M g d ∧ ∀ p, M.mem p d → Decides M p i := by
  obtain ⟨_,h⟩ := separate g (P:=fun p => Decides M p i) (by unfold Decides Locks;repeat' foStep)
  refine ⟨_,⟨fun _ e => ((h _).mp e).1,?_⟩,fun _ e => ((h _).mp e).2⟩
  intro p hp
  obtain ⟨_,e,_⟩ := z.foundation _ ((co _).mp hp).2.1
  obtain ⟨x,y,hx,hy,rfl⟩ := pa _ (((co _).mp hp).1 _ e)
  obtain ⟨_,m,b,_,k⟩ := pairBitCut co hp (show M.atPair p x y from e) hi
    ((cantorBaire hc hx).2 _ hi).1 ((cantorBaire hc hy).2 _ hi).1
    (((hc _).mp hx).2 _ hi).2 (((hc _).mp hy).2 _ hi).2
  exact ⟨_,(h _).mpr ⟨m,_,_,(((hc _).mp hx).2 _ hi).1,(((hc _).mp hy).2 _ hi).1,k⟩,b⟩

theorem gridLive (k : Frame3 M c r u a s p b t g) : Live M c g := by
  intro w hw
  obtain ⟨_,_,a,b,⟨_,_,l,m,_⟩,v⟩ := (k.grid _).mp hw
  exact ⟨_,_,within k.inside k.cond a _ l,within k.inside k.cond b _ m,
    (productPair v).mpr ⟨l,m⟩⟩

theorem tripleCommon (tri : Trio N R T S H) (m : Meets N H a')
    (left : Image N H (SideLe N false) a' P)
    (right : Image N H (SideLe N true) a' Q)
    (pair : Image N H (PairLe N) a' V) :
    ∃ x y z, N.atPair P x z ∧ N.atPair Q y z ∧ N.atPair V x y := by
  obtain ⟨_,l,a,u⟩ := left
  obtain ⟨_,r,b,v⟩ := right
  obtain ⟨_,k,c,w⟩ := pair
  obtain ⟨_,g,d,i,j⟩ := m.joint l r a b
  obtain ⟨_,e,_,s,t⟩ := m.joint g k d c
  obtain ⟨_,_,_,_,⟨x,y,z',h,zj,_⟩,p⟩ := (tri _).mp e
  have pr := (productPair p).mpr ⟨orientIff.mpr h,zj⟩
  exact ⟨x,y,z',u x y z' (i _ (s _ pr)),v y x z' (j _ (s _ pr)),w _ _ (t _ pr)⟩

theorem sameBit (hc : Cantor M c) (hx : M.mem x c)
    (p : M.atPair x i j) (q : M.atPair x i k) : j = k := by
  have g := graph ((hc _).mp hx)
  exact (val g p).2.trans (val g q).2.symm

theorem readFromTwo (k : Frame3 N C R U A S P B' T G) (tri : Trio N R T S H)
    (m : Meets N H a') (hc : Cantor M c)
    (hv : M.mem v c) (hw : M.mem w c)
    (left : Records J G (Image N H (SideLe N false) a') x v)
    (right : Records J G (Image N H (SideLe N true) a') y w) :
    v = w ∧ Records J T (Image N H (PairLe N) a') x y := by
  have hits := (k.projectPair tri).meets m
  have total (i) (hi : N.mem i N.omega) :
      ∃ p j l, N.mem p T ∧ Image N H (PairLe N) a' p ∧
        N.mem j N.two ∧ N.mem l N.two ∧ Locks N p i j l := by
    obtain ⟨_,d,u⟩ := pairDecides k.hc k.corr k.pairs.pairs hi
    obtain ⟨_,p,l⟩ := hits.dense _ d
    obtain ⟨_,_,j,b,x⟩ := u _ p
    exact ⟨_,_,_,d.1 _ p,l,j,b,x⟩
  have bits (p i j l) (pt : N.mem p T) (h : Image N H (PairLe N) a' p) (hi : N.mem i N.omega)
      (e : Locks N p i j l) : M.app v (J.up i) = M.app w (J.up i) ∧
      M.atPair x (J.up i) (J.up j) ∧ M.atPair y (J.up i) (J.up l) := by
    obtain ⟨_,_,_,a,b,_,_,u⟩ := left.total _ hi
    obtain ⟨_,_,_,d,f,_,_,z'⟩ := right.total _ hi
    obtain ⟨x',y',v',uv,yv,xy⟩ := tripleCommon tri m b f h
    obtain ⟨xc,yc⟩ := k.pairs.pairs.get (((k.corr _).mp pt).1 _ xy)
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

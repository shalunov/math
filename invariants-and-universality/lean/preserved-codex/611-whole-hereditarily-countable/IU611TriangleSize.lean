import IU611TrianglePair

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

theorem pairSmall (ha : M.AtMost a M.omega) (hb : M.AtMost b M.omega)
    (prod : Product M a b c) : M.AtMost c M.omega := by
  obtain ⟨f,m,i⟩ := ha
  obtain ⟨g,n,j⟩ := hb
  obtain ⟨d,w⟩ := productExists M.omega M.omega
  have count := countableSquare (subsetInj (subRefl M.omega)) (fun _ h => (w _).mp h)
  let P := fun z t => ∃ x y u v, z = M.ordered x y ∧ M.atPair f x u ∧ M.atPair g y v ∧
    t = M.ordered u v
  have eq (x y t) (h : P (M.ordered x y) t) : t = M.ordered (M.app f x) (M.app g y) := by
    obtain ⟨_,_,_,_,e,l,k,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    rw [(val (graph m) l).2,(val (graph n) k).2]
  have total (z) (hz : M.mem z c) : ∃ t, M.mem t d ∧ P z t := by
    obtain ⟨_,_,hx,hy,rfl⟩ := (prod _).mp hz
    exact ⟨_,(w _).mpr ⟨_,_,(m.2 _ hx).1,(n.2 _ hy).1,rfl⟩,
      _,_,_,_,rfl,(m.2 _ hx).2,(n.2 _ hy).2,rfl⟩
  obtain ⟨h,l,k⟩ := makeGraph (P:=P) (by apply L.D.binary;unfold P;repeat' foStep) total (by
    intro z hz v w _ _ pv pw
    obtain ⟨_,_,_,_,rfl⟩ := (prod _).mp hz
    exact (eq _ _ _ pv).trans (eq _ _ _ pw).symm)
  refine atMostTrans ⟨_,l,?_⟩ count
  intro z w hz hw e
  obtain ⟨_,_,hx,hy,rfl⟩ := (prod _).mp hz
  obtain ⟨_,_,hu,hv,rfl⟩ := (prod _).mp hw
  rw [eq _ _ _ (k _ hz),eq _ _ _ (k _ hw)] at e
  obtain ⟨u,v⟩ := orderedEq.mp e
  rw [i _ _ hx hu u,j _ _ hy hv v]

theorem smallTrio (k : Frame3 N C R U A S P B' T G) (cl : LocalClosure J C) :
    ∃ H, Trio N R T S H ∧ SmallUp J H ∧ SmallUp J (N.power H) := by
  obtain ⟨b,prod⟩ := productExists C C
  have sb := cl.2.2 _ _ cl.1 prod
  have sp := SmallUp.sub J sb (B:=b) (A:=B') (fun _ e => (prod _).mpr (k.pairs.pairs _ e))
  obtain ⟨v,w⟩ := productExists B' C
  have sv : SmallUp J v := pairSmall sp cl.1 (productUp J w)
  obtain ⟨h,e,l⟩ := trioExists k w
  have sh := SmallUp.sub J (cl.2.1 _ sv) l
  exact ⟨_,e,sh,cl.2.1 _ sh⟩

end IU611.Fusion

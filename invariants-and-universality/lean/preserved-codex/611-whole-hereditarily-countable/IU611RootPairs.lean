import IU611RootAssignment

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

structure PointProjection (M : Sets.{u}) (c s b q p : M.obj) : Prop where
  root : M.Map q c s
  point : M.Map p c b
  valid : ∀ x, M.mem x c → ∀ t, TC M (M.app q x) t → M.mem (M.app p x) t
  onto : ∀ h, M.mem h s → ∀ t, TC M h t → ∀ y, M.mem y t →
    ∃ x, M.mem x c ∧ M.app q x = h ∧ M.app p x = y

theorem memberHC (a : TC M h t) (sm : M.AtMost t M.omega) (my : M.mem y t) : HC M y := by
  obtain ⟨b,l⟩ := tcExists y
  exact ⟨_,l,atMostTrans (subsetInj (l.2.2 _ my a.2.1)) sm⟩

theorem projectionsExist (hc : Cantor M c) (hs : SubHC M s) (ne : s ≠ M.empty) :
    ∃ b q p, PointProjection M c s b q p := by
  obtain ⟨b,hb,sb⟩ := allHCExists hc
  obtain ⟨d,pr⟩ := productExists s b
  have sd := (subHCRealImage hc hs).product sb hc pr
  let P := fun z => ∃ h y t, z = M.ordered h y ∧ M.mem h s ∧ TC M h t ∧ M.mem y t
  obtain ⟨e,l⟩ := separate d (P:=P) (by unfold P;repeat' foStep)
  have mem {h y t} (mh : M.mem h s) (tc : TC M h t) (my : M.mem y t) :
      M.mem (M.ordered h y) e := by
    obtain ⟨_,k,sm⟩ := hs _ mh
    obtain rfl := tcUnique tc k
    exact (l _).mpr ⟨(productPair pr).mpr ⟨mh,(hb _).mpr (memberHC tc sm my)⟩,_,_,_,rfl,mh,tc,my⟩
  obtain ⟨h,mh,_⟩ := z.foundation _ ne
  obtain ⟨t,tc⟩ := tcExists h
  have se := sd.sub (a:=e) (fun _ m => ((l _).mp m).1)
  obtain ⟨f,g,o⟩ := se.total (fun i => z.empty_spec _ (i ▸ mem mh tc tc.1))
  let A := fun x h => ∃ z y, M.atPair f x z ∧ z = M.ordered h y
  let B := fun x y => ∃ z h, M.atPair f x z ∧ z = M.ordered h y
  have both (x) (hx : M.mem x c) : ∃ h y, M.mem h s ∧ M.mem y b ∧ M.app f x = M.ordered h y :=
    (pr _).mp ((l _).mp (g.2 _ hx).1).1
  have out {x h y i} (v : M.app f x = M.ordered h y) (a : A x i) : h = i := by
    obtain ⟨_,_,m,rfl⟩ := a
    exact (orderedEq.mp (v.symm.trans (val (graph g) m).2.symm)).1
  have out' {x h y i} (v : M.app f x = M.ordered h y) (a : B x i) : y = i := by
    obtain ⟨_,_,m,rfl⟩ := a
    exact (orderedEq.mp (v.symm.trans (val (graph g) m).2.symm)).2
  obtain ⟨q,mq,aq⟩ := makeGraph (a:=c) (b:=s) (P:=A)
    (by apply L.D.binary;unfold A;repeat' foStep)
    (by intro x hx;obtain ⟨_,_,u,_,k⟩ := both x hx;exact ⟨_,u,_,_,(g.2 _ hx).2,k⟩)
    (by intro x hx _ _ _ _ a b;obtain ⟨_,_,_,_,k⟩ := both x hx
        exact (out k a).symm.trans (out k b))
  obtain ⟨p,mp,bp⟩ := makeGraph (a:=c) (b:=b) (P:=B)
    (by apply L.D.binary;unfold B;repeat' foStep)
    (by intro x hx;obtain ⟨_,_,_,u,k⟩ := both x hx;exact ⟨_,u,_,_,(g.2 _ hx).2,k⟩)
    (by intro x hx _ _ _ _ a b;obtain ⟨_,_,_,_,k⟩ := both x hx
        exact (out' k a).symm.trans (out' k b))
  refine ⟨_,_,_,mq,mp,?_,?_⟩
  · intro x hx t l'
    obtain ⟨_,_,_,i,_,k,m⟩ := ((l _).mp (g.2 _ hx).1).2
    rw [out i (aq _ hx)] at k
    obtain rfl := tcUnique k l'
    exact (out' i (bp _ hx)) ▸ m
  intro h mh t at' y my
  obtain ⟨_,hx,i⟩ := o _ (mem mh at' my)
  exact ⟨_,hx,(out i (aq _ hx)).symm,(out' i (bp _ hx)).symm⟩

end IU611.Fusion

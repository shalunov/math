import InternalRankedSquare16410

/-! The actual one-decoder missing colors at K=aleph_(omega1) in the
original model. The avoided table, cofinal ranks and choices of missing
colors are all actual internal maps; no arbitrary external relation is
used as a table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

namespace IU16410.CentralPool
open ZFCModel
variable {M : ZFCModel.{0}}

private def Seen (M : ZFCModel.{0}) (F e f s c : M.obj) : Prop :=
  ∃ x y a b z, z = M.ordered x y ∧ M.atPair e x a ∧ M.atPair f y b ∧
    M.mem a s ∧ M.mem b s ∧ M.atPair F z c

private theorem dSeen (M : ZFCModel.{0}) (F e f s c : Nat) :
    M.D (fun u => Seen M (u F) (u e) (u f) (u s) (u c)) := by
  unfold Seen
  sets16410

private theorem small_box_misses {K L P LP F e f s : M.obj}
    (Kcard : M.Card K) (_hLP : M.Product L P LP) (fm : M.Map F LP K)
    (em : M.Map e L K) (ei : M.InjOn e L) (hm : M.Map f P K) (hi : M.InjOn f P)
    (hs : M.mem s K) (sInf : M.InfiniteCard s) :
    ∃ c, M.mem c K ∧ ¬Seen M F e f s c := by
  obtain ⟨D,hD⟩ := M.cut K (push F (push e (push f (M.env s))))
    (fun u => Seen M (u 1) (u 2) (u 3) (u 4) (u 0)) (dSeen M 1 2 3 4 0)
  have seenD (c) : M.mem c D ↔ M.mem c K ∧ Seen M F e f s c := hD c
  obtain ⟨S,hS⟩ := M.cartesian s s
  obtain ⟨g,hg⟩ := M.relate D S (push F (push e (M.env f)))
    (fun u => ∃ x y a b z, z = M.ordered x y ∧ u 1 = M.ordered a b ∧
      M.atPair (u 3) x a ∧ M.atPair (u 4) y b ∧ M.atPair (u 2) z (u 0)) (by sets16410)
  change M.Rel D S g (fun c v => ∃ x y a b z, z = M.ordered x y ∧ v = M.ordered a b ∧
    M.atPair e x a ∧ M.atPair f y b ∧ M.atPair F z c) at hg
  have le : M.AtMost D s := ZFCModel.trans (disjoint_codes hg (fun c hc => by
    obtain ⟨x,y,a,b,z,eq,xa,yb,as,bs,zc⟩ := ((seenD c).mp hc).2
    exact ⟨_,(hS _).mpr ⟨a,b,as,bs,rfl⟩,x,y,a,b,z,eq,rfl,xa,yb,zc⟩) (by
    rintro c d v _ _ _ ⟨x,y,a,b,_,rfl,p,xa,yb,xy⟩ ⟨u,w,a',b',_,rfl,q,ua,wb,uw⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (p.symm.trans q)
    have xu := ei _ _ (pair_domain em xa).1 (pair_domain em ua).1
      ((map_at em xa).trans (map_at em ua).symm)
    have yw := hi _ _ (pair_domain hm yb).1 (pair_domain hm wb).1
      ((map_at hm yb).trans (map_at hm wb).symm)
    subst u w
    exact (map_at fm xy).symm.trans (map_at fm uw))) (square sInf hS)
  apply Classical.byContradiction
  intro fail
  have sub : M.sub K D := by
    intro c hc
    exact (seenD c).mpr ⟨hc,Classical.byContradiction fun missed => fail ⟨c,hc,missed⟩⟩
  exact smaller Kcard hs (ZFCModel.trans (sub_bound sub) le)

private theorem missing_colors {L P LP F e f levels : M.obj}
    (hLP : M.Product L P LP) (fm : M.Map F LP M.K)
    (em : M.Map e L M.K) (ei : M.InjOn e L) (hm : M.Map f P M.K) (hi : M.InjOn f P)
    (levelMap : M.Map levels M.omegaOne M.K)
    (levelInf : ∀ i, M.mem i M.omegaOne → M.InfiniteCard (M.app levels i)) :
    ∃ cols, M.Map cols M.omegaOne M.K ∧ ∀ i, M.mem i M.omegaOne →
      ¬Seen M F e f (M.app levels i) (M.app cols i) := by
  obtain ⟨r,hr⟩ := M.relate M.omegaOne M.K (push levels (push F (push e (M.env f))))
    (fun u => ∃ s, M.atPair (u 2) (u 0) s ∧ ¬Seen M (u 3) (u 4) (u 5) s (u 1))
    (D.some ((D.atPair M 6 1 0).both (dSeen M 7 8 9 0 2).neg))
  change M.Rel M.omegaOne M.K r (fun i c => ∃ s, M.atPair levels i s ∧ ¬Seen M F e f s c) at hr
  obtain ⟨c,cm,read⟩ := select hr (fun i hin => by
    obtain ⟨c,ck,no⟩ := small_box_misses M.laws.K_spec.1.1 hLP fm em ei hm hi
      (levelMap.2 _ hin).1 (levelInf i hin)
    exact ⟨c,ck,_,(levelMap.2 _ hin).2,no⟩)
  refine ⟨c,cm,fun i hin => ?_⟩
  obtain ⟨s,is,no⟩ := read i hin
  exact (map_at levelMap is).symm ▸ no

private theorem bounded_labels {I P f g levels : M.obj}
    (fm : M.Map f I P) (gm : M.Map g P M.K)
    (levelsMap : M.Map levels M.omegaOne M.K)
    (cof : ∀ x, M.mem x M.K → ∃ i, M.mem i M.omegaOne ∧ M.mem x (M.app levels i)) :
    ∃ h, M.Map h I M.omegaOne ∧
      ∀ x, M.mem x I → M.mem (M.app g (M.app f x)) (M.app levels (M.app h x)) := by
  obtain ⟨r,hr⟩ := M.relate I M.omegaOne (push f (push g (M.env levels)))
    (fun u => ∃ p k a, M.atPair (u 2) (u 0) p ∧ M.atPair (u 3) p k ∧
      M.atPair (u 4) (u 1) a ∧ M.mem k a) (by sets16410)
  change M.Rel I M.omegaOne r (fun x i => ∃ p k a, M.atPair f x p ∧ M.atPair g p k ∧
    M.atPair levels i a ∧ M.mem k a) at hr
  obtain ⟨h,hm,read⟩ := select hr (fun x hx => by
    have p := (fm.2 _ hx).1
    obtain ⟨i,hi,e⟩ := cof _ (gm.2 _ p).1
    exact ⟨i,hi,_,_,_,(fm.2 _ hx).2,(gm.2 _ p).2,(levelsMap.2 _ hi).2,e⟩)
  refine ⟨h,hm,fun x hx => ?_⟩
  obtain ⟨p,k,a,xp,pk,ia,ka⟩ := read x hx
  rw [map_at fm xp,map_at gm pk,map_at levelsMap ia]
  exact ka

/-- Neither an arbitrary K-label bank nor two independently specified
objects of size at most K bypass the exact fixed-rank obstruction. -/
theorem no_fixed_table_decoder {IJ L P LP F : M.obj}
    (ij : M.Product M.omegaTwo M.omegaTwo IJ) (lp : M.Product L P LP)
    (lK : M.AtMost L M.K) (pK : M.AtMost P M.K) :
    ¬TableDecoder M M.omegaTwo M.omegaTwo IJ M.K L P LP F := by
  rintro ⟨Fm,encode⟩
  obtain ⟨e,em,ei⟩ := lK
  obtain ⟨f,fm,fi⟩ := pK
  obtain ⟨levels,levelsM,levelsInf,levelsInc,cof⟩ := M.aleph_cofinal M.omegaOne M.K
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨colors,cm,miss⟩ := missing_colors lp Fm em ei fm fi levelsM levelsInf
  obtain ⟨w,bank,W⟩ := ranked_square_exists ij
  obtain ⟨r,rr⟩ := M.relate IJ M.K (push w (M.env colors))
    (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) a (s 1)) (by sets16410)
  change M.Rel IJ M.K r (fun x t => ∃ a, M.atPair w x a ∧ M.atPair colors a t) at rr
  obtain ⟨T,Tm,tr⟩ := select rr (fun x hx =>
    ⟨_,(cm.2 _ (W.1.2 _ hx).1).1,_,(W.1.2 _ hx).2,(cm.2 _ (W.1.2 _ hx).1).2⟩)
  obtain ⟨left,right,Lm,Rm,read⟩ := encode T Tm
  obtain ⟨h,H,hread⟩ := bounded_labels Lm em levelsM cof
  obtain ⟨g,G,gread⟩ := bounded_labels Rm fm levelsM cof
  obtain ⟨x,y,hx,hy,xi,yi⟩ := ranked_square_unbounded ij W H G
  have xy := (ij (M.ordered x y)).mpr ⟨x,y,hx,hy,rfl⟩
  let i := M.app w (M.ordered x y)
  have iw := (W.1.2 _ xy).1
  have KOrd := M.laws.K_spec.1.1.1
  have iK := (levelsM.2 _ iw).1
  have LX : M.mem (M.app e (M.app left x)) (M.app levels i) :=
    KOrd.2.1 _ iK _ ((levelsInc _ _ (H.2 x hx).1 iw).mp xi) _ (hread x hx)
  have RY : M.mem (M.app f (M.app right y)) (M.app levels i) :=
    KOrd.2.1 _ iK _ ((levelsInc _ _ (G.2 y hy).1 iw).mp yi) _ (gread y hy)
  have xyLP := (lp (M.ordered (M.app left x) (M.app right y))).mpr
    ⟨_,_,(Lm.2 _ hx).1,(Rm.2 _ hy).1,rfl⟩
  obtain ⟨j,wj,jc⟩ := tr _ xy
  have ji := map_at W.1 wj
  have c : M.app F (M.ordered (M.app left x) (M.app right y)) = M.app colors i :=
    (read x y hx hy).trans ((map_at cm jc).symm.trans (congrArg (M.app colors) ji.symm))
  exact miss i iw ⟨_,_,_,_,_,rfl,(em.2 _ (Lm.2 _ hx).1).2,(fm.2 _ (Rm.2 _ hy).1).2,LX,RY,
    c ▸ (Fm.2 _ xyLP).2⟩

end IU16410.CentralPool

#print axioms IU16410.CentralPool.no_fixed_table_decoder

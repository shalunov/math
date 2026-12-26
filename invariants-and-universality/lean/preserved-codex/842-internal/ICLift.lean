import ICCompletedLaw

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m f g p q u v t s r A C D H K Y M : V}

def lifted (z w C _Y q m M : V) := law z w (allY C) M ∧
  ∀ a b r, inverseImage q a b → G m a r → G M b r

def mapSet (q K a b : V) := ∀ x, e x b ↔ e x K ∧ ∃ y, G q x y ∧ e y a

namespace ZF
variable (h : ZF z w)
include h

theorem forgetBorel (lm : law z w (allY C) m) :
    ∃ M, law z w (bor w C) M ∧ ∀ a r, G M a r ↔ bor w C a ∧ G m a r := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,hB,_⟩ := h.borelSet C
  obtain ⟨M,fm',pm⟩ := h.assignOn (X := bor w C) ⟨B,hB⟩ (G m) (by fm)
    (cut z w) (fun _ t => lm.1.2 _ t.1) (fun _ _ _ t => (lm.1.typed t).2)
  have restrict {a r : V} (t : G M a r) := ((pm _ _).mp t).2
  have law' : law z w (bor w C) M := by
    refine ⟨fm',(pm _ _).mpr ⟨h.compactBorel (h.emptyCompact C),lm.2.1⟩,
      fun _ _ _ _ _ _ u v w => lm.2.2.1 _ _ _ _ _ _ (restrict u) (restrict v) (restrict w),?_⟩
    intro f b v ff ub bv gr t
    rw [lm.2.2.2 _ _ _ (ff.toRange fun _ t => t.1) ub (restrict bv) gr t]
    exact ⟨fun ⟨i,b,x,ib,bx,tx⟩ => ⟨i,b,x,ib,(pm _ _).mpr ⟨(ff.typed ib).2,bx⟩,tx⟩,
      fun ⟨i,b,x,ib,bx,tx⟩ => ⟨i,b,x,ib,restrict bx,tx⟩⟩
  exact ⟨M,law',pm⟩

theorem forgetComplete (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (allY C) m) : ∃ M, law z w (bor w C) M ∧ completion z w C M m := by
  obtain ⟨M,law',pm⟩ := h.forgetBorel lm
  refine ⟨M,law',lm,?_⟩
  intro a r ar
  obtain ⟨v,b,c,bv,cv,ba,ac⟩ := h.rawBrackets ad cantor law' (lm.1.typed ar).1
  have F := h.fullField C
  have vr := h.antisymm (h.lawMono F lm ((pm _ _).mp bv).2 ar ba)
    (h.lawMono F lm ar ((pm _ _).mp cv).2 ac)
  subst v
  exact ⟨b,c,bv,cv,ba,ac⟩

theorem rep_iff_lifted (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) :
    rep z w C Y q m ↔ law z w (allY Y) m ∧ ∃ M, lifted z w C Y q m M := by
  constructor
  · rintro ⟨lm,ρ,lr,pr⟩
    obtain ⟨M,cm⟩ := h.completedLaw ad cantor lr
    refine ⟨lm,M,cm.1,?_⟩
    intro a b r ib ar
    obtain ⟨d,c,dr,cr,bc⟩ := pr _ _ ar
    have db : sub d b := by
      intro x xd
      obtain ⟨y,xy⟩ := fq.val ((lr.1.typed dr).1.1 _ xd)
      exact (ib _).mpr ⟨y,xy,(bc _ _ xy).1 xd⟩
    have bC : sub b c := by
      intro x xb
      obtain ⟨_,xy,ya⟩ := (ib _).mp xb
      exact (bc _ _ xy).2 ya
    obtain ⟨v,bv⟩ := cm.1.1.val (bC.trans (lr.1.typed cr).1.1)
    have br : brackets ρ b r := ⟨d,c,dr,cr,db,bC⟩
    have bv' := cm.2 _ _ bv
    exact h.antisymm (h.bracketMono lr bv' br (.refl _))
      (h.bracketMono lr br bv' (.refl _)) ▸ bv
  · rintro ⟨lm,M,lM,lift'⟩
    obtain ⟨ρ,lr,cm⟩ := h.forgetComplete ad cantor lM
    refine ⟨lm,ρ,lr,?_⟩
    intro a r ar
    obtain ⟨b,ib⟩ := h.inverseExists fq a
    obtain ⟨d,c,dr,cr,db,bc⟩ := cm.2 _ _ (lift' a b r ib ar)
    refine ⟨d,c,dr,cr,?_⟩
    intro x y xy
    refine ⟨?_,fun ya => bc _ ((ib _).mpr ⟨y,xy,ya⟩)⟩
    intro xd
    obtain ⟨v,xv,va⟩ := (ib _).mp (db _ xd)
    exact fq.unique xv xy (fq.typed xy).1 ▸ va

theorem mapSetExists (q K a : V) : ∃! b, mapSet q K a b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨b,defn⟩ := h.sep K (fun x => ∃ y, G q x y ∧ e y a) (by fm)
  exact ⟨b,defn,fun _ hb => h.ext fun x => (hb x).trans (defn x).symm⟩

theorem mapPart (lm : law z w (allY C) M) (kc : sub K C)
    (fq : fn q (members C) (members Y)) :
    ∃ m, law z w (allY Y) m ∧
      ∀ a r, G m a r ↔ sub a Y ∧ ∃ b, mapSet q K a b ∧ G M b r := by
  have : Nonempty V := ⟨z⟩
  have dom {a b : V} (ms : mapSet q K a b) : sub b C :=
    fun _ t => kc _ ((ms _).mp t).1
  obtain ⟨m,fm',pm⟩ := h.assignOn (X := allY Y) (h.pow Y)
    (fun a r => ∃ b, mapSet q K a b ∧ G M b r) (by fm) (cut z w) (by
      intro a _
      obtain ⟨b,ms,uniq⟩ := h.mapSetExists q K a
      obtain ⟨r,br⟩ := lm.1.val (dom ms)
      refine ⟨r,⟨b,ms,br⟩,?_⟩
      rintro s ⟨c,mc,cs⟩
      rw [uniq _ mc] at cs
      exact lm.1.unique cs br (dom ms)) (fun _ _ _ ⟨_,_,br⟩ => (lm.1.typed br).2)
  refine ⟨m,⟨fm',?_,?_,?_⟩,pm⟩
  · exact (pm _ _).mpr ⟨fun _ t => (h.empty _ t).elim,z,fun x =>
      iff_of_false (h.empty _) (fun ⟨_,_,_,yz⟩ => h.empty _ yz),lm.2.1⟩
  · intro a b c r s t ar bs ct dj un
    obtain ⟨_,u,au,ur⟩ := (pm _ _).mp ar
    obtain ⟨_,v,bv,vs⟩ := (pm _ _).mp bs
    obtain ⟨_,l,cl,lt⟩ := (pm _ _).mp ct
    apply lm.2.2.1 _ _ _ _ _ _ ur vs lt
    · intro x xu xv
      obtain ⟨_,y,xy,ya⟩ := (au x).mp xu
      obtain ⟨_,d,xd,db⟩ := (bv x).mp xv
      exact dj y ya (fq.unique xd xy (fq.typed xy).1 ▸ db)
    · intro x
      rw [cl,au,bv]
      constructor
      · rintro ⟨xk,y,xy,yc⟩
        exact ((un _).mp yc).imp (fun ya => ⟨xk,y,xy,ya⟩) (fun yb => ⟨xk,y,xy,yb⟩)
      · rintro (⟨xk,y,xy,ya⟩|⟨xk,y,xy,yb⟩)
        · exact ⟨xk,y,xy,(un _).mpr (.inl ya)⟩
        · exact ⟨xk,y,xy,(un _).mpr (.inr yb)⟩
  · intro f a r ff ua ar gr t
    obtain ⟨_,u,au,ur⟩ := (pm _ _).mp ar
    obtain ⟨g,fg,pg⟩ := h.assign w (fun i v => ∃ b, G f i b ∧ mapSet q K b v)
      (by fm) (allY C) (by
        intro i ni
        obtain ⟨b,ib⟩ := ff.val ni
        obtain ⟨v,bv,uniq⟩ := h.mapSetExists q K b
        refine ⟨v,⟨b,ib,bv⟩,?_⟩
        rintro d ⟨c,ic,cd⟩
        rw [ff.unique ic ib ni] at cd
        exact uniq _ cd) (fun _ _ _ ⟨_,_,bv⟩ => dom bv)
    have ug : unionSeq w g u := by
      intro x
      rw [au]
      constructor
      · rintro ⟨xk,y,xy,ya⟩
        obtain ⟨i,b,ni,ib,yb⟩ := (ua _).mp ya
        obtain ⟨v,bv,_⟩ := h.mapSetExists q K b
        exact ⟨i,v,ni,(pg _ _).mpr ⟨ni,b,ib,bv⟩,(bv _).mpr ⟨xk,y,xy,yb⟩⟩
      · rintro ⟨i,v,ni,iv,xv⟩
        obtain ⟨b,ib,bv⟩ := ((pg _ _).mp iv).2
        obtain ⟨xk,y,xy,yb⟩ := (bv _).mp xv
        exact ⟨xk,y,xy,(ua _).mpr ⟨i,b,ni,ib,yb⟩⟩
    have gg : growing g := by
      intro i j b c ij ib jc x xb
      obtain ⟨v,iv,vb⟩ := ((pg _ _).mp ib).2
      obtain ⟨d,jd,dc⟩ := ((pg _ _).mp jc).2
      obtain ⟨xk,y,xy,yv⟩ := (vb _).mp xb
      exact (dc _).mpr ⟨xk,y,xy,gr _ _ _ _ ij iv jd _ yv⟩
    rw [lm.2.2.2 _ _ _ fg ug ur gg t]
    constructor
    · rintro ⟨i,v,s,iv,vs,ts⟩
      obtain ⟨b,ib,bv⟩ := ((pg _ _).mp iv).2
      exact ⟨i,b,s,ib,(pm _ _).mpr ⟨(ff.typed ib).2,v,bv,vs⟩,ts⟩
    · rintro ⟨i,b,s,ib,bs,ts⟩
      obtain ⟨v,bv,vs⟩ := ((pm _ _).mp bs).2
      exact ⟨i,v,s,(pg _ _).mpr ⟨(ff.typed ib).1,b,ib,bv⟩,vs,ts⟩
end ZF
end IU842

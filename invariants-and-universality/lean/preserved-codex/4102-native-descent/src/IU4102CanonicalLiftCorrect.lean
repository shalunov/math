import IU4102CanonicalLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LiftGood (C E b i x y u v : V) : Prop :=
  row C i u ∧ row C i v ∧ (rel E i u v ↔ rel E b x y)

def liftGoodF (C E b i x y u v : Nat) : F :=
  both (rowF C i u) (both (rowF C i v) (iffF (relF E i u v) (relF E b x y)))

theorem liftGoodS (s : Nat → V) (C E b i x y u v : Nat) :
    sat (liftGoodF C E b i x y u v) s ↔
      LiftGood (s C) (s E) (s b) (s i) (s x) (s y) (s u) (s v) := by
  simp only [liftGoodF,LiftGood,andS,rowS,iffS,relS]

theorem canonicalLiftHistoryCorrect (H : ZF V) {w a L C E Q A b B x y D G : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (A' : fam A (fun i => le i a)) (typeA : ∀ i u, val A i u → row C i u)
    (aB : succ a B) (cx : row C b x) (cy : row C b y)
    (d : RecGraph liftProgram (liftEnvironment w L A b x) B D)
    (g : RecGraph liftProgram (liftEnvironment w L A b y) B G) :
    ∀ i u v, le b i → val D i u → val G i v → LiftGood C E b i x y u v := by
  have oB := succOrd ha aB
  let Bad := fun i : V => le b i ∧ ∃ u v, val D i u ∧ val G i v ∧ ¬ LiftGood C E b i x y u v
  obtain ⟨M,eM⟩ := sep H B Bad
    (both (alt (.mem 1 0) (.eq 1 0)) (ex (ex (both (valF 4 2 1)
      (both (valF 5 2 0) (.imp (liftGoodF 6 7 3 2 8 9 1 0) .bot))))))
    (push b (push D (push G (push C (push E (push x fun _ => y))))))
    (by intro; simp only [Bad,andS,orS,sat,exS,valS,liftGoodS,push,Not,le])
  have good : void M := by
    apply Classical.byContradiction
    intro non
    obtain ⟨i,h,m⟩ := H.2.1 M non
    obtain ⟨ib,bi,u,v,du,gv,n⟩ := (eM i).mp h
    have ia := (aB i).mp ib
    obtain ⟨R,r,su⟩ := d.2 i u ib du
    obtain ⟨S,s,sv⟩ := g.2 i v ib gv
    have rr := (recRestrict oB ib d r).1
    have ss := (recRestrict oB ib g s).1
    have prior (j p q : V) (ji : j ∈ i) (bj : le b j) (rp : val R j p) (sq : val S j q) :
        LiftGood C E b j x y p q := Classical.byContradiction fun no =>
      m j ji ((eM j).mpr ⟨oB.1 i ib j ji,bj,p,q,((valPast r).mp rp).2,((valPast s).mp sq).2,no⟩)
    apply n
    have u' := (liftProgramRead w L A b x i R u).mp su
    have v' := (liftProgramRead w L A b y i S v).mp sv
    rcases bi with bi|bi
    · rcases u' with ⟨no,_⟩|⟨_,⟨j,x',sj,rx,cu⟩|⟨li,u'⟩⟩
      · exact (no bi).elim
      · have ji := (sj j).mpr (.inr rfl)
        rcases v' with ⟨no,_⟩|⟨_,⟨k,y',sk,sy,cv⟩|⟨li,_⟩⟩
        · exact (no bi).elim
        · have kj := succUniq H sk sj
          subst k
          obtain ⟨cx',cy',prev⟩ := prior j x' y' ji ((sj b).mp bi) rx sy
          exact ⟨(successorDiagramRow H t ia sj u).mpr (constantReadType cu cx'),
            (successorDiagramRow H t ia sj v).mpr (constantReadType cv cy'),
            (constantReadReflect H hw ha lad t ia sj cx' cy' cu cv).trans prev⟩
        · exact (li.2 ⟨j,sj⟩).elim
      · rcases v' with ⟨no,_⟩|⟨_,⟨k,_,sk,_,_⟩|⟨_,v'⟩⟩
        · exact (no bi).elim
        · exact (li.2 ⟨k,sk⟩).elim
        · have tu := canonicalLimitCode H hw ha lad t ia li bi A' typeA (by
            intro j z ji bj rz
            obtain ⟨q,sq⟩ := total ss ji
            exact (prior j z q ji bj rz sq).1) u'
          have tv := canonicalLimitCode H hw ha lad t ia li bi A' typeA (by
            intro j q ji bj sq
            obtain ⟨z,rz⟩ := total rr ji
            exact (prior j z q ji bj rz sq).2.1) v'
          refine ⟨tu,tv,(canonicalLimitReflect H hw ha lad t ia li bi A' typeA
            tu tv u' v' rr ss).trans ⟨?_,?_⟩⟩
          · rintro ⟨l,j,p,q,first,kj,rp,sq,pq⟩
            obtain ⟨r',kr',br⟩ := first.1
            have bj := (ladderRankUnique lad kr' kj) ▸ br
            exact (prior j p q (ladderRankBelow lad kj) bj rp sq).2.2.mp pq
          · intro xy
            obtain ⟨k,ek⟩ := leastHighSlot H hw ha lad ia li bi
            have kk := (ek k).mpr rfl
            obtain ⟨j,kj,bj⟩ := kk.1
            have ji := ladderRankBelow lad kj
            obtain ⟨p,rp⟩ := total rr ji
            obtain ⟨q,sq⟩ := total ss ji
            exact ⟨k,j,p,q,kk,kj,rp,sq,(prior j p q ji bj rp sq).2.2.mpr xy⟩
    · subst i
      have bb := noSelfMem H b
      have ux := u'.elim And.right (fun e => (bb e.1).elim)
      have vy := v'.elim And.right (fun e => (bb e.1).elim)
      subst u; subst v
      exact ⟨cx,cy,Iff.rfl⟩
  intro i u v bi du gv
  exact Classical.byContradiction fun no =>
    good i ((eM i).mpr ⟨(typed d.1 du).1,bi,u,v,du,gv,no⟩)

end IU4102.Native

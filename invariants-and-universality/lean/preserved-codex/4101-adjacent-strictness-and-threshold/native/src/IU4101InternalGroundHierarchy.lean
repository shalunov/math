import IU4101InternalScheduledBanks
import IU4102CanonicalLadderPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def GroundProductPoint (L i R D x : V) : Prop :=
  fam x (el D) ∧ ∀ n j y : V, rel L i n j → val x n y → ∃ B : V, val R j B ∧ y ∈ B

def groundProductPointF (L i R D x : Nat) : IU4102.F :=
  both (rankFamF D x)
    (.all (.all (.all (.imp (relF (L+3) (i+3) 2 1) (.imp (valF (x+3) 2 0)
      (ex (both (valF (R+4) 2 0) (.mem 1 0))))))))

theorem groundProductPointS (s : Nat → V) (L i R D x : Nat) :
    sat (groundProductPointF L i R D x) s ↔ GroundProductPoint (s L) (s i) (s R) (s D) (s x) := by
  simp only [groundProductPointF,GroundProductPoint,rankFamS,sat,andS,exS,valS,relS,push]

theorem groundLadderDomain_exists {w a L i : V}
    (lad : ladder w a L) (ia : le i a) (il : lim i) :
    ∃ D : V, LadderDomainSet L i D := by
  obtain ⟨f,iv⟩ := total lad.1 (show le i a ∧ lim i from ⟨ia,il⟩)
  have dom {D : V} (g : maps f D i) : LadderDomainSet L i D := by
    intro n
    constructor
    · intro h
      obtain ⟨j,nj⟩ := total g h
      exact ⟨j,f,iv,nj⟩
    · rintro ⟨j,f',iv',nj⟩
      exact (typed g (unique lad.1 iv' iv ▸ nj)).1
  exact (lad.2 i f iv).elim (fun h => ⟨i,dom h.1⟩) (fun h => ⟨w,dom h.1⟩)

theorem groundProduct_exists (H : ZF V) {L i R D : V}
    (ld : LadderDomainSet L i D) :
    ∃ C : V, ∀ x : V, x ∈ C ↔ GroundProductPoint L i R D x := by
  obtain ⟨W,hh⟩ := rangeSetExists H R
  have range : RangeSet R W := (hh W).mpr rfl
  obtain ⟨U,hu⟩ := H.2.2.2.2.1 W
  obtain ⟨V',hV⟩ := pairBound H D U
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 V'
  obtain ⟨C,hC⟩ := sep H P (GroundProductPoint L i R D)
    (groundProductPointF 1 2 3 4 0)
    (push L (push i (push R fun _ => D)))
    (by intros; simp only [groundProductPointS,push])
  refine ⟨C,fun x => (hC x).trans ⟨And.right,fun h => ⟨(hP x).mpr ?_,h⟩⟩⟩
  intro p px
  obtain ⟨n,y,nd,_,e⟩ := h.1.1 p px
  obtain ⟨j,nj⟩ := (ld n).mp nd
  obtain ⟨B,jb,yb⟩ := h.2 n j y nj ⟨p,px,e⟩
  exact hV n y p nd ((hu y).mpr ⟨B,(range B).mpr ⟨j,jb⟩,yb⟩) e


def PowerCarrier (B C : V) : Prop := ∀ x : V, x ∈ C ↔ sub x B

def powerCarrierF (B C : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (C+1)) (subF 0 (B+1)))

theorem powerCarrierS (s : Nat → V) (B C : Nat) :
    sat (powerCarrierF B C) s ↔ PowerCarrier (s B) (s C) := by
  simp only [powerCarrierF,PowerCarrier,sat,iffS,subS,push]

def GroundHierarchyStep (w L i R C : V) : Prop :=
  (void i ∧ PowerCarrier w C) ∨
  (∃ j B : V, succ j i ∧ val R j B ∧ PowerCarrier B C) ∨
  (lim i ∧ ∃ D : V, LadderDomainSet L i D ∧
    ∀ x : V, x ∈ C ↔ GroundProductPoint L i R D x)

def groundHierarchyProgram : IU4102.F :=
  alt (both (voidF 1) (powerCarrierF 3 0))
    (alt (ex (ex (both (succF 1 3) (both (valF 4 1 0) (powerCarrierF 0 2)))))
      (both (limF 1) (ex (both (ladderDomainSetF 5 2 0)
        (.all (iffF (.mem 0 2) (groundProductPointF 6 3 4 1 0)))))))

theorem groundHierarchyRead (w L i R C : V) :
    FuncStep groundHierarchyProgram (push w fun _ => L) i R C ↔ GroundHierarchyStep w L i R C := by
  simp only [FuncStep,groundHierarchyProgram,GroundHierarchyStep,
    orS,andS,exS,voidS,succS,valS,powerCarrierS,limS,ladderDomainSetS,
    sat,iffS,groundProductPointS,push]

theorem groundHierarchy_step_exists (H : ZF V) {w a L i R : V}
    (lad : ladder w a L) (ia : le i a) (famR : fam R (el i)) :
    ∃ C, ∀ C', GroundHierarchyStep w L i R C' ↔ C' = C := by
  classical
  by_cases z : void i
  · obtain ⟨C,pow⟩ := H.2.2.2.2.2.1 w
    refine ⟨C,fun C' => ⟨?_,fun e => e.symm ▸ Or.inl ⟨z,pow⟩⟩⟩
    rintro (⟨_,q⟩|⟨j,_,sj,_,_⟩|⟨l,_⟩)
    · exact ext H fun x => (q x).trans (pow x).symm
    · exact (z j (succMem sj)).elim
    · exact (l.1 z).elim
  by_cases sc : ∃ j : V, succ j i
  · obtain ⟨j,sj⟩ := sc
    obtain ⟨B,jb⟩ := total famR (succMem sj)
    obtain ⟨C,pow⟩ := H.2.2.2.2.2.1 B
    refine ⟨C,fun C' => ⟨?_,fun e => e.symm ▸ Or.inr (Or.inl ⟨j,B,sj,jb,pow⟩)⟩⟩
    rintro (⟨z',_⟩|⟨k,X,sk,kx,q⟩|⟨l,_⟩)
    · exact (z z').elim
    · have e := predEq H sk sj
      subst k
      have e := unique famR kx jb
      subst X
      exact ext H fun x => (q x).trans (pow x).symm
    · exact (l.2 ⟨j,sj⟩).elim
  · have il : lim i := ⟨z,sc⟩
    obtain ⟨D,ld⟩ := groundLadderDomain_exists lad ia il
    obtain ⟨C,q⟩ := groundProduct_exists (R := R) H ld
    refine ⟨C,fun C' => ⟨?_,fun e => e.symm ▸ Or.inr (Or.inr ⟨il,D,ld,q⟩)⟩⟩
    rintro (⟨z',_⟩|⟨j,_,s,_,_⟩|⟨_,D',ld',q'⟩)
    · exact (z z').elim
    · exact (sc ⟨j,s⟩).elim
    · have e := ext H fun x => (ld' x).trans (ld x).symm
      subst D'
      exact ext H fun x => (q' x).trans (q x).symm

theorem ground_hierarchy (H : ZF V) {w a L : V} (ha : ord a) (lad : ladder w a L) :
    ∃ G : V, fam G (el a) ∧ ∀ i C : V, val G i C →
      ∃ R, past G i R ∧ GroundHierarchyStep w L i R C := by
  have build : RecTotal groundHierarchyProgram (push w fun _ => L) a := by
    intro i r ia rg
    obtain ⟨C,h⟩ := groundHierarchy_step_exists H lad ia rg.1
    exact ⟨C,fun y => (groundHierarchyRead w L i r y).trans (h y)⟩
  obtain ⟨G,gg⟩ := internalFunctionalRecursion H ha build a (.inr rfl)
  refine ⟨G,gg.1,fun i C v => ?_⟩
  obtain ⟨R,rg,h⟩ := gg.2 i C (typed gg.1 v).1 v
  exact ⟨R,rg,(groundHierarchyRead w L i R C).mp h⟩


theorem groundProduct_member (H : ZF V) (choice : IU4101.ChoiceInside V)
    {w a L i R D : V} (lad : ladder w a L)
    (ld : LadderDomainSet L i D) (rf : fam R (el i))
    (nonempty : ∀ j B : V, val R j B → ¬ void B) :
    ∃ x : V, GroundProductPoint L i R D x := by
  obtain ⟨W,hw⟩ := rangeSetExists H R
  have rW := (hw W).mpr rfl
  obtain ⟨pick,pf,pickH⟩ := choice W (fun B b => by
    obtain ⟨j,jb⟩ := (rW B).mp b
    exact nonempty j B jb)
  obtain ⟨x,xf,read⟩ := makeGraph (A := el D) (B := fun _ => True) H
    ⟨D,fun _ => Iff.rfl⟩ (fun n y => ∃ j B : V, rel L i n j ∧ val R j B ∧ val pick B y)
    (ex (both (pairF 1 2 0) (ex (ex (both (relF 5 6 4 1)
      (both (valF 7 1 0) (valF 8 0 2)))))))
    (push L (push i (push R fun _ => pick)))
    (by intros; simp only [exS,andS,pairS,relS,valS,push])
    (fun _ _ _ _ => trivial) (by
      intro n nd
      obtain ⟨j,nj⟩ := (ld n).mp nd
      obtain ⟨B,jb⟩ := total rf (ladderRankBelow lad nj)
      obtain ⟨y,by'⟩ := total pf ((rW B).mpr ⟨j,jb⟩)
      exact ⟨y,fun z => ⟨fun ⟨j',B',nj',jb',bz⟩ => by
        have ej := ladderRankUnique lad nj' nj
        subst j'
        have eb := unique rf jb' jb
        subst B'
        exact unique pf bz by',fun e => ⟨j,B,nj,jb,e.symm ▸ by'⟩⟩⟩)
  refine ⟨x,xf,fun n j y nj xy => ?_⟩
  obtain ⟨_,j',B,nj',jb,by'⟩ := (read n y).mp xy
  exact ⟨B,(ladderRankUnique lad nj' nj) ▸ jb,pickH B y by'⟩

theorem ground_hierarchy_nonempty (H : ZF V) (ac : IU4101.ChoiceInside V)
    {w a L G : V} (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (gg : fam G (el a))
    (steps : ∀ i C : V, val G i C → ∃ R, past G i R ∧ GroundHierarchyStep w L i R C) :
    ∀ i C : V, val G i C → ¬ void C := by
  obtain ⟨Bad,hBad⟩ := sep H a (fun i => ∃ C : V, val G i C ∧ void C)
    (ex (both (valF 2 1 0) (voidF 0))) (fun _ => G)
    (by intros; simp only [exS,andS,valS,voidS,push])
  intro i C iv cEmpty
  obtain ⟨j,jBad,min⟩ := H.2.1 Bad (fun e => e i ((hBad i).mpr
    ⟨(typed gg iv).1,C,iv,cEmpty⟩))
  obtain ⟨ja,X,jX,xEmpty⟩ := (hBad j).mp jBad
  obtain ⟨R,pr,step⟩ := steps j X jX
  obtain ⟨z,_,zz⟩ := hw.1.1
  rcases step with ⟨_,p⟩|⟨k,B,_,_,p⟩|⟨_,D,ld,p⟩
  · exact xEmpty z ((p z).mpr (fun t tz => (zz t tz).elim))
  · exact xEmpty z ((p z).mpr (fun t tz => (zz t tz).elim))
  · have eps : (fun i : V => i ∈ j ∧ el a i) = el j :=
      funext fun k => propext ⟨And.left,fun kj => ⟨kj,ha.1 j ja k kj⟩⟩
    have rf : fam R (el j) := eps ▸ familyPast gg pr
    obtain ⟨x,m⟩ := groundProduct_member H ac lad ld rf (fun k B h no => by
      have hit := (valPast pr).mp h
      exact min k hit.1 ((hBad k).mpr ⟨ha.1 j ja k hit.1,B,hit.2,no⟩))
    exact xEmpty x ((p x).mpr m)

end IU4101InternalCollapse

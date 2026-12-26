import IU4102TowerExists
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ConstantRead (w y f : V) : Prop :=
  fam f (el w) ∧ ∀ k, k ∈ w → val f k y

def constantReadF (w y f : Nat) : F :=
  both (rankFamF w f) (.all (.imp (.mem 0 (w+1)) (valF (f+1) 0 (y+1))))

theorem constantReadS (s : Nat → V) (w y f : Nat) :
    sat (constantReadF w y f) s ↔ ConstantRead (s w) (s y) (s f) := by
  simp only [constantReadF,ConstantRead,andS,rankFamS,sat,valS,push]

theorem constantReadExists (H : ZF V) (w y : V) :
    ∃ f, ∀ g, ConstantRead w y g ↔ g = f := by
  obtain ⟨f,hf,e⟩ := constantGraph (A := el w) (B := fun _ => True) H
    ⟨w,fun _ => Iff.rfl⟩ (c := y) trivial
  have fC : ConstantRead w y f := ⟨hf,fun k h => (e k y).mpr ⟨h,rfl⟩⟩
  refine ⟨f,fun g => ⟨?_,fun h => h.symm ▸ fC⟩⟩
  intro hg
  apply graphValUnique H hg.1 hf
  intro i x
  constructor
  · intro ix
    have iy := hg.2 i (typed hg.1 ix).1
    exact (e i x).mpr ⟨(typed hg.1 ix).1,unique hg.1 ix iy⟩
  · intro ix
    obtain ⟨hi,eq⟩ := (e i x).mp ix
    exact eq.symm ▸ hg.2 i hi

theorem constantReadType {w y f : V} {A : V → Prop} (k : ConstantRead w y f) (h : A y) :
    graph f (el w) A := by
  refine retype k.1 (fun i x ix => ?_)
  exact (unique k.1 ix (k.2 i (typed k.1 ix).1)).symm ▸ h

def InheritedRead (L i r k y : V) : Prop := ∃ j, rel L i k j ∧ val r j y
def inheritedReadF (L i r k y : Nat) : F :=
  ex (both (relF (L+1) (i+1) (k+1) 0) (valF (r+1) 0 (y+1)))

theorem inheritedReadS (s : Nat → V) (L i r k y : Nat) :
    sat (inheritedReadF L i r k y) s ↔ InheritedRead (s L) (s i) (s r) (s k) (s y) := by
  simp only [inheritedReadF,InheritedRead,exS,andS,relS,valS,push]

def InheritedCode (L i r f : V) : Prop :=
  ∀ p, p ∈ f ↔ ∃ k y, pair p k y ∧ InheritedRead L i r k y

def inheritedCodeF (L i r f : Nat) : F :=
  .all (iffF (.mem 0 (f+1))
    (ex (ex (both (pairF 2 1 0) (inheritedReadF (L+3) (i+3) (r+3) 1 0)))))

theorem inheritedCodeS (s : Nat → V) (L i r f : Nat) :
    sat (inheritedCodeF L i r f) s ↔ InheritedCode (s L) (s i) (s r) (s f) := by
  simp only [inheritedCodeF,InheritedCode,sat,iffS,exS,andS,pairS,inheritedReadS,push]

theorem inheritedCodeValue (H : ZF V) {L i r f k y : V} (h : InheritedCode L i r f) :
    val f k y ↔ InheritedRead L i r k y := by
  constructor
  · rintro ⟨p,hp,pk⟩
    obtain ⟨a,b,ab,v⟩ := (h p).mp hp
    obtain ⟨rfl,rfl⟩ := pairInj pk ab
    exact v
  · intro v
    obtain ⟨p,hp⟩ := pairExists H k y
    exact ⟨p,(h p).mpr ⟨k,y,hp,v⟩,hp⟩

theorem inheritedCodeExists (H : ZF V) {w a L i r : V} (lad : ladder w a L)
    (ia : le i a) (limi : lim i) (gr : fam r (el i)) :
    ∃ f, ∀ g, InheritedCode L i r g ↔ g = f := by
  obtain ⟨l,il⟩ := total lad.1 (x := i) ⟨ia,limi⟩
  have dom : internal (LadderDomain L i) := by
    have e (k j : V) : rel L i k j ↔ val l k j := by
      constructor
      · rintro ⟨o,io,oj⟩
        exact (unique lad.1 io il) ▸ oj
      · exact fun h => ⟨l,il,h⟩
    rcases lad.2 i l il with l'|l'
    · exact ⟨i,fun k => ⟨fun h => by
        obtain ⟨j,kj⟩ := total l'.1 h
        exact ⟨j,(e k j).mpr kj⟩,
        fun ⟨j,h⟩ => (typed l'.1 ((e k j).mp h)).1⟩⟩
    · exact ⟨w,fun k => ⟨fun h => by
        obtain ⟨j,kj⟩ := total l'.1 h
        exact ⟨j,(e k j).mpr kj⟩,
        fun ⟨j,h⟩ => (typed l'.1 ((e k j).mp h)).1⟩⟩
  obtain ⟨f,gf,ef⟩ := makeGraph (A := LadderDomain L i) (B := fun _ => True) H dom
    (InheritedRead L i r) (ex (both (pairF 1 2 0) (inheritedReadF 3 4 5 2 0)))
    (push L (push i fun _ => r)) (by intros; simp only [exS,andS,pairS,inheritedReadS,push])
    (fun _ _ _ _ => trivial) (by
      rintro k ⟨j,kj⟩
      obtain ⟨y,jy⟩ := total gr (ladderRankBelow lad kj)
      refine ⟨y,fun z => ⟨?_,fun e => ⟨j,kj,e.symm ▸ jy⟩⟩⟩
      rintro ⟨u,ku,uz⟩
      have a' := ladderRankUnique lad ku kj
      subst u
      exact unique gr uz jy)
  have h : InheritedCode L i r f := by
    intro p
    constructor
    · intro hp
      obtain ⟨k,z,_,_,q⟩ := gf.1 p hp
      exact ⟨k,z,q,((ef k z).mp ⟨p,hp,q⟩).2⟩
    · rintro ⟨k,z,q,rg⟩
      obtain ⟨p',hp',q'⟩ := (ef k z).mpr ⟨⟨rg.choose,rg.choose_spec.1⟩,rg⟩
      exact (pairEq H q' q) ▸ hp'
  exact ⟨f,fun g => ⟨fun k => ext H fun p => (k p).trans (h p).symm,fun e => e.symm ▸ h⟩⟩

def ChosenStep (w L z i r f : V) : Prop :=
  (void i ∧ ConstantRead w z f) ∨
    (∃ j x, succ j i ∧ val r j x ∧ ConstantRead w x f) ∨
    (lim i ∧ InheritedCode L i r f)

def chosenStepF (w L z i r f : Nat) : F :=
  alt (both (voidF i) (constantReadF w z f))
    (alt (ex (ex (both (succF 1 (i+2)) (both (valF (r+2) 1 0)
      (constantReadF (w+2) 0 (f+2))))))
      (both (limF i) (inheritedCodeF L i r f)))

theorem chosenStepS (s : Nat → V) (w L z i r f : Nat) :
    sat (chosenStepF w L z i r f) s ↔ ChosenStep (s w) (s L) (s z) (s i) (s r) (s f) := by
  simp only [chosenStepF,ChosenStep,orS,andS,voidS,constantReadS,exS,succS,valS,
    limS,inheritedCodeS,push]

def chosenProgram : F := chosenStepF 3 4 5 1 2 0

theorem chosenProgramRead (s : Nat → V) (i r f : V) :
    FuncStep chosenProgram s i r f ↔ ChosenStep (s 0) (s 1) (s 2) i r f := by
  simp only [FuncStep,chosenProgram,chosenStepS,push]

theorem chosenTotal (H : ZF V) {w a L z b : V} (lad : ladder w a L) (sb : sub b a)
    (ba : le b a) : RecTotal chosenProgram (push w (push L fun _ => z)) b := by
  intro i r ib gr
  have ia : le i a := ib.elim (fun h => .inl (sb i h)) (fun h => h.symm ▸ ba)
  have thm : ∃ f, ∀ g, ChosenStep w L z i r g ↔ g = f := by
    by_cases vi : void i
    · obtain ⟨f,hf⟩ := constantReadExists H w z
      refine ⟨f,fun g => ⟨?_,fun h => .inl ⟨vi,(hf g).mpr h⟩⟩⟩
      rintro (h|⟨j,_,sj,_,_⟩|h)
      · exact (hf g).mp h.2
      · exact (vi j ((sj j).mpr (.inr rfl))).elim
      · exact (h.1.1 vi).elim
    by_cases e : ∃ j, succ j i
    · obtain ⟨j,sj⟩ := e
      obtain ⟨x,jx⟩ := total gr.1 ((sj j).mpr (.inr rfl))
      obtain ⟨f,hf⟩ := constantReadExists H w x
      refine ⟨f,fun g => ⟨?_,fun h => .inr (.inl ⟨j,x,sj,jx,(hf g).mpr h⟩)⟩⟩
      rintro (h|⟨k,y,sk,ky,h⟩|h)
      · exact (vi h.1).elim
      · have kj := succUniq H sk sj
        subst k
        have yx := unique gr.1 ky jx
        subst y
        exact (hf g).mp h
      · exact (h.1.2 ⟨j,sj⟩).elim
    have li : lim i := ⟨vi,e⟩
    obtain ⟨f,hf⟩ := inheritedCodeExists H lad ia li gr.1
    refine ⟨f,fun g => ⟨?_,fun h => .inr (.inr ⟨li,(hf g).mpr h⟩)⟩⟩
    rintro (h|⟨j,_,sj,_,_⟩|h)
    · exact (vi h.1).elim
    · exact (e ⟨j,sj⟩).elim
    · exact (hf g).mp h.2
  obtain ⟨f,hf⟩ := thm
  exact ⟨f,fun g => (chosenProgramRead (push w (push L fun _ => z)) i r g).trans (hf g)⟩


theorem chosenTyped (H : ZF V) {w a L C E Q z i r f : V}
    (lad : ladder w a L) (t : tower w a L C E Q) (vz : void z) (ia : le i a)
    (gr : fam r (el i)) (h : ChosenStep w L z i r f)
    (prev : ∀ j y, j ∈ i → val r j y → row C j y) : row C i f := by
  refine ((t.2.2.2 i ia).1 f).mpr ?_
  rcases h with ⟨vi,m⟩|⟨j,x,s,jx,m⟩|⟨li,m⟩
  · exact .inl ⟨vi,constantReadType m (.inl vz)⟩
  · exact .inr (.inl ⟨j,s,constantReadType m (prev j x ((s j).mpr (.inr rfl)) jx)⟩)
  · refine .inr (.inr ⟨li,⟨?_,?_⟩,?_⟩)
    · intro p hp
      obtain ⟨k,y,kp,j,kj,jy⟩ := (m p).mp hp
      exact ⟨k,y,⟨j,kj⟩,trivial,kp⟩
    · rintro k ⟨j,kj⟩
      obtain ⟨y,jy⟩ := total gr (ladderRankBelow lad kj)
      refine ⟨y,fun x => (inheritedCodeValue H m).trans ⟨?_,fun e => ⟨j,kj,e.symm ▸ jy⟩⟩⟩
      rintro ⟨k',kk,kx⟩
      have e := ladderRankUnique lad kk kj
      subst k'
      exact unique gr kx jy
    · intro k j y kj fy
      obtain ⟨u,ku,uy⟩ := (inheritedCodeValue H m).mp fy
      have e := ladderRankUnique lad ku kj
      subst u
      exact prev j y (ladderRankBelow lad kj) uy

/-- Construct actual occupants of every stage as one internal recursion; this
does not require the interval theorem, AD, or any choice of real codes. -/
theorem towerOccupied (H : ZF V) {w a L C E Q : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (t : tower w a L C E Q) :
    ∀ i, le i a → ∃ x, row C i x := by
  obtain ⟨z,_,vz⟩ := hw.1.1
  let s : Nat → V := push w (push L fun _ => z)
  have tot : RecTotal chosenProgram s a := chosenTotal H lad (fun _ h => h) (.inr rfl)
  obtain ⟨F,hF⟩ := internalFunctionalRecursion H ha tot a (.inr rfl)
  let bad := fun i : V => ∃ x, val F i x ∧ ¬ row C i x
  obtain ⟨D,eD⟩ := sep H a bad
    (ex (both (valF 2 1 0) (.imp (rowF 3 1 0) .bot))) (push F fun _ => C)
    (by intro; simp only [bad,exS,andS,valS,rowS,sat,push,Not])
  have good : void D := by
    apply Classical.byContradiction
    intro bad'
    obtain ⟨i,di,min'⟩ := H.2.1 D bad'
    obtain ⟨ia,x,ix,no⟩ := (eD i).mp di
    obtain ⟨r,rF,step⟩ := hF.2 i x ia ix
    apply no
    refine chosenTyped H lad t vz (.inl ia) (recRestrict ha ia hF rF).1
      ((chosenProgramRead s i r x).mp step) ?_
    intro j y ji jy
    apply Classical.byContradiction
    intro bad''
    exact min' j ji ((eD j).mpr ⟨ha.1 i ia j ji,y,((valPast rF).mp jy).2,bad''⟩)
  intro i ia
  rcases ia with ia|ia
  · obtain ⟨x,ix⟩ := total hF.1 ia
    exact ⟨x,Classical.byContradiction fun no => good i ((eD i).mpr ⟨ia,x,ix,no⟩)⟩
  · subst i
    obtain ⟨x,hx⟩ := tot a F (.inr rfl) hF
    refine ⟨x,chosenTyped H lad t vz (.inr rfl) hF.1
      ((chosenProgramRead s a F x).mp ((hx x).mpr rfl)) ?_⟩
    intro j y ja jy
    exact Classical.byContradiction fun no => good j ((eD j).mpr ⟨ja,y,jy,no⟩)

theorem towerRowMono (H : ZF V) {w a L C E Q : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (t : tower w a L C E Q) : rowMono Q a :=
  fun _ _ de ea => IU4101.rowMono H t lad ha hw (fun i ia _ => towerOccupied H hw ha lad t i ia) de ea

end IU4102.Native

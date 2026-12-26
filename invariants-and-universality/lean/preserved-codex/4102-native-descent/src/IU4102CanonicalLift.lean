import IU4102CanonicalLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CanonicalLiftStep (w L A b x i R y : V) : Prop :=
  (b ∉ i ∧ y = x) ∨ (b ∈ i ∧
    ((∃ j v, succ j i ∧ val R j v ∧ ConstantRead w v y) ∨
     (lim i ∧ CanonicalLimit L i b A R y)))

def canonicalLiftStepF (w L A b x i R y : Nat) : F :=
  alt (both (.imp (.mem b i) .bot) (.eq y x))
    (both (.mem b i) (alt
      (ex (ex (both (succF 1 (i+2)) (both (valF (R+2) 1 0)
        (constantReadF (w+2) 0 (y+2))))))
      (both (limF i) (canonicalLimitF L i b A R y))))

theorem canonicalLiftStepS (s : Nat → V) (w L A b x i R y : Nat) :
    sat (canonicalLiftStepF w L A b x i R y) s ↔
      CanonicalLiftStep (s w) (s L) (s A) (s b) (s x) (s i) (s R) (s y) := by
  simp only [canonicalLiftStepF,CanonicalLiftStep,orS,andS,sat,Not,exS,succS,valS,
    constantReadS,limS,canonicalLimitS,push]

def liftProgram : F := canonicalLiftStepF 3 4 5 6 7 1 2 0
def liftEnvironment (w L A b x : V) : Nat → V :=
  push w (push L (push A (push b fun _ => x)))

theorem liftProgramRead (w L A b x i R y : V) :
    FuncStep liftProgram (liftEnvironment w L A b x) i R y ↔
      CanonicalLiftStep w L A b x i R y := by
  simp only [liftProgram,liftEnvironment,FuncStep,canonicalLiftStepS,push]

theorem canonicalLiftTotal (H : ZF V) {w a L A b x B : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (hA : fam A (fun i => le i a)) (aB : succ a B) :
    RecTotal liftProgram (liftEnvironment w L A b x) B := by
  intro i R iB gp
  have en : ∃ y, ∀ z, CanonicalLiftStep w L A b x i R z ↔ z = y := by
    by_cases bi : b ∈ i
    · by_cases si : ∃ j, succ j i
      · obtain ⟨j,sj⟩ := si
        obtain ⟨v,rv⟩ := total gp.1 ((sj j).mpr (.inr rfl))
        obtain ⟨y,ey⟩ := constantReadExists H w v
        refine ⟨y,fun z => ⟨?_,fun e => .inr ⟨bi,.inl ⟨j,v,sj,rv,(ey z).mpr e⟩⟩⟩⟩
        rintro (h|⟨_,⟨k,v',sk,rv',h⟩|⟨h,_⟩⟩)
        · exact (h.1 bi).elim
        · have kj := succUniq H sk sj
          subst k
          have e := unique gp.1 rv' rv
          subst v'
          exact (ey z).mp h
        · exact (h.2 ⟨j,sj⟩).elim
      · have li : lim i := ⟨fun vi => vi b bi,si⟩
        have ia : le i a := by
          rcases iB with h|e
          · exact (aB i).mp h
          · exact (si ⟨a,e.symm ▸ aB⟩).elim
        obtain ⟨y,ey⟩ := canonicalLimitExists H hw ha lad ia li bi hA gp.1
        refine ⟨y,fun z => ⟨?_,fun e => .inr ⟨bi,.inr ⟨li,(ey z).mpr e⟩⟩⟩⟩
        rintro (h|⟨_,⟨j,_,sj,_,_⟩|⟨_,h⟩⟩)
        · exact (h.1 bi).elim
        · exact (si ⟨j,sj⟩).elim
        · exact (ey z).mp h
    · exact ⟨x,fun z => ⟨fun h => h.elim And.right
        (fun h' => (bi h'.1).elim),fun h => .inl ⟨bi,h⟩⟩⟩
  obtain ⟨y,ey⟩ := en
  exact ⟨y,fun z => (liftProgramRead w L A b x i R z).trans (ey z)⟩

/-- No outside well-foundedness or choice is needed for the internal lift. -/
theorem canonicalLiftHistory (H : ZF V) {w a L A b x B : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (hA : fam A (fun i => le i a)) (aB : succ a B) :
    ∃ D, RecGraph liftProgram (liftEnvironment w L A b x) B D :=
  internalFunctionalRecursion H (succOrd ha aB) (canonicalLiftTotal H hw ha lad hA aB)
    B (.inr rfl)

theorem noSelfMem (H : ZF V) (x : V) : x ∉ x := by
  intro h
  obtain ⟨B,eB⟩ := H.2.2.2.1 x x
  obtain ⟨u,uB,m⟩ := H.2.1 B (fun k => k x ((eB x).mpr (.inl rfl)))
  have ux := ((eB u).mp uB).elim id id
  subst u
  exact m x h uB

theorem constantReadReflect (H : ZF V) {w a L C E Q j i x y u v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (ia : le i a) (s : succ j i) (cx : row C j x) (cy : row C j y)
    (cu : ConstantRead w x u) (cv : ConstantRead w y v) :
    rel E i u v ↔ rel E j x y := by
  have ji := (s j).mpr (.inr rfl)
  have rf := towerEquiv H t lad ha (.inl (subOfLe ha ia j ji))
  have U := (successorDiagramRow H t ia s u).mpr (constantReadType cu cx)
  have V' := (successorDiagramRow H t ia s v).mpr (constantReadType cv cy)
  obtain ⟨n,nw,_⟩ := hw.1.1
  have hits {r t' u' v' : V} (hu : ConstantRead w r u') (hv : ConstantRead w t' v') :
      hit E j u' v' ↔ rel E j r t' := by
    constructor
    · intro h
      obtain ⟨k,b,kb,e⟩ := h n r (hu.2 n nw)
      exact (unique hv.1 kb (hv.2 k (typed hv.1 kb).1)) ▸ e
    · intro h k b kb
      exact ⟨n,t',hv.2 n nw,(unique hu.1 kb (hu.2 k (typed hu.1 kb).1)).symm ▸ h⟩
  constructor
  · intro h
    rcases ((relSame H t ia).mp h).2.2 with e|⟨k,sk,r,_⟩|e
    · exact (e.1 j ji).elim
    · have kj := succUniq H sk s
      subst k
      exact (hits cu cv).mp r
    · exact (e.1.2 ⟨j,s⟩).elim
  · intro h
    exact (relSame H t ia).mpr ⟨U,V',.inr (.inl ⟨j,s,
      (hits cu cv).mpr h,(hits cv cu).mpr (rf.2.1 x y h)⟩)⟩

end IU4102.Native

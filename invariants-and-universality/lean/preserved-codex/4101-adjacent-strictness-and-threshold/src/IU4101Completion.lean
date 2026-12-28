import IU4101SyncRun
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Sync
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

def readBanksF (g w I B Slots F : Nat) : IU4102.F :=
  both (rankFamF I F) (.all (.all (iffF (valF (F+2) 1 0)
    (both (.mem 1 (I+2)) (ex (ex (both (valF (B+4) 3 1)
      (both (valF (Slots+4) 3 0) (slotReadF (g+4) 0 (w+4) 1 2)))))))))

theorem readBanksS (s : Nat → V) (g w I B Slots F : Nat) :
    sat (readBanksF g w I B Slots F) s ↔
      BankRead (s g) (s w) (s I) (s B) (s Slots) (s F) := by
  simp only [readBanksF,BankRead,rankFamS,andS,iffS,exS,sat,valS,slotReadS,push]

def TailZero (I D : V) : Prop :=
  ∀ i R k x, i ∉ I → val D i R → val R k x →
    ((∃ j, succ j i) → void x) ∧
    ((void i ∨ lim i) → ∀ n y, val x n y → void y)

def tailZeroF (I D : Nat) : F :=
  .all (.all (.all (.all (.imp (.imp (.mem 3 (I+4)) .bot)
    (.imp (valF (D+4) 3 2) (.imp (valF 2 1 0)
      (both (.imp (ex (succF 0 4)) (voidF 0))
        (.imp (alt (voidF 3) (limF 3))
          (.all (.all (.imp (valF 2 1 0) (voidF 0))))))))))))

theorem tailZeroS (s : Nat → V) (I D : Nat) :
    sat (tailZeroF I D) s ↔ TailZero (s I) (s D) := by
  simp only [tailZeroF,TailZero,sat,andS,orS,exS,valS,voidS,limS,succS,push]

def Completion (w a I L W B Slots g F U D : V) : Prop :=
  BankRead g w I B Slots F ∧ PhysicalTable w a L W I F U ∧
    (∀ i R, i ∈ I → (val D i R ↔ SyncRow w L F U i R)) ∧ TailZero I D

def completionF (w a I L W B Slots g F U D : Nat) : IU4102.F :=
  both (readBanksF g w I B Slots F) (both (physicalTableF w a L W I F U)
    (both (.all (.all (.imp (.mem 1 (I+2)) (iffF (valF (D+2) 1 0)
      (syncRowF (w+2) (L+2) (F+2) (U+2) 1 0))))) (tailZeroF I D)))

theorem completionS (s : Nat → V) (w a I L W B Slots g F U D : Nat) :
    sat (completionF w a I L W B Slots g F U D) s ↔
      Completion (s w) (s a) (s I) (s L) (s W) (s B) (s Slots) (s g) (s F) (s U) (s D) := by
  simp only [completionF,Completion,andS,readBanksS,physicalTableS,sat,iffS,valS,
    syncRowS,tailZeroS,push]

def Extension (w a I L W B Slots P Y p D : V) : Prop :=
  p ∈ P ∧ D ∈ Y ∧ ∃ g F U, sub p g ∧ Completion w a I L W B Slots g F U D

def extensionF (w a I L W B Slots P Y p D : Nat) : F :=
  both (.mem p P) (both (.mem D Y)
    (ex (ex (ex (both (subF (p+3) 2)
      (completionF (w+3) (a+3) (I+3) (L+3) (W+3) (B+3) (Slots+3) 2 1 0 (D+3)))))))

theorem extensionS (s : Nat → V) (w a I L W B Slots P Y p D : Nat) :
    sat (extensionF w a I L W B Slots P Y p D) s ↔
      Extension (s w) (s a) (s I) (s L) (s W) (s B) (s Slots) (s P) (s Y) (s p) (s D) := by
  simp only [extensionF,Extension,andS,sat,exS,subS,completionS,push]

theorem extensions (H : ZF V) (w a I L W B Slots P Y : V) :
    ∃ R, ∀ p D, val R p D ↔ Extension w a I L W B Slots P Y p D := by
  obtain ⟨Q,bound⟩ := pairBound H P Y
  obtain ⟨R,h⟩ := sep H Q
    (fun z => ∃ p D, pair z p D ∧ Extension w a I L W B Slots P Y p D)
    (ex (ex (both (pairF 2 1 0) (extensionF 3 4 5 6 7 8 9 10 11 1 0))))
    (push w (push a (push I (push L (push W (push B (push Slots (push P fun _ => Y))))))))
    (by intros; simp only [exS,andS,pairS,extensionS,push])
  refine ⟨R,fun p D => ⟨?_,?_⟩⟩
  · rintro ⟨z,zr,zp⟩
    obtain ⟨_,q,E,zq,u⟩ := (h z).mp zr
    obtain ⟨rfl,rfl⟩ := pairInj zp zq
    exact u
  · intro u
    obtain ⟨z,zp⟩ := pairExists H p D
    exact ⟨z,(h z).mpr ⟨bound p D z u.1 u.2.1 zp,p,D,zp,u⟩,zp⟩

variable {w a I L W B Slots A T X g F U D P G d : V}

def Stable (w a I L W B Slots X : V) (z : V → V → V → Prop) : Prop :=
  ∃ p, p ∈ X ∧ ∀ t E V' Y, sub p t → Completion w a I L W B Slots t E V' Y → z E V' Y

theorem Stable.and {u v : V → V → V → Prop}
    (x : Stable w a I L W B Slots X u) (y : Stable w a I L W B Slots X v)
    (sys : System w I L B Slots A d T P G) (fil : DirectedFilter P G X) :
    Stable w a I L W B Slots X (fun E V' Y => u E V' Y ∧ v E V' Y) := by
  obtain ⟨p,px,h⟩ := x
  obtain ⟨q,qx,k⟩ := y
  obtain ⟨r,rx,rp,rq⟩ := fil.2 p q px qx
  have down := sys.collapse.2.2
  exact ⟨r,rx,fun t e u y rt c =>
    ⟨h t e u y (fun l m => rt l (((down r p).mp rp).2.2 l m)) c,
     k t e u y (fun l m => rt l (((down r q).mp rq).2.2 l m)) c⟩⟩

theorem Run.extends_point (run : Run w a I L W B Slots A T X g F U D)
    {p Y : V} (H : ZF V) (sys : System w I L B Slots A d T P G) (fil : DirectedFilter P G X) (px : p ∈ X) (dy : D ∈ Y) :
    Extension w a I L W B Slots P Y p D := by
  refine ⟨fil.1 p px,dy,g,F,U,?_,run.bank,run.physical,run.rows,run.pad⟩
  obtain ⟨_,_,pm⟩ := ((sys.collapse.2.1 p).mp (fil.1 p px)).1
  intro z zp
  obtain ⟨i,x,_,_,ix⟩ := pm.1 z zp
  obtain ⟨u,ug,ux⟩ := (run.take i x).mpr ⟨p,px,z,zp,ix⟩
  exact pairEq H ux ix ▸ ug

theorem Run.fixed_digit (run : Run w a I L W B Slots A T X g F U D)
    (slots : CutSlots w I Slots) {i f k x : V} (fi : val F i f) (kx : val f k x) :
    Stable w a I L W B Slots X (fun E _ _ => rel E i k x) := by
  obtain ⟨ii,C,h,_,ih,rd⟩ := (run.bank.2 i f).mp fi
  obtain ⟨n,kn,nx⟩ := (rd.2 k x).mp kx
  obtain ⟨p,px,v⟩ := (run.take n x).mp nx
  refine ⟨p,px,?_⟩
  intro t E _ _ pt c
  obtain ⟨f',if'⟩ := total c.1.1 ii
  obtain ⟨_,_,h',_,ih',rd'⟩ := (c.1.2 i f').mp if'
  have e := unique slots.slots ih' ih
  subst h'
  exact ⟨f',if',(rd'.2 k x).mpr ⟨n,kn,valSub pt v⟩⟩

theorem Run.fixed_address (run : Run w a I L W B Slots A T X g F U D)
    (slots : CutSlots w I Slots) (space : SpacedLadders w a L)
    (bank : PhysicalWordBijections w a L W)
    {i u k x : V} (ui : val U i u) (kx : val u k x) :
    Stable w a I L W B Slots X (fun _ V' _ => rel V' i k x) := by
  obtain ⟨ii,f,fi,r⟩ := (run.physical.2 i u).mp ui
  rcases r with ⟨none,rfl⟩|⟨n,e,⟨l,la,ni⟩,ie,_,read⟩
  · obtain ⟨p,px,stable⟩ := run.fixed_digit slots fi kx
    refine ⟨p,px,?_⟩
    intro t E V' Y pt c
    obtain ⟨f',if',v⟩ := stable t E V' Y pt c
    exact ⟨f',(c.2.1.2 i f').mpr ⟨ii,f',if',.inl ⟨none,rfl⟩⟩,v⟩
  obtain ⟨kw,b,m,bk,nm,mx⟩ := (read k x).mp kx
  obtain ⟨p,px,stable⟩ := run.fixed_digit slots fi mx
  refine ⟨p,px,?_⟩
  intro t E V' Y pt c
  obtain ⟨f',if',v⟩ := stable t E V' Y pt c
  obtain ⟨u',iu'⟩ := total c.2.1.1 ii
  exact ⟨u',iu',physical_table_last space bank c.1.1 c.2.1 if' iu' la ni ie kw bk nm v⟩

end IU4101Sync

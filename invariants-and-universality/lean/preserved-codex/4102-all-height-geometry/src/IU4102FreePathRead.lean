import IU4102FreeDigit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def LetterEq (E X I Y J b k l : V) : Prop :=
  (BlankLetter X I b k ∧ BlankLetter Y J b l) ∨
    ∃ x y, ActiveLetter X I b k x ∧ ActiveLetter Y J b l y ∧ rel E b x y

def letterEqF (E X I Y J b k l : Nat) : F :=
  alt (both (blankLetterF X I b k) (blankLetterF Y J b l)) (ex (ex
    (both (activeLetterF (X+2) (I+2) (b+2) (k+2) 1)
      (both (activeLetterF (Y+2) (J+2) (b+2) (l+2) 0) (relF (E+2) (b+2) 1 0)))))

theorem letterEqS (s : Nat → V) (E X I Y J b k l : Nat) :
    sat (letterEqF E X I Y J b k l) s ↔
      LetterEq (s E) (s X) (s I) (s Y) (s J) (s b) (s k) (s l) := by
  simp only [letterEqF,LetterEq,orS,andS,blankLetterS,exS,activeLetterS,relS,push]

theorem Letters.eqActive (H : ZF V) {w d S C E X I Y J b k l x y : V}
    (a : Letters w d S C X I) (a' : Letters w d S C Y J)
    (ax : ActiveLetter X I b k x) (ay : ActiveLetter Y J b l y) :
    LetterEq E X I Y J b k l ↔ rel E b x y := by
  refine ⟨?_,fun e => .inr ⟨x,y,ax,ay,e⟩⟩
  rintro (⟨no,_⟩|⟨x',y',ax',ay',eq⟩)
  · exact (no ⟨x,ax⟩).elim
  · exact (a.unique H ax' ax) ▸ (a'.unique H ay' ay) ▸ eq

theorem LetterEq.blank {E X I Y J b k l : V}
    (eq : LetterEq E X I Y J b k l) : BlankLetter X I b k ↔ BlankLetter Y J b l := by
  rcases eq with ⟨p,q⟩|⟨x,y,ax,ay,_⟩
  · exact ⟨fun _ => q,fun _ => p⟩
  · exact ⟨fun h => (h ⟨x,ax⟩).elim,fun h => (h ⟨y,ay⟩).elim⟩

theorem FreePath.blankRead (H : ZF V) {w d S C E Q X I b z K k p n m c j : V}
    (path : FreePath w S X I b K z k p) (a : Letters w d S C X I)
    (hw : omega w) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (ik : inj K) (zz : void z)
    (nm : val K n m) (nc : rel S b n c) (mj : val p m j) :
    BlankLetter X I c j ↔ BlankLetter X I b k := by
  refine ⟨?_,fun e => (path.blank mj (.inl e)).symm ▸ blankZero zz⟩
  rintro no ⟨x,act⟩
  obtain ⟨y,ny⟩ := total ((limitDiagramRow tw bd lb x).mp (a.letterCode act)).1 ⟨c,nc⟩
  exact no ⟨y,path.active H a hw lad tw bd lb ik act nm nc ny mj⟩

/-- Every sent digit is an actual slot, including when a path carries a
repeated value. Comparing the selected letters recovers the product kernel. -/
theorem FreePath.readProduct (H : ZF V)
    {w d S C E Q X I Y J b z K k l p q : V}
    (left : FreePath w S X I b K z k p) (right : FreePath w S Y J b K z l q)
    (a : Letters w d S C X I) (a' : Letters w d S C Y J)
    (hw : omega w) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (gk : maps K w w) (ik : inj K) (zz : void z)
    (dom : ∀ n, LadderDomain S b n ↔ n ∈ w) :
    LetterEq E X I Y J b k l ↔
      ∀ n m c j t, val K n m → rel S b n c → val p m j → val q m t → LetterEq E X I Y J c j t := by
  constructor
  · intro eq n m c j t nm nc mj mt
    rcases eq with ⟨bk,bl⟩|⟨x,y,ax,ay,e⟩
    · exact .inl ⟨(left.blankRead H a hw lad tw bd lb ik zz nm nc mj).mpr bk,
        (right.blankRead H a' hw lad tw bd lb ik zz nm nc mt).mpr bl⟩
    · have cx := a.letterCode ax
      have cy := a'.letterCode ay
      obtain ⟨u,nu⟩ := total ((limitDiagramRow tw bd lb x).mp cx).1 ⟨c,nc⟩
      obtain ⟨v,nv⟩ := total ((limitDiagramRow tw bd lb y).mp cy).1 ⟨c,nc⟩
      exact .inr ⟨u,v,left.active H a hw lad tw bd lb ik ax nm nc nu mj,
        right.active H a' hw lad tw bd lb ik ay nm nc nv mt,
        (limitValueKernel H tw bd lb cx cy).mp e n c u v nc nu nv⟩
  · intro all
    have agree (n m c : V) (nm : val K n m) (nc : rel S b n c) :
        BlankLetter X I b k ↔ BlankLetter Y J b l := by
      obtain ⟨j,mj⟩ := total left.1 (typed gk nm).2
      obtain ⟨t,mt⟩ := total right.1 (typed gk nm).2
      exact (left.blankRead H a hw lad tw bd lb ik zz nm nc mj).symm.trans
        ((all n m c j t nm nc mj mt).blank.trans
          (right.blankRead H a' hw lad tw bd lb ik zz nm nc mt))
    obtain ⟨n,c,nc⟩ := limNonempty H hw lad bd lb
    obtain ⟨m,nm⟩ := total gk ((dom n).mp ⟨c,nc⟩)
    by_cases bk : BlankLetter X I b k
    · exact .inl ⟨bk,(agree n m c nm nc).mp bk⟩
    have bl := mt (agree n m c nm nc).mpr bk
    obtain ⟨x,ax⟩ := Classical.byContradiction bk
    obtain ⟨y,ay⟩ := Classical.byContradiction bl
    refine .inr ⟨x,y,ax,ay,(limitValueKernel H tw bd lb (a.letterCode ax) (a'.letterCode ay)).mpr ?_⟩
    intro r s u v rs ru rv
    obtain ⟨m',rm⟩ := total gk ((dom r).mp ⟨s,rs⟩)
    obtain ⟨j,mj⟩ := total left.1 (typed gk rm).2
    obtain ⟨t,mt⟩ := total right.1 (typed gk rm).2
    exact (a.eqActive H a' (left.active H a hw lad tw bd lb ik ax rm rs ru mj)
      (right.active H a' hw lad tw bd lb ik ay rm rs rv mt)).mp (all r m' s j t rm rs mj mt)

end IU4102.Native

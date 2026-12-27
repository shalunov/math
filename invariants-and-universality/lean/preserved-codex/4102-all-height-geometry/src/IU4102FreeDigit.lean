import IU4102FreeSymbols
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def SentLetter (S X I b K k m j : V) : Prop :=
  ∃ x n c y, ActiveLetter X I b k x ∧ val K n m ∧ rel S b n c ∧ val x n y ∧
    ActiveLetter X I c j y

def sentLetterF (S X I b K k m j : Nat) : F :=
  ex <| ex <| ex <| ex <| both (activeLetterF (X+4) (I+4) (b+4) (k+4) 3) <|
    both (valF (K+4) 2 (m+4)) <| both (relF (S+4) (b+4) 2 1) <|
    both (valF 3 2 0) (activeLetterF (X+4) (I+4) 1 (j+4) 0)

theorem sentLetterS (s : Nat → V) (S X I b K k m j : Nat) :
    sat (sentLetterF S X I b K k m j) s ↔
      SentLetter (s S) (s X) (s I) (s b) (s K) (s k) (s m) (s j) := by
  simp only [sentLetterF,SentLetter,exS,andS,activeLetterS,valS,relS,push]

def FreeDigit (S X I b K z k m j : V) : Prop :=
  SentLetter S X I b K k m j ∨ ((¬ ∃ t, SentLetter S X I b K k m t) ∧ j = z)

def freeDigitF (S X I b K z k m j : Nat) : F :=
  alt (sentLetterF S X I b K k m j)
    (both (.imp (ex (sentLetterF (S+1) (X+1) (I+1) (b+1) (K+1) (k+1) (m+1) 0)) .bot) (.eq j z))

theorem freeDigitS (s : Nat → V) (S X I b K z k m j : Nat) :
    sat (freeDigitF S X I b K z k m j) s ↔
      FreeDigit (s S) (s X) (s I) (s b) (s K) (s z) (s k) (s m) (s j) := by
  simp only [freeDigitF,FreeDigit,orS,sentLetterS,sat,andS,Not,exS,push]

def FreePath (w S X I b K z k q : V) : Prop :=
  maps q w w ∧ ∀ m j, val q m j ↔ m ∈ w ∧ FreeDigit S X I b K z k m j

def freePathF (w S X I b K z k q : Nat) : F :=
  both (mapsF q w w) <| .all <| .all <| iffF (valF (q+2) 1 0) <|
    both (.mem 1 (w+2)) (freeDigitF (S+2) (X+2) (I+2) (b+2) (K+2) (z+2) (k+2) 1 0)

theorem freePathS (s : Nat → V) (w S X I b K z k q : Nat) :
    sat (freePathF w S X I b K z k q) s ↔
      FreePath (s w) (s S) (s X) (s I) (s b) (s K) (s z) (s k) (s q) := by
  simp only [freePathF,FreePath,andS,mapsS,sat,iffS,valS,freeDigitS,push]

theorem Letters.readDigit (H : ZF V) {w d S C E Q X I b K k x n c y m j : V}
    (a : Letters w d S C X I) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (ik : inj K) (act : ActiveLetter X I b k x)
    (nm : val K n m) (nc : rel S b n c) (ny : val x n y) :
    SentLetter S X I b K k m j ↔ ActiveLetter X I c j y := by
  refine ⟨?_,fun s => ⟨x,n,c,y,act,nm,nc,ny,s⟩⟩
  rintro ⟨x',n',c',y',act',nm',nc',ny',s⟩
  have ex' := a.unique H act' act
  have en := ik n' n m nm' nm
  subst x'; subst n'
  have ec := ladderRankUnique lad nc' nc
  have ey := IU4103.unique ((limitDiagramRow tw bd lb x).mp (a.letterCode act)).1 ny' ny
  subst c'; subst y'
  exact s

theorem Letters.makeFreePath (H : ZF V) {w d S C E Q X I b K z : V}
    (a : Letters w d S C X I) (hw : omega w) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (ik : inj K) (zw : z ∈ w) (k : V) :
    ∃ p, maps p w w ∧ ∀ q, FreePath w S X I b K z k q ↔ q = p := by
  obtain ⟨p,gp,ep⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (FreeDigit S X I b K z k) (freeDigitF 2 3 4 5 6 7 8 1 0)
    (push S (push X (push I (push b (push K (push z fun _ => k))))))
    (by intros; simp only [freeDigitS,push]) (by
      intro m _
      by_cases send : ∃ j, SentLetter S X I b K k m j
      · obtain ⟨j,x,n,c,y,act,nm,nc,ny,s⟩ := send
        obtain ⟨l,lw,t⟩ := a.child hw act (show CodeChild S b x n c y from .inr ⟨lb,nc,ny⟩)
        have exact' (r : V) := a.readDigit (j := r) H lad tw bd lb ik act nm nc ny
        refine ⟨l,lw,fun r => ⟨?_,fun e => .inl ((exact' r).mpr (e.symm ▸ t))⟩⟩
        rintro (p|⟨no,_⟩)
        · exact a.literal H ((exact' r).mp p) t
        · exact (no ⟨j,(exact' j).mpr s⟩).elim
      · exact ⟨z,zw,fun r => ⟨fun t => (t.resolve_left (fun p => send ⟨r,p⟩)).2,
          fun e => .inr ⟨send,e⟩⟩⟩)
  exact ⟨p,gp,fun q => ⟨fun t => graphValUnique H t.1 gp fun m j =>
    (t.2 m j).trans (ep m j).symm,fun e => e.symm ▸ (show FreePath w S X I b K z k p from ⟨gp,ep⟩)⟩⟩

theorem FreePath.active (H : ZF V) {w d S C E Q X I b K z k p x n m c y j : V}
    (path : FreePath w S X I b K z k p) (a : Letters w d S C X I)
    (hw : omega w) (lad : ladder w d S) (tw : tower w d S C E Q)
    (bd : le b d) (lb : lim b) (ik : inj K) (act : ActiveLetter X I b k x)
    (nm : val K n m) (nc : rel S b n c) (ny : val x n y) (mj : val p m j) :
    ActiveLetter X I c j y := by
  have eq (r : V) := a.readDigit (j := r) H lad tw bd lb ik act nm nc ny
  obtain ⟨l,_,t⟩ := a.child hw act (show CodeChild S b x n c y from .inr ⟨lb,nc,ny⟩)
  exact (eq j).mp (((path.2 m j).mp mj).2.resolve_right fun p => p.1 ⟨l,(eq l).mpr t⟩)

theorem FreePath.blank {w S X I b K z k p m j : V}
    (path : FreePath w S X I b K z k p) (mj : val p m j)
    (stop : BlankLetter X I b k ∨ ¬ ∃ n, val K n m) : j = z := by
  refine (((path.2 m j).mp mj).2.resolve_left ?_).2
  rintro ⟨x,n,_,_,a,nm,_⟩
  exact stop.elim (fun e => e ⟨x,a⟩) (fun e => e ⟨n,nm⟩)

end IU4102.Native

import IU4102FreeSlot
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def RootFlag (S E d z t b x : V) : Prop :=
  lim d ∧ ∃ n y, RootCodeSource S d z t n b y ∧ rel E b x y

def rootFlagF (S E d z t b x : Nat) : F :=
  both (limF d) (ex (ex (both (rootCodeSourceF (S+2) (d+2) (z+2) (t+2) 1 (b+2) 0)
    (relF (E+2) (b+2) (x+2) 0))))

theorem rootFlagS (s : Nat → V) (S E d z t b x : Nat) :
    sat (rootFlagF S E d z t b x) s ↔
      RootFlag (s S) (s E) (s d) (s z) (s t) (s b) (s x) := by
  simp only [rootFlagF,RootFlag,andS,limS,exS,rootCodeSourceS,relS,push]

def LetterMember (S E d z t X I b c k m : V) : Prop :=
  ∃ x, ActiveLetter X I b k x ∧
    ((RootFlag S E d z t b x ∧ BlankLetter X I c m) ∨
      ∃ n y, val x n y ∧ ActiveLetter X I c m y)

def letterMemberF (S E d z t X I b c k m : Nat) : F :=
  ex <| both (activeLetterF (X+1) (I+1) (b+1) (k+1) 0) <|
    alt (both (rootFlagF (S+1) (E+1) (d+1) (z+1) (t+1) (b+1) 0)
      (blankLetterF (X+1) (I+1) (c+1) (m+1)))
      (ex (ex (both (valF 2 1 0) (activeLetterF (X+3) (I+3) (c+3) (m+3) 0))))

theorem letterMemberS (s : Nat → V) (S E d z t X I b c k m : Nat) :
    sat (letterMemberF S E d z t X I b c k m) s ↔
      LetterMember (s S) (s E) (s d) (s z) (s t) (s X) (s I) (s b) (s c) (s k) (s m) := by
  simp only [letterMemberF,LetterMember,exS,andS,activeLetterS,orS,rootFlagS,blankLetterS,valS,push]

def FreeMask (w a L W S E d z t X I b c j k U : V) : Prop :=
  ∀ l, l ∈ U ↔ l ∈ w ∧ ∃ m, FreeSlot a L W j l m ∧ LetterMember S E d z t X I b c k m

def freeMaskF (w a L W S E d z t X I b c j k U : Nat) : F :=
  .all <| iffF (.mem 0 (U+1)) <| both (.mem 0 (w+1)) <|
    ex <| both (freeSlotF (a+2) (L+2) (W+2) (j+2) 1 0)
      (letterMemberF (S+2) (E+2) (d+2) (z+2) (t+2) (X+2) (I+2) (b+2) (c+2) (k+2) 0)

theorem freeMaskS (s : Nat → V) (w a L W S E d z t X I b c j k U : Nat) :
    sat (freeMaskF w a L W S E d z t X I b c j k U) s ↔
      FreeMask (s w) (s a) (s L) (s W) (s S) (s E) (s d) (s z) (s t) (s X) (s I) (s b) (s c) (s j) (s k) (s U) := by
  simp only [freeMaskF,FreeMask,sat,iffS,andS,exS,freeSlotS,letterMemberS,push]

def FreeMasks (w a L W S E d z t X I b c i j V₀ : V) : Prop :=
  graph V₀ (el w) (fun U => sub U w) ∧ ∀ r U, val V₀ r U →
    ∃ k, FreeSlot a L W i r k ∧ FreeMask w a L W S E d z t X I b c j k U

def freeMasksF (w a L W S E d z t X I b c i j V₀ : Nat) : F :=
  both (maskGraphF w V₀) <| .all <| .all <| .imp (valF (V₀+2) 1 0) <|
    ex <| both (freeSlotF (a+3) (L+3) (W+3) (i+3) 2 0)
      (freeMaskF (w+3) (a+3) (L+3) (W+3) (S+3) (E+3) (d+3) (z+3) (t+3) (X+3) (I+3)
        (b+3) (c+3) (j+3) 0 1)

theorem freeMasksS (s : Nat → V) (w a L W S E d z t X I b c i j V₀ : Nat) :
    sat (freeMasksF w a L W S E d z t X I b c i j V₀) s ↔
      FreeMasks (s w) (s a) (s L) (s W) (s S) (s E) (s d) (s z) (s t) (s X) (s I) (s b) (s c) (s i) (s j) (s V₀) := by
  simp only [freeMasksF,FreeMasks,andS,maskGraphS,sat,valS,exS,freeSlotS,freeMaskS,push]

theorem makeFreeMasks (H : ZF V) {w a L W : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W) (S E d z t X I b c i j : V) :
    ∃ v, ∀ v', FreeMasks w a L W S E d z t X I b c i j v' ↔ v' = v := by
  let item := fun r U => ∃ k, FreeSlot a L W i r k ∧ FreeMask w a L W S E d z t X I b c j k U
  have test (r : V) (rw : r ∈ w) : ∃ U, sub U w ∧ ∀ U', item r U' ↔ U' = U := by
    obtain ⟨k,rk⟩ := freeSlotTotal (i := i) hw lad sp wd rw
    obtain ⟨U,e⟩ := sep H w (fun l => ∃ m, FreeSlot a L W j l m ∧ LetterMember S E d z t X I b c k m)
      (ex (both (freeSlotF 2 3 4 5 1 0) (letterMemberF 6 7 8 9 10 11 12 13 14 15 0)))
      (push a (push L (push W (push j (push S (push E (push d (push z (push t
        (push X (push I (push b (push c fun _ => k)))))))))))))
      (by intros; simp only [exS,andS,freeSlotS,letterMemberS,push])
    refine ⟨U,fun l lu => ((e l).mp lu).1,fun U' =>
      ⟨?_,fun eq => ⟨k,rk,eq.symm ▸ e⟩⟩⟩
    rintro ⟨k',rk',e'⟩
    have eq := freeSlotUnique hw lad sp wd rk' rk
    subst k'
    exact ext H fun l => (e' l).trans (e l).symm
  obtain ⟨v,gv,ev⟩ := codedGraph (A := el w) (T := fun U => sub U w) H ⟨w,fun _ => Iff.rfl⟩ item
    (ex (both (freeSlotF 3 4 5 6 2 0) (freeMaskF 7 3 4 5 8 9 10 11 12 13 14 15 16 17 0 1)))
    (push a (push L (push W (push i (push w (push S (push E (push d (push z (push t
      (push X (push I (push b (push c fun _ => j))))))))))))))
    (by intros; simp only [item,exS,andS,freeSlotS,freeMaskS,push]) test
  have t' : FreeMasks w a L W S E d z t X I b c i j v :=
    ⟨gv,fun r U rv => ((ev r U).mp rv).2⟩
  refine ⟨v,fun v' => ⟨?_,fun e => e.symm ▸ t'⟩⟩
  intro p
  exact sameGraph H p.1 gv fun r x _ rx ry =>
    unique gv ((ev r x).mpr ⟨(typed p.1 rx).1,p.2 r x rx⟩) ry

theorem freeSlotSurjective (H : ZF V) {w a L W i k : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wd : PhysicalWordBijections w a L W) (kw : k ∈ w) :
    ∃ r, r ∈ w ∧ FreeSlot a L W i r k := by
  by_cases idx : ∃ l n, AddressIndex a L i l n
  · obtain ⟨l,n,la,ni⟩ := idx
    have ll : lim l := by
      obtain ⟨_,lv,_⟩ := ni
      exact (typed lad.1 lv).1.2
    obtain ⟨ell,_,se⟩ := hw.1.2 n ((sp.omegaSlots l la ll n).mp ⟨i,ni⟩)
    obtain ⟨b,ib,gb,_,_⟩ := wd.slots l n i ell la ni se
    obtain ⟨t,gt,et⟩ := constantGraph (A := el ell) (B := el w) H ⟨ell,fun _ => Iff.rfl⟩ kw
    obtain ⟨r,tr⟩ := total gb gt
    exact ⟨r,(typed gb tr).2,.inr ⟨l,n,b,t,⟨la,ni⟩,ib,tr,(et n k).mpr ⟨succMem se,rfl⟩⟩⟩
  · exact ⟨k,kw,.inl ⟨idx,rfl⟩⟩

end IU4102.Native

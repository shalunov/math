import IU4101Interleave
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- Recursion is on the model ordinal. At the bottom the code is
unchanged. A positive row is the countable product of the earlier
rows specified by the ladder or by the immediate predecessor. -/
def Stage (w J z o L C i R f : V) := Iso C z i f ∧ ∀ x y, val f x y ↔ row C i x ∧
  ((void i ∧ y = x) ∨ (¬ void i ∧ Weave w J z o L i R x y))
def stageF (w J z o L C i R f : Nat) := both (isoF C z i f) <| .all <| .all <|
  iffF (valF (f+2) 1 0) <| both (rowF (C+2) (i+2) 1) <|
    alt (both (voidF (i+2)) (.eq 0 1)) (both (.imp (voidF (i+2)) .bot)
      (weaveF (w+2) (J+2) (z+2) (o+2) (L+2) (i+2) (R+2) 1 0))
theorem stageS (s : Nat → V) (w J z o L C i R f : Nat) :
    sat (stageF w J z o L C i R f) s ↔
      Stage (s w) (s J) (s z) (s o) (s L) (s C) (s i) (s R) (s f) := by
  simp only [stageF,Stage,andS,isoS,iffS,valS,rowS,orS,voidS,weaveS,sat,push,Not]

theorem stageTotal (H : ZF V) {w a J z o L C E Q i R : V} (ha : ord a) (pa : ¬ void a)
    (g : Grid w J z o) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ b, le b a → lim b → ∀ k, LadderDomain L b k ↔ k ∈ w)
    (ia : le i a) (fr : fam R (el i)) (pre : ∀ j f, val R j f → Iso C z j f) :
    ∃ f, ∀ t, Stage w J z o L C i R t ↔ t = f := by
  have pack (f : V) (s : Stage w J z o L C i R f) :
      ∀ t, Stage w J z o L C i R t ↔ t = f := by
    exact fun t => ⟨fun h => graphValUnique H h.1.1 s.1.1
      (fun x y => (h.2 x y).trans (s.2 x y).symm),fun e => e.symm ▸ s⟩
  by_cases p : void i
  · have iz := emptyEq H p g.zero
    subst i
    obtain ⟨f,gf,v⟩ := idGraph H (rowSet tw.1 ia) (B := row C z) (fun _ l => l)
    refine ⟨f,pack f ⟨⟨gf,?_,?_⟩,?_⟩⟩
    · exact fun x y u k l => ((v x u).mp k).2.symm.trans ((v y u).mp l).2
    · exact fun y m => ⟨y,(v y y).mpr ⟨m,rfl⟩⟩
    · intro x y
      exact (v x y).trans (and_congr_right fun _ =>
        ⟨fun m => .inl ⟨p,m⟩,fun l => l.elim And.right (fun q => (q.1 p).elim)⟩)
  have base (x : V) := zeroCode (x := x) tw (.inl (emptyBelow H g.zero ha pa)) g.zero
  have D : Routes w L C i R z := ⟨branches H lad tw ia dom p,fr,pre⟩
  obtain ⟨f,gf,v⟩ := makeGraph (B := row C z) H (rowSet tw.1 ia) (Weave w J z o L i R)
    (ex (both (pairF 1 2 0) (weaveF 3 4 5 6 7 8 9 2 0)))
    (push w (push J (push z (push o (push L (push i fun _ => R))))))
    (by intros; simp only [exS,andS,pairS,weaveS,push])
    (fun _ y _ l => (base y).mpr l.1)
    (by
      intro x hx
      obtain ⟨y,m⟩ := weaveExists H g base D hx
      exact ⟨y,fun t => ⟨fun k => weaveUnique H k m,fun e => e.symm ▸ m⟩⟩)
  refine ⟨f,pack f ⟨⟨gf,?_,?_⟩,?_⟩⟩
  · intro x u y k l
    obtain ⟨a',b⟩ := (v x y).mp k
    obtain ⟨c,d⟩ := (v u y).mp l
    exact unweaveUnique H g base D a' c b d
  · intro y hy
    obtain ⟨x,t⟩ := unweaveExists H g base D ((base _).mp hy)
    exact ⟨x,(v x y).mpr t⟩
  · intro x y
    exact (v x y).trans (and_congr_right fun _ =>
      ⟨fun m => .inr ⟨p,m⟩,fun l => l.elim (fun q => (p q.1).elim) And.right⟩)

def flatProgram : F := stageF 3 4 5 6 7 8 1 2 0
def flatEnv (w J z o L C : V) := push w (push J (push z (push o (push L fun _ => C))))
theorem flatRead (w J z o L C i R f : V) :
    FuncStep flatProgram (flatEnv w J z o L C) i R f ↔ Stage w J z o L C i R f := by
  simp only [FuncStep,flatProgram,flatEnv,stageS,push]

def Bank (w a J z o L C F' : V) := RecGraph flatProgram (flatEnv w J z o L C) a F'

theorem bankIso {w a J z o L C F' i f : V} (m : Bank w a J z o L C F') (k : val F' i f) :
    Iso C z i f := by
  obtain ⟨r,_,s⟩ := m.2 i f (typed m.1 k).1 k
  exact ((flatRead _ _ _ _ _ _ _ _ _).mp s).1

theorem bankExists (H : ZF V) {w a J z o L C E Q : V} (ha : ord a) (pa : ¬ void a)
    (g : Grid w J z o) (lad : ladder w a L) (tw : tower w a L C E Q)
    (dom : ∀ b, le b a → lim b → ∀ k, LadderDomain L b k ↔ k ∈ w) :
    ∃ F', Bank w a J z o L C F' := by
  apply internalFunctionalRecursion H ha _ a (.inr rfl)
  intro i R ia prev
  obtain ⟨f,v⟩ := stageTotal H ha pa g lad tw dom ia prev.1 (fun _ _ p =>
    bankIso (a := i) (show Bank w i J z o L C R from prev) p)
  exact ⟨f,fun x => (flatRead _ _ _ _ _ _ _ _ _).trans (v x)⟩
end IU4101.Charts

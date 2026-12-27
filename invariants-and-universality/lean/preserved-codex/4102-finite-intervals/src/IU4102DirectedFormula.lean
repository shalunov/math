import IU4102DirectedSuccessor
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def includedAtF (B E i x y : Nat) : F :=
  ex <| ex <| ex <| ex <| both (valF (B+4) (x+4) 3) <| both (valF (B+4) (y+4) 2) <|
    both (valF 3 (i+4) 1) <| both (valF 2 (i+4) 0) (hitF (E+4) (i+4) 1 0)

theorem includedAtS (s : Nat → V) (B E i x y : Nat) :
    sat (includedAtF B E i x y) s ↔ IncludedAt (s B) (s E) (s i) (s x) (s y) := by
  simp only [includedAtF,IncludedAt,exS,andS,valS,hitS,push]

def inclBeforeF (B E j x y : Nat) : F :=
  .all (.imp (.mem 0 (j+1)) (includedAtF (B+1) (E+1) 0 (x+1) (y+1)))

theorem inclBeforeS (s : Nat → V) (B E j x y : Nat) :
    sat (inclBeforeF B E j x y) s ↔ InclBefore (s B) (s E) (s j) (s x) (s y) := by
  simp only [inclBeforeF,InclBefore,sat,includedAtS,push]

def intoRawF (C d X f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (rowF (C+3) (d+3) 1) (both (.mem 0 (X+3)) (pairF 2 1 0)))))))
    (.all (.imp (rowF (C+1) (d+1) 0) (totalF (f+1) 0)))

theorem intoRawS (s : Nat → V) (C d X f : Nat) :
    sat (intoRawF C d X f) s ↔ graph (s f) (row (s C) (s d)) (el (s X)) := by
  simp only [intoRawF,graph,el,sat,andS,exS,rowS,pairS,totalS,push]

def directedF (C E X B R u d b j f : Nat) : F :=
  both (intoRawF C d X f) <| .all <| .all <| .all <| .all <|
    .imp (valF (f+4) 3 1) <| .imp (valF (f+4) 2 0) <| both (meetF (R+4) (u+4) 1 0) <|
    both (iffF (hitF (E+4) (b+4) 3 2) (includedAtF (B+4) (E+4) (j+4) 1 0))
      (.imp (hitF (E+4) (b+4) 3 2) (inclBeforeF (B+4) (E+4) (j+4) 1 0))

theorem directedS (s : Nat → V) (C E X B R u d b j f : Nat) :
    sat (directedF C E X B R u d b j f) s ↔
      DirectedPlacement (s C) (s E) (s X) (s B) (s R) (s u) (s d) (s b) (s j) (s f) := by
  simp only [directedF,andS,intoRawS,sat,valS,meetS,iffS,hitS,includedAtS,inclBeforeS,push]
  exact ⟨fun ⟨g,p⟩ => ⟨g,fun x y D U v l => (p x y D U v l).1,
    fun x y D U v l => (p x y D U v l).2.1,fun x y D U v l => (p x y D U v l).2.2⟩,
    fun p => ⟨p.map,fun x y D U v l => ⟨p.early x y D U v l,p.final x y D U v l,
      p.below x y D U v l⟩⟩⟩

def DirectedLength (a C E X B R d : V) : Prop :=
  ∀ u v, u ∈ v → le v a → tail u v d →
    ∃ b j f, succ b d ∧ succ j v ∧ le u j ∧ DirectedPlacement C E X B R u d b j f

def directedLengthF (a C E X B R d : Nat) : F :=
  .all <| .all <| .imp (.mem 1 0) <| .imp (alt (.mem 0 (a+2)) (.eq 0 (a+2))) <|
    .imp (tailF 1 0 (d+2)) <| ex <| ex <| ex <| both (succF 2 (d+5)) <| both (succF 1 3) <|
    both (alt (.mem 4 1) (.eq 4 1)) (directedF (C+5) (E+5) (X+5) (B+5) (R+5) 4 (d+5) 2 1 0)

theorem directedLengthS (s : Nat → V) (a C E X B R d : Nat) :
    sat (directedLengthF a C E X B R d) s ↔
      DirectedLength (s a) (s C) (s E) (s X) (s B) (s R) (s d) := by
  simp only [directedLengthF,DirectedLength,le,sat,orS,tailS,exS,andS,succS,directedS,push]

end IU4102.Native

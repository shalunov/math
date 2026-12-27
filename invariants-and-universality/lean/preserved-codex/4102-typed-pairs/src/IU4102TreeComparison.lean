import IU4102TreeDiagram
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def SameNode (E J J' i k l : V) : Prop :=
  ∃ f g x y, val J i f ∧ val J' i g ∧ val f k x ∧ val g l y ∧ rel E i x y

def sameNodeF (E J J' i k l : Nat) : F :=
  ex (ex (ex (ex (both (valF (J+4) (i+4) 3) (both (valF (J'+4) (i+4) 2)
    (both (valF 3 (k+4) 1) (both (valF 2 (l+4) 0) (relF (E+4) (i+4) 1 0))))))))

theorem sameNodeS (s : Nat → V) (E J J' i k l : Nat) :
    sat (sameNodeF E J J' i k l) s ↔
      SameNode (s E) (s J) (s J') (s i) (s k) (s l) := by
  simp only [sameNodeF,SameNode,exS,andS,valS,relS,push]

structure ReadDiagrams (w a L W P A G K M C E Q X B D D' J J' : V) : Prop where
  bank : FixedBank w a L C E W P A G K M X B
  nats : omega w
  height : ord a
  ladders : ladder w a L
  rows : tower w a L C E Q
  left : val B D J
  right : val B D' J'

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.trees : AddressTrees w a L W :=
  ⟨dgm.nats,dgm.height,dgm.ladders,dgm.bank.spaced,dgm.bank.words⟩

theorem ReadDiagrams.swap : ReadDiagrams w a L W P A G K M C E Q X B D' D J' J :=
  ⟨dgm.bank,dgm.nats,dgm.height,dgm.ladders,dgm.rows,dgm.right,dgm.left⟩

theorem ReadDiagrams.lraw : RawAddressData w a D :=
  (dgm.bank.raw D).mp ((dgm.bank.eval D J).mp dgm.left).1

theorem ReadDiagrams.leval : RawEvaluation w C a L W A G K M P D J :=
  ((dgm.bank.eval D J).mp dgm.left).2

theorem ReadDiagrams.readNode (jf : val J i f) (jg : val J' i g)
    (kx : val f k x) (ly : val g l y) : SameNode E J J' i k l ↔ rel E i x y := by
  refine ⟨?_,fun e => ⟨f,g,x,y,jf,jg,kx,ly,e⟩⟩
  rintro ⟨f',g',x',y',jf',jg',kx',ly',e⟩
  have ef := unique dgm.leval.1 jf' jf
  have eg := unique dgm.swap.leval.1 jg' jg
  subst f'; subst g'
  have ex := unique (dgm.bank.typedAt dgm.left jf) kx' kx
  have ey := unique (dgm.bank.typedAt dgm.right jg) ly' ly
  subst x'; subst y'
  exact e

theorem ReadDiagrams.symm (H : ZF V) (node : SameNode E J J' i k l) :
    SameNode E J' J i l k := by
  obtain ⟨f,g,x,y,jf,jg,kx,ly,e⟩ := node
  have ia := (typed dgm.leval.1 jf).1
  exact ⟨g,f,y,x,jg,jf,ly,kx,
    (towerEquiv H dgm.rows dgm.ladders dgm.height (.inl ia)).2.1 x y e⟩

theorem ReadDiagrams.extent (node : SameNode E J J' i k l) : i ∈ a ∧ k ∈ w ∧ l ∈ w := by
  obtain ⟨_,_,_,_,jf,jg,kx,ly,_⟩ := node
  exact ⟨(typed dgm.leval.1 jf).1,(typed (dgm.bank.typedAt dgm.left jf) kx).1,
    (typed (dgm.bank.typedAt dgm.right jg) ly).1⟩


end IU4102.Native

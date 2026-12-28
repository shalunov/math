import LoomCommands
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax

def Entry (V : ZFCModel.{0}) (o c z u π k x r : V.obj) :=
  V.mem r c ∧ ∃ p a s H, x = V.ordered p a ∧ a = V.ordered s H ∧ Commands V o c z u π k p s H r

theorem entry_uniform (o c z u π k x r : Nat) :
    Uniform (fun M s => Entry M (s o) (s c) (s z) (s u) (s π) (s k) (s x) (s r)) := by
  unfold Entry Commands Indices Instruction MarkedBit Position Address Fault Active MatchesWord
  repeat first | apply tagF | apply outF | apply memF | apply eqF | apply SyntaxAll.entryF |
    apply pairF | apply con | apply dis | apply SyntaxAll.cond | apply notF | apply toF | apply exF | apply allF

def LibraryOf (V : ZFCModel.{0}) (o c z u π k Q F : V.obj) :=
  (∀ x, V.mem x Q → ∃ r, V.atPair F x r ∧ Entry V o c z u π k x r) ∧
    ∀ x r t, V.mem x Q → V.atPair F x r → V.atPair F x t → r = t

def Printed (V : ZFCModel.{0}) (F Q h : V.obj) :=
  ∃ o c z u π k a b d, h = V.ordered o a ∧ a = V.ordered z b ∧ b = V.ordered u d ∧
    d = V.ordered π k ∧ (∀ x, V.mem x c ↔ V.sub x o) ∧ LibraryOf V o c z u π k Q F

theorem printed_code : ∃ φ, Encodes φ Printed := by
  change Uniform _
  unfold Printed LibraryOf
  repeat first | apply entry_uniform | apply memF | apply eqF | apply SyntaxAll.entryF |
    apply pairF | apply subF | apply con | apply SyntaxAll.cond | apply toF | apply exF | apply allF

theorem entry_def (V : ZFCModel.{0}) (o c z u π k x r : Nat) :
    V.D (fun s => Entry V (s o) (s c) (s z) (s u) (s π) (s k) (s x) (s r)) := by
  obtain ⟨_,h⟩ := entry_uniform o c z u π k x r
  exact ⟨_,h V⟩

theorem dictionary (M : Presentation (tripleOrder W)) (d : Grid V π) (k : V.obj) :
    ∃ F, LibraryOf V V.omega (C V) V.empty V.one π k M.carrier F := by
  let h := push V.omega (push (C V) (push V.empty (push V.one (push π (V.env k)))))
  obtain ⟨_,l⟩ := V.relate M.carrier (C V) h (fun s =>
    Entry V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) (by apply entry_def)
  change V.Rel M.carrier (C V) _ (Entry V V.omega (C V) V.empty V.one π k) at l
  obtain ⟨F,m,a⟩ := select l (fun x b => by
    obtain ⟨_,s,H,p₀,_,_,rfl⟩ := split_triple W ((M.valid _).mp b)
    obtain ⟨r,v,c⟩ := commands d p₀ k s H
    exact ⟨_,v,v,_,_,_,_,rfl,rfl,c⟩)
  exact ⟨F,fun _ i => ⟨_,(m.2 _ i).2,a _ i⟩,fun _ _ _ _ r t => (map_at m r).symm.trans (map_at m t)⟩

end IU13B2.Dyadic.InternalTree.Loom

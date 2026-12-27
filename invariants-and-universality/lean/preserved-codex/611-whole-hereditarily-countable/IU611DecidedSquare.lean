import IU611InitialSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem decidedSquare (dc : DCR M) (hc : Cantor M c) (er : EquivalenceOn M c r)
    (cl : LocalClosure J C) (k : Flat N C U A S V G)
    (name : Interprets J c r G B') (ma : N.mem A S) :
    ∃ P I, N.mem P S ∧ Product N P P I ∧ ∃ Z : Prop,
      ∀ b, Meets N G b → Traceable J G b → b I →
        ∀ x y, M.mem x c → M.mem y c → Records J G b x y → (M.atPair r x y ↔ Z) := by
  by_cases event : ∃ W, N.mem W G ∧ N.atPair B' N.empty W
  · obtain ⟨W,hw,pos⟩ := event
    obtain ⟨P,Q,hp,hq,_,p⟩ := (k.grid _).mp hw
    obtain ⟨I,i⟩ := productExists P P
    exact ⟨_,_,hp,i,True,fun _ m tr l _ _ hx hy xy => iff_true_intro
      (positiveSelf dc hc er cl k name hw pos hp hq p i m tr l hx hy xy)⟩
  obtain ⟨_,i⟩ := productExists A A
  refine ⟨_,_,ma,i,False,?_⟩
  intro b m tr _ _ _ hx hy xy
  apply iff_false_intro
  intro e
  obtain ⟨_,h,_,p⟩ := (name _ m tr _ _ hx hy xy).mpr e
  exact event ⟨_,h,p⟩

def VerticalMap (M : Sets.{u}) (c r k : M.obj) :=
  ∃ f, M.Map f c c ∧ (∀ x y, M.mem x c → M.mem y c → M.atPair r (M.app f x) (M.app f y)) ∧
    ∀ x y, M.mem x c → M.mem y c → M.atPair k (M.app f x) (M.app f y) → E0 M x y

end IU611.Fusion

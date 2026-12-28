import TreeTermFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

def Shape (M : ZFCModel.{0}) (o c s H : M.obj) :=
  (∀ x, M.mem x s → ∃ i k a b, M.mem i o ∧ M.mem k o ∧ M.mem a c ∧ M.mem b c ∧
    x = tag M i k a b) ∧
  (∃ n, M.mem n o ∧ M.Equinum s n) ∧ M.sub H c ∧
  (∃ n, M.mem n o ∧ M.Equinum H n) ∧ Stem M o c s

theorem shape (W : Stock V) : Shape V V.omega (C V) s H ↔ PairOK W s H := by
  unfold Shape PairOK
  rw [W.stemsets,W.handsets]
  have eq : V.sub s W.tags ↔ ∀ x, V.mem x s →
      ∃ i k a b, V.mem i V.omega ∧ V.mem k V.omega ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
        x = tag V i k a b :=
    forall_congr' fun _ => imp_congr_right fun _ => W.table _
  rw [eq]
  simp only [FiniteSet,and_assoc]

theorem shapeF (o c x y : Nat) : Uniform (fun M s => Shape M (s o) (s c) (s x) (s y)) := by
  unfold Shape
  repeat first | apply stemF | apply tagF | apply equiF | apply subF | apply memF | apply con
               | apply exF | apply allF | apply toF

def Condition (M : ZFCModel.{0}) (o c z x : M.obj) :=
  ∃ p y s H, x = M.ordered p y ∧ y = M.ordered s H ∧ Good M c o z p ∧
    Shape M o c s H ∧ ∀ i, M.mem i H → Has M p i

theorem condition (W : Stock V) : Condition V V.omega (C V) V.empty x ↔ Triple W x := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,v,g,l⟩
    exact (triple_iff _ _ _ _).mpr ⟨v,(shape W).mp g,l⟩
  intro h
  obtain ⟨_,_,_,v,g,l,rfl⟩ := split_triple W h
  exact ⟨_,_,_,_,rfl,rfl,v,(shape W).mpr g,l⟩

theorem conditionF (o c z x : Nat) :
    Uniform (fun M s => Condition M (s o) (s c) (s z) (s x)) := by
  unfold Condition Has
  repeat first | apply validF | apply shapeF | apply memF | apply pairF | apply entryF
               | apply con | apply exF | apply allF | apply toF

def Graph (M : ZFCModel.{0}) (o c z t : M.obj) :=
  ∃ x y, t = M.ordered x y ∧ Condition M o c z x ∧ Condition M o c z y ∧ StepBelow M o c x y

theorem graphF (o c z t : Nat) :
    Uniform (fun M s => Graph M (s o) (s c) (s z) (s t)) := by
  unfold Graph
  repeat first | apply conditionF | apply stepF | apply pairF | apply con | apply exF

theorem graph_pair (W : Stock V) : Graph V V.omega (C V) V.empty (V.ordered x y) ↔
    Refines (tripleOrder W) x y := by
  constructor
  · rintro ⟨_,_,e,v,u,l⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨(condition W).mp v,(condition W).mp u,l⟩
  exact fun h => ⟨_,_,rfl,(condition W).mpr h.1,(condition W).mpr h.2.1,h.2.2⟩
end SyntaxAll

end IU13B2.Dyadic.InternalTree

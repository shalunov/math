import RiseShift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

def Lifted (V : ZFCModel.{0}) (P L D B : V.obj) :=
  ∀ x, V.mem x B ↔ V.mem x P ∧ ∃ d, V.mem d D ∧ V.atPair L x d

def Lifts (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ D, V.mem D A → V.sub D P → ∃ B, V.mem B A ∧ Lifted V P L D B ∧
    ∀ x, V.mem x B → V.mem x A → ∃ d, V.mem d D ∧ V.mem d A ∧ V.atPair L x d

theorem lift_sets (h : Universe V k χ H) (i : V.mem P H) (L : V.obj) :
    Enough V H (Lifts V P L) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,b⟩ := V.relate T H (push P (V.env L)) (fun s =>
    ∃ D, s 0 = V.ordered D D ∧ Lifted V (s 2) (s 3) D (s 1)) (by unfold Lifted; int16410)
  obtain ⟨_,r⟩ := V.relate T H (V.env L) (fun s =>
    ∃ D x, s 0 = V.ordered D x ∧ V.mem (s 1) D ∧ V.atPair (s 2) x (s 1)) (by int16410)
  apply ((Fragment.collect t b).both (Fragment.collect t r)).apply
  rintro A _ ⟨m,n⟩ D a d
  obtain ⟨B,y⟩ := V.cut P (push D (V.env L)) (fun s => ∃ x,
    V.mem x (s 1) ∧ V.atPair (s 2) (s 0) x) (by int16410)
  obtain ⟨X,z,_,e,u⟩ := m _ _ a a ⟨B,h.subset i (fun _ j => ((y _).mp j).1),D,rfl,y⟩
  obtain rfl := (ordered_inj (M := V) e).1
  change Lifted V P L D X at u
  refine ⟨X,z,u,?_⟩
  intro x v w
  obtain ⟨q,q₀,l⟩ := ((u _).mp v).2
  obtain ⟨_,s,_,_,g,p,f⟩ := n _ _ a w ⟨q,h.transitive _ i _ (d _ q₀),D,x,rfl,q₀,l⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g
  exact ⟨_,p,s,f⟩

theorem full_demand (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (l : Lifted V P L D B) (d : DenseOn V Q L D) :
    DenseOn V P L B := by
  refine ⟨fun _ v => ((l _).mp v).1,?_⟩
  intro x m
  obtain ⟨y,w⟩ := prefix_exists V x a
  obtain ⟨z,k,u⟩ := d.2 y ((c _).mpr ⟨(it.projections.restrict _ ha _ _ m w).1,prefix_early w⟩)
  obtain ⟨v,i,g,f⟩ := past it m ha c w (d.1 _ k) u
  exact ⟨v,(l _).mpr ⟨i,z,k,f⟩,g⟩

def BelowOffer (V : ZFCModel.{0}) (L i d D y r : V.obj) :=
  V.mem r D ∧ V.atPair L r d ∧ Fits V L i y r

def Projected (V : ZFCModel.{0}) (P L i d D X : V.obj) :=
  ∀ y, V.mem y X ↔ V.mem y P ∧ early V y i ∧
    ((∃ r, BelowOffer V L i d D y r) ∨ ¬Bank13B2.common V P L y d)

def Retrieval (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ i d D, V.mem i A → V.mem d A → V.mem D A → V.sub D P →
    ∃ X, V.mem X A ∧ Projected V P L i d D X ∧
      ∀ y, V.mem y A → (∃ r, BelowOffer V L i d D y r) →
        ∃ r, V.mem r A ∧ BelowOffer V L i d D y r

end IU13B2.Dyadic.InternalTree.Rise

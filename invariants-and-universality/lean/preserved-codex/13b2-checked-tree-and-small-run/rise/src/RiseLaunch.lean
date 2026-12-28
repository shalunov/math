import RiseChange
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

open Fragment

def Launch (V : ZFCModel.{0}) (Q R a A : V.obj) :=
  ∃ X, V.mem X A ∧
    (∀ b, V.mem b X ↔ V.mem b Q ∧
      ∃ p u, V.mem p R ∧ V.atPair p a u ∧ Bank13B2.Prefix V p a b) ∧
    ∀ b, V.mem b A → V.mem b X →
      ∃ p u, V.mem p R ∧ V.mem p A ∧ V.atPair p a u ∧ Bank13B2.Prefix V p a b

def Locus (V : ZFCModel.{0}) (Q R a X : V.obj) :=
  ∀ b, V.mem b X ↔ V.mem b Q ∧
    ∃ p u, V.mem p R ∧ V.atPair p a u ∧ Bank13B2.Prefix V p a b

theorem launch (h : Universe V k χ H) (i : V.mem Q H) (j : V.mem R H) (a : V.obj) :
    Enough V H (fun A => V.mem Q A → Launch V Q R a A) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push Q (push R (V.env a)))
    (fun s => Locus V (s 2) (s 3) (s 4) (s 1))
    (by unfold Locus Bank13B2.Prefix; int16410)
  obtain ⟨_,u⟩ := V.relate T H (push R (V.env a))
    (fun s => ∃ x v, s 0 = V.ordered x x ∧ V.mem (s 1) (s 2) ∧ V.atPair (s 1) (s 3) v ∧
      Bank13B2.Prefix V (s 1) (s 3) x)
    (by unfold Bank13B2.Prefix; int16410)
  apply ((collect t r).both (collect t u)).apply
  rintro A _ ⟨c,g⟩ m
  obtain ⟨X,e⟩ := V.cut Q (push R (V.env a))
    (fun s => ∃ p u, V.mem p (s 1) ∧ V.atPair p (s 2) u ∧ Bank13B2.Prefix V p (s 2) (s 0))
    (by unfold Bank13B2.Prefix; int16410)
  obtain ⟨Y,y,b⟩ := c _ _ m m ⟨X,h.subset i (fun _ n => ((e _).mp n).1),e⟩
  change Locus V Q R a Y at b
  refine ⟨_,y,b,?_⟩
  intro x k l
  obtain ⟨p,v,z,d,w⟩ := ((b _).mp l).2
  obtain ⟨_,k',_,v',eq,z',d',w'⟩ := g _ _ k k ⟨p,h.transitive _ j _ z,x,v,rfl,z,d,w⟩
  obtain rfl := (ordered_inj (M := V) eq).1
  exact ⟨_,_,z',k',d',w'⟩

end IU13B2.Dyadic.InternalTree.Rise

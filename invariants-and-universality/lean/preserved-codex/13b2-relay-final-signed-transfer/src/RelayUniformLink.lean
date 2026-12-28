import RelayUniformAgree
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem Diagram.link (b : Diagram V π Y d r) (b' : Diagram V π X g s) (p : Grid V π)
    (a : inColumn V d Y U D) (a' : inColumn V g X U T) :
    ∃ f, columnLink V π r D s T f ∧ ∀ i j, V.mem i D → V.mem j T →
      (Bit V π f i j ↔ V.app d i = V.app g j) := by
  obtain ⟨f,k⟩ := V.cut V.omega (push π (push d (V.env g)))
    (fun z => ∃ i j x, Address V (z 1) i j (z 0) ∧ V.atPair (z 2) i x ∧ V.atPair (z 3) j x)
    (by unfold Address; int16410)
  change ∀ u, V.mem u f ↔ V.mem u V.omega ∧
    ∃ i j x, Address V π i j u ∧ V.atPair d i x ∧ V.atPair g j x at k
  have e (i j) (m : V.mem i D) (n : V.mem j T) :
      Bit V π f i j ↔ V.app d i = V.app g j := by
    have w := ((a.2 _).mp m).1
    have w' := ((a'.2 _).mp n).1
    constructor
    · rintro ⟨x,u,y⟩
      obtain ⟨_,_,_,_,z,t,t'⟩ := (k _).mp u
      obtain ⟨rfl,rfl⟩ := p.unique y z
      exact (map_at b.list t).trans (map_at b'.list t').symm
    intro j'
    obtain ⟨x,u,y⟩ := p.total w w'
    exact ⟨x,(k _).mpr ⟨u,i,j,_,y,(b.list.2 _ w).2,j'.symm ▸ (b'.list.2 _ w').2⟩,y⟩
  refine ⟨f,⟨(V.laws.power_spec _ _).mpr (fun _ j => ((k _).mp j).1),?_,?_,?_⟩,e⟩
  · intro i m
    have u := ((a.2 _).mp m).2
    obtain ⟨j,n,w⟩ := b'.onto _ (a'.1 _ u)
    have q := (a'.2 _).mpr ⟨n,w.symm ▸ u⟩
    exact ⟨j,q,(e _ _ m q).mpr w.symm⟩
  · intro j n
    have u := ((a'.2 _).mp n).2
    obtain ⟨i,m,w⟩ := b.onto _ (a.1 _ u)
    have q := (a.2 _).mpr ⟨m,w.symm ▸ u⟩
    exact ⟨i,q,(e _ _ q n).mpr w⟩
  intro i j m n w u v l t z
  rw [b.bit _ _ ((a.2 _).mp l).1 ((a.2 _).mp m).1,
    b'.bit _ _ ((a'.2 _).mp t).1 ((a'.2 _).mp n).1,(e _ _ m n).mp w,(e _ _ l t).mp z]

end IU13B2.Dyadic.InternalTree.Loom

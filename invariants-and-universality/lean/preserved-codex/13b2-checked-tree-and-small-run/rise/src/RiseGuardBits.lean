import RiseSigns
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
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

def BitGuard (V : ZFCModel.{0}) (θ : Formula) (P L Γ A : V.obj) :=
  ∀ a p x i, V.mem a A → V.mem p A → V.mem p P → V.atPair p a x → V.mem i V.omega →
    ∃ D, V.mem D A ∧ BitChoice V θ P L Γ a x i D

theorem choose_bit (V : ZFCModel.{0}) (θ : Formula) (P L Γ a x i : V.obj) :
    ∃ D, V.sub D P ∧ BitChoice V θ P L Γ a x i D := by
  obtain ⟨D,h⟩ := V.cut P (push P (push L (push Γ (push a (push x (V.env i))))))
    (fun e => early V (e 0) (e 4) ∧ (Yes V θ (e 3) (e 4) (e 5) (e 6) (e 0) ∨
      No V θ (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 0)))
    (by
      obtain ⟨_,h⟩ := (show Uniform (fun M e => early M (e 0) (e 4) ∧
        (Yes M θ (e 3) (e 4) (e 5) (e 6) (e 0) ∨ No M θ (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 0))) by
        unfold early support
        repeat first | apply yesF | apply noF | apply SyntaxAll.entryF | apply memF
                     | apply toF | apply con | apply dis | apply allF | apply exF)
      exact ⟨_,h V⟩)
  exact ⟨_,fun _ k => ((h _).mp k).1,h⟩

theorem bit_rule (it : Iteration V P L T D₀) (h : Universe V k χ H)
    (p₀ : V.mem P H) (θ : Formula) (Γ : V.obj) :
    Enough V H (fun A => Tuples V A → V.sub V.omega A → BitGuard V θ P L Γ A) := by
  obtain ⟨Y,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate Y H (push P (push L (V.env Γ))) (fun s =>
    ∃ a p x i z, s 0 = V.ordered z i ∧ z = V.ordered a p ∧ V.atPair p a x ∧
      BitChoice V θ (s 2) (s 3) (s 4) a x i (s 1)) (by
    repeat first | apply dBitChoice | apply ZFCModel.D.atPair | apply ZFCModel.D.orderedEq
                 | apply ZFCModel.D.both | apply ZFCModel.D.some)
  apply (Fragment.collect t r).apply
  intro A _ f y n a p x i a₀ p₁ p₂ v b
  obtain ⟨D,d,e⟩ := choose_bit V θ P L Γ a x i
  obtain ⟨_,j,_,_,_,_,_,k₀,rfl,u,z⟩ := f _ _ (y _ _ a₀ p₁) (n _ b)
    ⟨D,h.subset p₀ d,a,p,x,i,_,rfl,rfl,v,e⟩
  obtain ⟨l,rfl⟩ := ordered_inj (M := V) k₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  obtain rfl := ((it.conditions _).mp p₂).1.2.1 _ _ _ v u
  exact ⟨_,j,z⟩

theorem guards_dense (it : Iteration V P L T D₀) (k : Cut V P a Q)
    (l : BitChoice V θ₀ P L Γ a x i D) : DenseOn V Q L D := by
  refine ⟨fun _ y => (k _).mpr ⟨((l _).mp y).1,((l _).mp y).2.1⟩,?_⟩
  intro p j
  by_cases u : No V θ₀ P L Γ a x i p
  · obtain ⟨b,c⟩ := (k _).mp j
    exact ⟨_,(l _).mpr ⟨b,c,.inr u⟩,it.orderOn.refl _ b⟩
  unfold No at u
  push Not at u
  obtain ⟨q,y,z,f,h⟩ := u
  exact ⟨_,(l _).mpr ⟨y,z,.inl h⟩,f⟩

end IU13B2.Dyadic.InternalTree.Rise

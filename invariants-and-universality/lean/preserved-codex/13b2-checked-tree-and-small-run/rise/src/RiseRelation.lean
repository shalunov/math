import RisePacking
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

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

theorem relation_rows {X Y Z : K'.obj} {D A F : E'.obj}
    (p : Packed ι' ν' j' a X Y Z D A F) (l : JointRows ν' j' a D)
    (u : ι'.j V.omegaOne = K'.omegaOne) {x y : K'.obj}
    (m : K'.mem x (C K')) (n : K'.mem y (C K')) :
    InputRows K' K'.omega K'.omegaOne (ι'.j a) X Z x y ↔ E'.atPair A (j'.j x) (j'.j y) := by
  constructor
  · rintro ⟨b,i,r,v,k,t,w,z,d⟩
    rw [←u] at k t
    obtain ⟨_,v₀,rfl⟩ := (ι'.members _ _).mp v
    obtain ⟨_,k₀,rfl⟩ := (ι'.members _ _).mp k
    obtain ⟨_,t₀,rfl⟩ := (ι'.members _ _).mp t
    rw [((p _ _ v₀ k₀).1 _ m).mp w,((p _ _ v₀ t₀).1 _ n).mp z]
    exact ((p _ _ v₀ k₀).2.2 _ t₀).mp d
  intro z
  obtain ⟨_,_,_,b,i,r,s,t⟩ := l _ _ m n
  refine ⟨_,_,_,(ι'.mem _ _).mpr b, u ▸ (ι'.mem _ _).mpr i,u ▸ (ι'.mem _ _).mpr r,
    ((p _ _ b i).1 _ m).mpr s.symm,((p _ _ b r).1 _ n).mpr t.symm,?_⟩
  apply ((p _ _ b i).2.2 _ r).mpr
  rw [s,t]
  exact z

theorem function_rows {X Y Z : K'.obj} {D A F : E'.obj}
    (p : Packed ι' ν' j' a X Y Z D A F) (l : JointRows ν' j' a D)
    (u : ι'.j V.omegaOne = K'.omegaOne) {x y : K'.obj}
    (m : K'.mem x (C K')) (n : K'.mem y (C K')) :
    OutputRows K' K'.omega K'.omegaOne (ι'.j a) X Y x y ↔ j'.j y = E'.app F (j'.j x) := by
  constructor
  · rintro ⟨b,i,v,k,w,z⟩
    rw [←u] at k
    obtain ⟨_,v₀,rfl⟩ := (ι'.members _ _).mp v
    obtain ⟨_,k₀,rfl⟩ := (ι'.members _ _).mp k
    rw [((p _ _ v₀ k₀).1 _ m).mp w]
    exact ((p _ _ v₀ k₀).2.1 _ n).mp z
  intro z
  obtain ⟨_,_,_,b,i,_,s,_⟩ := l _ _ m m
  refine ⟨_,_,(ι'.mem _ _).mpr b, u ▸ (ι'.mem _ _).mpr i,
    ((p _ _ b i).1 _ m).mpr s.symm,((p _ _ b i).2.1 _ n).mpr ?_⟩
  rw [s]
  exact z

end IU13B2.Dyadic.InternalTree.Rise

import RiseRelation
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

def Restricts {K E : ZFCModel.{0}} (j : Inclusion K E) (A F : E.obj) :=
  ∃ B f, K.Rel (C K) (C K) B (fun x y => E.atPair A (j.j x) (j.j y)) ∧
    K.Map f (C K) (C K) ∧ ∀ x, K.mem x (C K) → j.j (K.app f x) = E.app F (j.j x)

theorem restriction {X Y Z : K'.obj} {D A F : E'.obj}
    (p : Packed ι' ν' j' a X Y Z D A F) (l : JointRows ν' j' a D)
    (u : ι'.j V.omegaOne = K'.omegaOne) : Restricts j' A F := by
  obtain ⟨B,f,b,m⟩ := decoded_graphs K' (ι'.j a) X Y Z
  have t (x y) (i : K'.mem x (C K')) (n : K'.mem y (C K')) :
      K'.atPair f x y ↔ j'.j y = E'.app F (j'.j x) :=
    (m.2 _ _ i n).trans (function_rows p l u i n)
  have r : K'.Rel (C K') (C K') f (fun x y => j'.j y = E'.app F (j'.j x)) := ⟨m.1,t⟩
  have exists' (x) (i : K'.mem x (C K')) : ∃ y, K'.mem y (C K') ∧ j'.j y = E'.app F (j'.j x) := by
    obtain ⟨a,b,_,a₀,b₀,_,v,_⟩ := l x x i i
    obtain ⟨y,n,z⟩ := read_row K' Y (ι'.j a) (ι'.j b)
    exact ⟨y,n,(((p _ _ a₀ b₀).2.1 _ n).mp z).trans (congrArg (E'.app F) v)⟩
  obtain ⟨v,_⟩ := r.map (by
    intro x i
    obtain ⟨y,n,w⟩ := exists' x i
    exact ⟨y,n,w,fun _ _ k => j'.inj _ _ (k.trans w.symm)⟩)
  exact ⟨B,f,⟨b.1,fun _ _ i n => (b.2 _ _ i n).trans (relation_rows p l u i n)⟩,
    v,fun _ i => (t _ _ i (v.2 _ i).1).mp (v.2 _ i).2⟩

end IU13B2.Dyadic.InternalTree.Rise

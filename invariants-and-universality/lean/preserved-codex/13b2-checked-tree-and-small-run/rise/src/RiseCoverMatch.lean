import RiseFrequent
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

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}

def PieceMatch (V : ZFCModel.{0}) (r x y g j : V.obj) :=
  ∀ a, V.mem a V.omegaOne → ∃ n, V.mem n V.omegaOne ∧ V.mem a n ∧
    Piece V V.omega (C V) r j (V.app x n) ∧ V.atPair g (V.app x n) (V.app y n)

theorem cover_match (s : Series V r) (h : LimitGraph V r g) (c : ContinuousCover V r g H)
    (m : V.Map x V.omegaOne (C V)) (n : V.Map y V.omegaOne (C V)) (w : UnboundedMatch V x y f)
    (d : ∀ a b, V.atPair f a b → ∃ j, V.mem j V.omega ∧ Rate V r a b j) :
    ∃ j, V.mem j V.omega ∧ PieceMatch V r x y (V.app H j) j := by
  obtain ⟨R,p⟩ := V.relate V.omega V.omegaOne
    (push V.omega (push (C V) (push r (push x (push y (V.env g))))))
    (fun t => ∃ a b, V.atPair (t 5) (t 1) a ∧ V.atPair (t 6) (t 1) b ∧
      Piece V (t 2) (t 3) (t 4) (t 0) a ∧ V.atPair (t 7) a b)
    (by repeat first | apply piece_def | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change V.Rel V.omega V.omegaOne R (fun j i => ∃ a b, V.atPair x i a ∧ V.atPair y i b ∧
    Piece V V.omega (C V) r j a ∧ V.atPair g a b) at p
  obtain ⟨j,q,l⟩ := frequent (R := R) ⟨p.1,fun _ _ _ _ => Iff.rfl⟩ (by
    intro a u
    obtain ⟨i,b,e,t⟩ := w _ u
    obtain ⟨_,i₀,o⟩ := d _ _ t
    have z := limit_at s h (m.2 _ b).1 (n.2 _ b).1 i₀ o
    exact ⟨_,_,i₀,b,e,(p.2 _ _ i₀ b).mpr ⟨_,_,(m.2 _ b).2,(n.2 _ b).2,in_piece i₀ o,
      z ▸ (h.1.2 _ (m.2 _ b).1).2⟩⟩)
  refine ⟨j,q,?_⟩
  intro a u
  obtain ⟨i,b,e,t⟩ := l _ u
  obtain ⟨_,_,y₀,y₁,v,z⟩ := (p.2 _ _ q b).mp t
  obtain rfl := map_at m y₀
  obtain rfl := map_at n y₁
  obtain ⟨f₀,_,r₀⟩ := c.2 _ q
  have eq := (r₀ _ (m.2 _ b).1 v).1.trans (map_at h.1 z)
  exact ⟨i,b,e,v,eq ▸ (f₀.1.2 _ (m.2 _ b).1).2⟩

end IU13B2.Dyadic.InternalTree.Rise

import RiseClassBank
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


theorem dense_size (sys : System V P L T D₀ φ₀ ψ₀) (hc : CH V) :
    ∃ X, DenseOn V P L X ∧ V.AtMost X V.omegaTwo := by
  obtain ⟨θ,e⟩ := lamp_code
  obtain ⟨Γ,c⟩ := chart_all sys e
  obtain ⟨H,F,ω,s,r,d⟩ := validation sys θ Γ
  obtain ⟨K,k⟩ := class_bank V θ P L Γ H F
  obtain ⟨_,w⟩ := V.relate K P (V.env L)
    (fun t => ∀ q, V.mem q (t 0) → V.atPair (t 2) (t 1) q) (by int16410)
  change V.Rel K P _ (fun U p => ∀ q, V.mem q U → V.atPair L p q) at w
  obtain ⟨a,l,b⟩ := select w (by
    intro U m
    obtain ⟨_,_,i,z⟩ := (k _).mp m
    exact class_master sys c d i z)
  obtain ⟨X,y⟩ := V.cut P (V.env a) (fun t => ∃ U, V.atPair (t 1) U (t 0)) (by int16410)
  change ∀ x, V.mem x X ↔ V.mem x P ∧ ∃ U, V.atPair a U x at y
  refine ⟨X,⟨fun _ m => ((y _).mp m).1,?_⟩,?_⟩
  · intro p h
    obtain ⟨_,_,U,t,_,j,z⟩ := class_at sys.iter ω s r θ Γ h
    have u := (k U).mpr ⟨_,_,t,z⟩
    exact ⟨_,(y _).mpr ⟨(l.2 _ u).1,_,(l.2 _ u).2⟩,b U u p j⟩
  obtain ⟨_,v⟩ := V.relate X K (V.env a) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel X K _ (fun x U => V.atPair a U x) at v
  refine trans (disjoint_codes v ?_ fun _ _ _ _ _ _ j h =>
    (map_at l j).symm.trans (map_at l h)) (class_bound hc k)
  intro x h
  obtain ⟨_,i⟩ := ((y _).mp h).2
  exact ⟨_,(pair_domain l i).1,i⟩

end IU13B2.Dyadic.InternalTree.Rise

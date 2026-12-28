import RiseLonger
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

theorem fixed_layer (h : Stem V V.omega (C V) t) (e : V.sub s t)
    (n : V.mem i V.omega) (q : V.mem k V.omega) (u : Term V V.omega (C V) s i k)
    (l : V.mem m V.omega) (a : V.mem x (C V)) (b : V.mem y (C V)) (r : Row V t i m x y) :
    Row V s i m x y := by
  obtain ⟨_,_,d,z⟩ := h
  obtain ⟨w,_,j⟩ := d _ (z _ n _ l _ a _ b r)
  obtain ⟨v,v₀,c,_⟩ := u.2.1 _ (zero_real V) (fun _ p => (V.laws.empty_spec _ p).elim)
  have eq := (j.1 _ q _ (zero_real V) _ v₀ (e _ c)).1
  obtain ⟨p,sub,_⟩ := j.1 _ l _ a _ b r
  subst w
  subst m
  obtain ⟨_,h₀,y₀,f⟩ := u.2.1 _ a sub
  obtain ⟨_,_,_,g⟩ := j.2.1 _ a sub
  obtain rfl := (g _ b r).trans (g _ h₀ (e _ y₀)).symm
  exact y₀

theorem copy_term (u : Term V V.omega (C V) s i k)
    (q : ∀ m, V.mem m V.omega → ∀ x, V.mem x (C V) → ∀ y, V.mem y (C V) →
      (Row V s i m x y ↔ Row V t i m x y)) (l : V.mem k V.omega) :
    Term V V.omega (C V) t i k := by
  refine ⟨fun _ a _ b _ c d => u.1 _ a _ b _ c ((q _ a _ b _ c).mpr d),?_,?_⟩
  · intro a h e
    obtain ⟨b,m,z,v⟩ := u.2.1 _ h e
    exact ⟨_,m,(q _ l _ h _ m).mp z,fun _ y p => v _ y ((q _ l _ h _ y).mpr p)⟩
  intro j h
  obtain ⟨_,a,_,b,_,c,_,d,m,n,v⟩ := u.2.2 _ h
  exact ⟨_,a,_,b,_,c,_,d,(q _ l _ a _ b).mp m,(q _ l _ c _ d).mp n,v⟩

end IU13B2.Dyadic.InternalTree.Rise

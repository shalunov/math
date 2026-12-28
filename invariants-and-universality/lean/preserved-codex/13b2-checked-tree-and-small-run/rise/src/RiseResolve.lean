import RiseJointGraph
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


def Resolved (V : ZFCModel.{0}) (T D p q r a v : V.obj) :=
  ∃ t, Bank13B2.Prefix V r a t ∧ Both V T D a p q t v

theorem resolve_next (sys : System V P L T D₀ φ₀ ψ₀) (q₀ : V.mem q P)
    (z : JointGraph V T D₀ p q r) (ha : V.mem a V.omegaTwo) (y : V.atPair r a v)
    (l : ∀ i, V.mem i a → ∀ w, V.atPair r i w → Resolved V T D₀ p q r i w) :
    Resolved V T D₀ p q r a v := by
  obtain ⟨t,pr⟩ := prefix_exists V r a
  obtain ⟨b,pb,e,f,g⟩ := z.2.2 _ _ y
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have it := sys.iter
  have t₀ := allowed_prefix pr o z.1 (T := T) (by
    intro i w h j
    obtain ⟨x,u,d,_⟩ := l _ j _ h
    exact ⟨x,_,u,rfl,d⟩) it
  have b₀ := prefix_condition it q₀ o pb
  have le : V.atPair L t b := by
    apply (it.order _ _ t₀ b₀).mpr
    intro i w d
    obtain ⟨j,k⟩ := (restrict_pair pb _ _).mp d
    obtain ⟨x,x₀⟩ := (z.2.1 i).mpr (.inr ⟨_,j⟩)
    obtain ⟨c,pc,_,_,a₀⟩ := l _ k _ x₀
    refine ⟨x,(restrict_pair pr _ _).mpr ⟨x₀,k⟩,?_⟩
    exact (a₀ _ j).imp_right fun u => ⟨c,(Bank13B2.shorten pr (o.1 _ k)).mpr pc,u⟩
  obtain ⟨Q,k⟩ := cut_exists V P a
  obtain ⟨R,h⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_,_,_,_,_⟩ := mount sys ha k h
  have d (x) (i : BelowSlot V D₀ a b v x) : BelowSlot V D₀ a t v x :=
    fun _ j => (i _ j).imp_right (s.persistent _ _ _ _ ((k _).mpr ⟨b₀,prefix_early pb⟩)
      ((k _).mpr ⟨t₀,prefix_early pr⟩) le)
  exact ⟨t,pr,it.strengthen _ _ _ _ ha b₀ t₀ (prefix_early pb) (prefix_early pr) le e,d _ f,d _ g⟩

end IU13B2.Dyadic.InternalTree.Rise

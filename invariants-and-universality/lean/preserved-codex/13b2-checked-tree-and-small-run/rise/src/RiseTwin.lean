import RiseSharedEdge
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

theorem twin (sys : System V P L T D₀ φ₀ ψ₀) (c : Charts V θ₀ P L T D₀ Γ)
    (l : Lifts V P L A) (d : BitGuard V θ₀ P L Γ A)
    (m : Reading.Master V P L A r) (f₀ : V.Map f V.omega A) (g₀ : V.Map g V.omega B)
    (dom : ClosedDomains V P B) (h : Mirrors V θ₀ P L Γ A B f g β)
    (o : V.Ordinal β) (y : V.sub β V.omegaTwo) :
    FixedThrough V P L D₀ f g r β := by
  let Fault := fun z : Nat → V.obj =>
    ∃ p q s v, Doubles V (z 1) (z 2) p q ∧ V.mem p (z 3) ∧ V.mem q (z 3) ∧ V.mem s (z 3) ∧
      V.atPair (z 4) s (z 5) ∧ V.atPair (z 4) s p ∧ V.atPair q (z 0) v ∧
      ¬ ∃ w, V.atPair s (z 0) w ∧ extendsAt V (z 6) s (z 0) w v
  have d₀ : V.D Fault := by
    unfold Fault Doubles extendsAt Bank13B2.Prefix
    have line (a b c d e : Nat) : V.D (fun s =>
        V.atPair (s a) (s b) (V.ordered (s c) (V.ordered (s d) (s e)))) := by
      obtain ⟨_,w⟩ := linkF a b c d e
      exact ⟨_,w V⟩
    int16410
    apply line
  obtain ⟨X,t⟩ := V.cut β (push f (push g (push P (push L (push r (V.env D₀)))))) Fault d₀
  change ∀ a, V.mem a X ↔ V.mem a β ∧
    ∃ p q s v, Doubles V f g p q ∧ V.mem p P ∧ V.mem q P ∧ V.mem s P ∧
      V.atPair L s r ∧ V.atPair L s p ∧ V.atPair q a v ∧
      ¬ ∃ w, V.atPair s a w ∧ extendsAt V D₀ s a w v at t
  intro p q s i j k u v w x a b z
  apply Classical.byContradiction
  intro n
  obtain ⟨a',k',min⟩ := V.laws.foundation _ (nonempty_set
    ((t _).mpr ⟨b,_,_,_,_,i,j,k,u,v,w,z,n⟩))
  obtain ⟨a₁,p',q',s',v',i',j',e',u',v'',w',z',n'⟩ := (t _).mp k'
  obtain ⟨_,r₁,r₂⟩ := i'
  refine n' (shared_edge sys c l d m h (y _ a₁) a₁
    (dom _ _ e' (pair_domain g₀ r₂).2 ⟨_,z'⟩) ?_ ⟨_,r₁,r₂⟩ j' (pair_domain f₀ r₁).2 e' u' v'' w' z')
  intro p q s i j k u v w x a b z
  exact Classical.byContradiction fun n => min x b ((t _).mpr
    ⟨o.1 _ a₁ _ b,_,_,_,_,i,j,k,u,v,w,z,n⟩)

end IU13B2.Dyadic.InternalTree.Rise

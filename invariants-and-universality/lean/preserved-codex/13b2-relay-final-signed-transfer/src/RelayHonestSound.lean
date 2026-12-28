import RelayHonestSource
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

variable {r t : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

theorem soundPanel.possible [Countable V.obj]
    (a : soundPanel sys c₀ N' r l fullQueries S π z x y β)
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (g : Grid V π) : codedPossible N' r π z x y β := by
  obtain ⟨U,Y,B,R,F,q',s,n,b,k,i,o,l₀,t₀,w⟩ := a
  exact aligned_vote u d v j h m g n b k i o l₀ t₀ (w _ (b.pair.generic.inside _ i).2)

theorem soundPanel.numeric {a : Plate V} (h : signedPanel V forms π S N'.carrier N'.edges
    (refArgs V r π z) a) (w : alphabet V J S)
    (u : soundPanel sys c₀ N' r l forms S π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (b : V.mem x (C V)) (c : V.mem y (C V)) :
    openDigits V (certifiedProbe (registered V π z) β) l forms a π z x y β := by
  obtain ⟨U,Y,B,R,F,q',s,n,b₀,k,i,o,l₀,t₀,_⟩ := u
  exact openPanel.encode h w.transitive ⟨U,Y,B,R,F,q',s,n,b₀,k,i,o,l₀,t₀⟩ g m b c

theorem sound_equivalence [Countable V.obj]
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (g : Grid V π) (n : V.mem z (C V)) (i : V.mem x (C V)) (k : V.mem y (C V))
    (a : readSide N' (probes V r π z x y) (decidingLaws l)) :
    codedPossible N' r π z x y β ↔ soundPanel sys c₀ N' r l fullQueries S π z x y β :=
  ⟨fun b => sound_sample sys c₀ j N' r h g n i k v β b a fullQueries,
    fun b => b.possible u d v j h m g⟩

end IU13B2.Dyadic.InternalTree.Loom

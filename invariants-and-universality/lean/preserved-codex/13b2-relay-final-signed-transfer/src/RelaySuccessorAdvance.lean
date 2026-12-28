import RelayStepMix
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

theorem Reindex.successor_advance [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (sys : System V P L T D₀ φ ψ) (a₀ : V.mem a A) (i : V.mem a V.omegaTwo) :
    advance V P L A f a (V.succ a) := by
  intro u v Q X R Y l m c e n j b N F r
  obtain rfl := map_at w.pick.1.c.maps.1 l
  obtain rfl := map_at w.pick.1.c.maps.1 m
  obtain ⟨_,_,z,t⟩ := w.shorter a₀ i
  rw [t] at j
  obtain ⟨s,_,_,_,_,w₁⟩ := mount sys i c n
  obtain ⟨d,_,_,_,_,w₂⟩ := mount sys z e j
  exact w.step_mix sys s w₁ a₀ w₂ r

theorem Reindex.identity_advance (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (a : V.obj) : advance V P L A f a a := by
  intro u v Q X R Y l m c e n j b N F r
  have eq := (map_at w.pick.1.c.maps.1 l).symm.trans (map_at w.pick.1.c.maps.1 m)
  subst v
  have x := V.laws.ext Q R fun p => (c p).trans (n p).symm
  have y := V.laws.ext X Y fun p => (e p).trans (j p).symm
  subst Y R
  obtain ⟨l,t⟩ := (e _).mp r.1
  exact ⟨b,N,earlier_prefix it l t,r,fun _ _ _ _ _ _ => Iff.rfl⟩

end IU13B2.Dyadic.InternalTree.Loom

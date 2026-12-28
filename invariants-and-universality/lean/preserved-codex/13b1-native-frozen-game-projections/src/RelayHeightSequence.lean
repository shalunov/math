import RelayHeightRealize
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

def ordinalSamples (V : ZFCModel.{0}) (π f : V.obj) :=
  V.Map f V.omegaOne (C V) ∧ ∀ a, V.mem a V.omegaOne →
    relationWF V V.omega π (V.app f a) ∧
      ∃ i, V.mem i V.omega ∧ reachesHeight V V.omega π (V.app f a) i a

theorem ordinalSamples.exists (d : Grid V π) : ∃ f, ordinalSamples V π f := by
  obtain ⟨_,h⟩ := V.relate V.omegaOne (C V) (push V.omega (V.env π))
    (fun s => relationWF V (s 2) (s 3) (s 1) ∧
      ∃ i, V.mem i (s 2) ∧ reachesHeight V (s 2) (s 3) (s 1) i (s 0))
    (by unfold relationWF reachesHeight Bit Address; int16410)
  change V.Rel V.omegaOne (C V) _ (fun a x => relationWF V V.omega π x ∧
    ∃ i, V.mem i V.omega ∧ reachesHeight V V.omega π x i a) at h
  obtain ⟨f,m,t⟩ := select h (fun _ n => realize_height d n)
  exact ⟨f,m,t⟩

theorem ordinalSamples.bound (p : ordinalSamples V π f) (d : Grid V π) (a : BorelC V B)
    (z : ∀ x, V.mem x B → relationWF V V.omega π x) :
    ∃ α, V.mem α V.omegaOne ∧
      ∀ b, V.mem b V.omegaOne → V.mem α b → ¬V.mem (V.app f b) B := by
  obtain ⟨R,h⟩ := V.relate V.omega V.omegaOne (push V.omega (push π (push f (V.env B))))
    (fun s => ∃ x, V.atPair (s 4) (s 1) x ∧ V.mem x (s 5) ∧
      reachesHeight V (s 2) (s 3) x (s 0) (s 1))
    (by unfold reachesHeight Bit Address; int16410)
  change V.Rel V.omega V.omegaOne R (fun i b => ∃ x, V.atPair f b x ∧ V.mem x B ∧
    reachesHeight V V.omega π x i b) at h
  by_contra! e
  obtain ⟨i,k,l⟩ := Rise.frequent (R := R) ⟨h.1,fun _ _ _ _ => Iff.rfl⟩ (by
    intro α m
    obtain ⟨b,v,u,r⟩ := e _ m
    obtain ⟨_,n,t⟩ := (p.2 _ v).2
    exact ⟨_,_,n,v,u,(h.2 _ _ n v).mpr ⟨_,(p.1.2 _ v).2,r,t⟩⟩)
  apply borel_height_bound d a z k
  intro α m
  obtain ⟨b,v,u,r⟩ := l _ m
  obtain ⟨x,_,o,t⟩ := (h.2 _ _ k v).mp r
  exact ⟨b,x,v,u,o,t⟩

end IU13B2.Dyadic.InternalTree.Loom

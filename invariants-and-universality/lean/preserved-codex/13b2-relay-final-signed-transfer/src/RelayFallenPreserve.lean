import RelayFallenReflect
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

open IU11121.Hull

theorem Collapse.identity_below (h : Fragment.Collapse V X A U f forms)
    (t : V.isTrans S) (s : V.sub S A) (a : V.mem x A) (u : V.sub x S) :
    V.app f x = x := by
  obtain ⟨D,d⟩ := V.cut S (V.env f) (fun r => ¬ V.atPair (r 1) (r 0) (r 0)) (by int16410)
  change ∀ y, V.mem y D ↔ V.mem y S ∧ ¬ V.atPair f y y at d
  have g (i) (m : V.mem i A) (z : V.sub i S)
      (e : ∀ j, V.mem j i → V.app f j = j) : V.app f i = i := by
    apply V.laws.ext
    intro j
    rw [h.graph.image m]
    constructor
    · rintro ⟨k,_,l,rfl⟩
      rwa [e k l]
    intro l
    exact ⟨_,s _ (z _ l),l,e _ l⟩
  apply g _ a u
  intro y m
  by_contra ne
  have j := (d _).mpr ⟨u _ m,fun i => ne (map_at h.maps.1 i)⟩
  obtain ⟨k,i,o⟩ := V.laws.foundation D (fun z => V.laws.empty_spec _ (z ▸ j))
  obtain ⟨b,n⟩ := (d _).mp i
  have v := s _ b
  apply n
  have e : V.app f k = k := by
    apply g k v (t _ b)
    intro j l
    by_contra n'
    exact o _ l ((d _).mpr ⟨t _ b _ l,fun p => n' (map_at h.maps.1 p)⟩)
  simpa only [e] using (h.maps.1.2 _ v).2

end IU13B2.Dyadic.InternalTree.Loom

import RelaySceneOperations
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

theorem scene.real (V : ZFCModel.{0}) (i : Nat) : scene V (fun _ s => V.mem (s i) (C V)) := by
  refine ⟨Recordable.real V (i+1),?_⟩
  intro π _ F h
  exact (constant_event V True).agree (fun _ u => (iff_true_intro (((h i).1.2 _ u).1)).symm)

theorem scene.mem (V : ZFCModel.{0}) (i j : Nat) :
    scene V (fun _ s => V.mem (s i) (s j)) := by
  refine ⟨Recordable.atom V (i+1) (j+1),?_⟩
  intro π _ F h
  obtain ⟨_,k⟩ := V.relate V.omega (C V) (push (F i) (V.env (F j)))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∧ ∃ y, V.atPair (s 3) (s 1) y ∧ V.mem (s 0) y)
    (by int16410)
  change V.Rel V.omega (C V) _ (fun n t => V.atPair (F i) t n ∧ ∃ y, V.atPair (F j) t y ∧ V.mem n y) at k
  have w := event_some k (by
    intro n r
    apply ((pull_event (h i) (event_fixed (digit_is_real r))).both
      (pull_event (h j) (bit_event V n))).agree
    intro t u
    constructor
    · rintro ⟨e,v⟩
      exact ⟨e ▸ ((h i).1.2 _ u).2,_,((h j).1.2 _ u).2,v⟩
    rintro ⟨a,y,z,v⟩
    exact ⟨map_at (h i).1 a,(map_at (h j).1 z).symm ▸ v⟩)
  apply w.agree
  intro t u
  constructor
  · rintro ⟨n,_,p,y,q,r⟩
    change V.mem (V.app (F i) t) (V.app (F j) t)
    rwa [map_at (h i).1 p,map_at (h j).1 q]
  intro l
  exact ⟨_,(V.laws.power_spec _ _).mp (((h j).1.2 _ u).1) _ l,
    ((h i).1.2 _ u).2,_,((h j).1.2 _ u).2,l⟩

theorem scene.nat (V : ZFCModel.{0}) (i : Nat) : scene V (fun _ s => V.mem (s i) V.omega) := by
  refine ⟨Recordable.nat V (i+1),?_⟩
  intro π g F h
  obtain ⟨f,m,w⟩ := atReal_constant V ((V.laws.power_spec V.omega V.omega).mpr (refl _))
  have k : ∀ j, BorelMap V (push f F j) := by
    intro j
    cases j with
    | zero => exact m
    | succ j => exact h j
  apply ((scene.mem V (i+1) 0).shows π g _ k).agree
  intro t u
  change V.mem (V.app (F i) t) (V.app f t) ↔ V.mem (V.app (F i) t) V.omega
  rw [w _ u]

end IU13B2.Dyadic.InternalTree.Loom

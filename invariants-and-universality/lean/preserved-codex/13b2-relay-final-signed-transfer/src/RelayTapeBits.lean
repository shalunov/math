import RelayPointTest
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

def tapeBits (V : ZFCModel.{0}) (o J B F π g t : V.obj) :=
  ∀ i a n, V.atPair g i a → V.mem n o → (Bit V π t i n ↔ V.mem a J ∧ ByWitness V B F a n)

theorem tape_bits (d : Collects V J B F v) :
    TapeOf V π g v t ↔ tapeBits V V.omega J B F π g t := by
  unfold TapeOf tapeBits
  refine forall_congr' fun _ => forall_congr' fun a => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun i => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨y,h,l⟩
    obtain ⟨_,m,w⟩ := d.1.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
    exact ⟨m,((d.2 _ m _).mp l).2⟩
  rintro ⟨q,y⟩
  exact ⟨_,(d.1.2 _ q).2,(d.2 a q n).mpr ⟨i,y⟩⟩

theorem tape_input (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    (t : (extension M g).obj) :
    let e := checkInclusion M g
    let E := extension M g
    inputTape M g r t ↔ E.mem t (C E) ∧
      tapeBits E E.omega (e.j V.omegaTwo) (e.j r.observer) (filterObj M g) (e.j r.grid) (e.j r.listing) t := by
  intro e E
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨v,d,l⟩
    exact (tape_bits d).mp l
  intro h
  obtain ⟨v,d⟩ := collect_stems E (e.j V.omegaTwo) (e.j r.observer) (filterObj M g)
  exact ⟨v,d,(tape_bits d).mpr h⟩

def playsAt (V : ZFCModel.{0}) (π i t w : V.obj) :=
  V.mem w (C V) ∧ ∀ n, V.mem n V.omega → (V.mem n w ↔ Bit V π t i n)

theorem play_unique (d : Playback V π i f) (h : V.mem t (C V)) (n : playsAt V π i t w) :
    w = V.app f t := by
  apply V.laws.ext
  intro x
  constructor
  · intro m
    have j := (V.laws.power_spec _ _).mp n.1 x m
    exact (d.2 _ h x j).mpr ((n.2 x j).mp m)
  intro m
  have j := (V.laws.power_spec _ _).mp (d.1.1.2 _ h).1 x m
  exact (n.2 x j).mpr ((d.2 _ h x j).mp m)

end IU13B2.Dyadic.InternalTree.Loom

import RelayOldOpen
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

theorem Offset.bounds (d : Offset V a f) (p : V.atPair f x z) :
    V.mem x V.omegaTwo ∧ V.mem z V.omegaTwo := by
  obtain ⟨u,n,w⟩ := d.map.1 _ p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
  exact ⟨n,(d.map.2 _ n).1⟩

def reverseGraph (V : ZFCModel.{0}) (g f : V.obj) := ∀ x z, V.atPair g x z ↔ V.atPair f z x

theorem Offset.reverse (d : Offset V a f) : ∃ g, reverseGraph V g f := by
  obtain ⟨g,w⟩ := V.relate V.omegaTwo V.omegaTwo (V.env f)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel V.omegaTwo V.omegaTwo g (fun x z => V.atPair f z x) at w
  refine ⟨g,?_⟩
  intro x z
  constructor
  · intro h
    obtain ⟨_,_,i,j,b⟩ := w.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    exact (w.2 _ _ i j).mp h
  intro h
  exact (w.2 _ _ (d.bounds h).2 (d.bounds h).1).mpr h

theorem Offset.bijection (d : Offset V a f) (p : V.atPair f x z) (q : V.atPair f y z) :
    x = y := d.unique _ _ (d.bounds p).1 (d.bounds q).1 ((map_at d.map p).trans (map_at d.map q).symm)

theorem Offset.visibleTail (d : Offset V a f) (k : reverseGraph V g f)
    (m : V.mem z V.omegaTwo) : support V g z ↔ ¬V.mem z a := by
  constructor
  · rintro ⟨x,h⟩
    have l := (k _ _).mp h
    exact map_at d.map l ▸ d.after (d.bounds l).1
  intro h
  obtain ⟨x,j,rfl⟩ := d.onto m h
  exact ⟨x,(k _ _).mpr (d.map.2 _ j).2⟩

theorem MatchedEnds.slots_iff (d : MatchedEnds V a f i j) (n : V.atPair f x z) :
    V.mem z j ↔ V.mem x i := by
  rw [←map_at d.map n]
  exact d.exactSlots x (d.toOffset.bounds n).1

end IU13B2.Dyadic.InternalTree.Loom

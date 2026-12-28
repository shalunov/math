import RelayLevelClocks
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

variable {O₁ O₂ : IU11121.Forcing.Order V.toSets}
variable {N₁ : Presentation O₁} {N₂ : Presentation O₂}
variable {B' F' : E.obj}

theorem MatchedEnds.paired (d : MatchedEnds V a f i j) (k : reverseGraph V g f)
    (b : MovingSide M T D g j) (c : MovingSide M' S K f i)
    (r : ∀ z, V.mem z i →
      ∃ O₁ O₂ : Order V.toSets, ∃ N₁ : Presentation O₁, ∃ N₂ : Presentation O₂,
        Together M M' N₁ N₂ T D S K g f (V.app f z) z) :
    Exchange M M' T D S K g f j i ∧ Exchange M' M S K T D f g i j := by
  constructor
  · refine ⟨b,c,k,?_,fun _ _ n p => (d.slots_iff ((k _ _).mp p)).mp n,?_⟩
    · intro x z y m n
      exact (map_at d.map ((k _ _).mp m)).symm.trans (map_at d.map ((k _ _).mp n))
    intro x z m n
    have e := (k _ _).mp n
    have z₀ := (d.slots_iff e).mp m
    rw [←map_at d.map e]
    exact r z z₀
  refine ⟨c,b,fun _ _ => (k _ _).symm,fun _ _ _ => d.toOffset.bijection,
    fun _ _ n p => (d.slots_iff p).mpr n,?_⟩
  intro z x m n
  obtain ⟨_,_,_,_,u⟩ := r _ m
  rw [←map_at d.map n]
  exact ⟨_,_,_,_,u.swap⟩

theorem MatchedEnds.starts (d : MatchedEnds V a f i j) (k : reverseGraph V g f)
    (m : V.mem z V.omegaTwo) (s : support V g z) : V.sub a z := by
  have o := V.laws.omegaTwo_spec.1.1
  exact (ord_compare (ord_mem o m) (ord_mem o d.start)).resolve_right
    ((d.toOffset.visibleTail k m).mp s)

theorem finalOrLess.image (h : finalOrLess V i) (e : Inclusion V E)
    (t : e.j V.omegaTwo = E.omegaTwo) : finalOrLess E (e.j i) := by
  unfold finalOrLess
  rw [←t]
  exact Or.imp ((e.mem _ _).mpr) (congrArg e.j) h

end IU13B2.Dyadic.InternalTree.Loom

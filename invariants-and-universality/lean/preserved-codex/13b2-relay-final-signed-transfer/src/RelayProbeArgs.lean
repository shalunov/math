import RelayProbeFormula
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

def readArgs (V : ZFCModel.{0}) (r : GraphReader V) (π z : V.obj) : Nat → V.obj
  | 0 => V.empty
  | 1 => V.one
  | 2 => V.two
  | 3 => V.omegaTwo
  | 4 => π
  | 5 => z
  | 8 => r.grid
  | 9 => r.nodes
  | 10 => r.wires
  | 11 => r.labels
  | 12 => r.order
  | 13 => r.index
  | 14 => r.dense
  | 15 => r.reply
  | 16 => r.domain
  | 17 => r.edges
  | 18 => r.bits
  | 19 => r.start
  | 20 => r.listing
  | 21 => r.observer
  | 22 => r.tags
  | 23 => r.zero
  | _ => V.empty

def putTest {α : Type} (s : Nat → α) (x y : α) : Nat → α
  | 6 => x
  | 7 => y
  | i => s i

theorem tested_probe (e : Inclusion V E) (F : E.obj) (r : GraphReader V) (π z x y : V.obj) (β : Prop) :
    probeAt E (push F (push (e.j V.omega) (e.j ∘ putTest (readArgs V r π z) x y))) β ↔
      instantRead E (moveReader e r) (e.j V.omegaTwo) F (e.j π) (e.j z) (e.j x) (e.j y) β := by
  change (∃ c, (∀ w, E.mem w c ↔ E.sub w (e.j V.omega)) ∧
    digitProbe E (e.j V.omega) (e.j V.empty) (e.j V.one) (e.j V.two) c (moveReader e r)
      (e.j V.omegaTwo) F (e.j π) (e.j z) (e.j x) (e.j y) β) ↔ _
  have p : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have v : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ p)
  rw [v,p,e.natural,e.zero]
  constructor
  · rintro ⟨c,b,u⟩
    have k : c = C E := E.laws.ext _ _ fun _ => (b _).trans (E.laws.power_spec _ _).symm
    subst c
    exact (probe_iff _).mp u
  exact fun l => ⟨C E,fun _ => E.laws.power_spec _ _,(probe_iff _).mpr l⟩

end IU13B2.Dyadic.InternalTree.Loom

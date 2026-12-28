import RelayPatternExact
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

structure sameRegisters (V : ZFCModel.{0}) (r t : GraphReader V) : Prop where
  grid : t.grid = r.grid
  index : t.index = r.index
  dense : t.dense = r.dense
  reply : t.reply = r.reply
  domain : t.domain = r.domain
  edges : t.edges = r.edges
  bits : t.bits = r.bits
  start : t.start = r.start
  tags : t.tags = r.tags
  zero : t.zero = r.zero

variable {r : GraphReader V} {s : Fin 24 → V.obj}

theorem agreesOn.registers
    (a : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (m : ∀ x ∈ stored V r, V.mem x S) : sameRegisters V r (readerOf V (readWindow s) 8) := by
  refine ⟨a.parameter 8 (by decide) (m r.grid ?_),a.parameter 13 (by decide) (m r.index ?_),
    a.parameter 14 (by decide) (m r.dense ?_),a.parameter 15 (by decide) (m r.reply ?_),
    a.parameter 16 (by decide) (m r.domain ?_),a.parameter 17 (by decide) (m r.edges ?_),
    a.parameter 18 (by decide) (m r.bits ?_),a.parameter 19 (by decide) (m r.start ?_),
    a.parameter 22 (by decide) (m r.tags ?_),a.parameter 23 (by decide) (m r.zero ?_)⟩ <;>
      simp [stored]

theorem agreesOn.small
    (a : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (o : V.mem V.omega S) (t : V.isTrans S) :
    readWindow s 0 = V.empty ∧ readWindow s 1 = V.one ∧ readWindow s 2 = V.two := by
  have x := V.laws.infinity.1.1
  have y := V.laws.infinity.1.2 _ x
  have z := V.laws.infinity.1.2 _ y
  exact ⟨a.parameter 0 (by decide) (t _ o _ x),a.parameter 1 (by decide) (t _ o _ y),
    a.parameter 2 (by decide) (t _ o _ z)⟩

end IU13B2.Dyadic.InternalTree.Loom

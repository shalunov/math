import RelayPatternRegisters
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

structure sameMachine (V : ZFCModel.{0}) (J : V.obj) (r t : GraphReader V) : Prop extends
    sameRegisters V r t where
  nodes : ∀ i, V.mem i V.omega → (V.mem i t.nodes ↔ V.mem i r.nodes)
  wires : ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (V.atPair t.wires i j ↔ V.atPair r.wires i j)
  labels : ∀ i j k m, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega → V.mem m V.omega →
    (Wire V t.labels i j k m ↔ Wire V r.labels i j k m)
  listing : ∀ i j, V.mem i V.omega → V.mem j J →
    (V.atPair t.listing i j ↔ V.atPair r.listing i j)

variable {r : GraphReader V} {s : Fin 24 → V.obj}

theorem agreesOn.network
    (a : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (t : V.isTrans U) (p : V.mem Q U) (q : V.mem R U)
    (w : ∀ n, V.mem (readWindow s n) U) (k : V.sub S U) :
    sameMachine V J r (readerOf V (readWindow s) 8) := by
  have d := h.transitive _ h.omega
  refine ⟨a.registers m,?_,?_,?_,?_⟩
  · intro i u
    exact a (fun _ => i) (fun _ => d _ u) (.mem 0 16) (by simp [machineQueries])
  · intro i j u v
    exact a.query t p q w k (ciEntry 17 0 1) (by simp [machineQueries])
      _ (five_valid (J := fun x => V.mem x S) (d _ u) (d _ v) h.omega h.omega h.omega)
  · intro i j k' l' u v x y
    exact a.query t p q w k ciSignal (by simp [machineQueries])
      _ (five_valid (J := fun x => V.mem x S) (d _ u) (d _ v) (d _ x) (d _ y) h.omega)
  intro i j u v
  exact a.query t p q w k (ciEntry 27 0 1) (by simp [machineQueries])
    _ (five_valid (J := fun x => V.mem x S) (d _ u) (h.transitive _ h.length _ v) h.omega h.omega h.omega)

end IU13B2.Dyadic.InternalTree.Loom

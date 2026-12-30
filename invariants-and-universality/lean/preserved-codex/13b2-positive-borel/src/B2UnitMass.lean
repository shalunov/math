import B2RealTotal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem binaryInterval.endpoints (h : binaryInterval V X b) :
    V.mem V.empty X ∧ V.mem V.omega X :=
  ⟨h.leftEnd ▸ (h.map.2 _ (lineEmpty V)).1,h.rightEnd ▸ (h.map.2 _ (lineFull V)).1⟩

/-- Each Boolean equation is one digit of binary addition. The last disjunct
    is the outgoing carry, so index zero must have no carry out. -/
def massAdd (V : ZFCModel.{0}) (x y z : V.obj) :=
  ∃ c, V.sub c V.omega ∧ ¬ V.mem V.empty c ∧ ∀ i, V.mem i V.omega →
    (V.mem i z ↔ ((V.mem i x ↔ V.mem i y) ↔ V.mem (V.succ i) c)) ∧
    (V.mem i c ↔ (V.mem i x ∧ V.mem i y) ∨
      (V.mem (V.succ i) c ∧ (V.mem i x ∨ V.mem i y)))

theorem massAdd.identities (V : ZFCModel.{0}) (x : V.obj) :
    massAdd V x V.empty x ∧ massAdd V V.empty x x := by
  have p : V.sub V.empty V.omega := fun _ i => (V.laws.empty_spec _ i).elim
  constructor <;> refine ⟨V.empty,p,V.laws.empty_spec _,fun i _ => ?_⟩ <;>
    simp only [V.laws.empty_spec,iff_false,false_and,and_false,false_or,or_false,not_not]
    <;> tauto

def massValue (V : ZFCModel.{0}) (K x B : V.obj) := V.app K (V.ordered x B)

def massSeries (V : ZFCModel.{0}) (X K x F U : V.obj) :=
  ∃ p, V.Map p V.omega X ∧ V.app p V.empty = V.empty ∧
    (∀ i, V.mem i V.omega → massAdd V (V.app p i) (massValue V K x (V.app F i))
      (V.app p (V.succ i))) ∧
    ∀ v, V.mem v X → (bitLess V V.omega v (massValue V K x U) ↔
      ∃ i, V.mem i V.omega ∧ bitLess V V.omega v (V.app p i))

structure orderMarkov (V : ZFCModel.{0}) (X Y K : V.obj) : Prop where
  graph : ∃ D, V.Product Y (V.power Y) D ∧ V.Map K D X
  unit : ∀ x, V.mem x Y → massValue V K x Y = V.omega
  zero : ∀ x, V.mem x Y → massValue V K x V.empty = V.empty
  additive : ∀ x, V.mem x Y → ∀ F U, V.Map F V.omega (V.power Y) →
    (∀ i, V.mem i V.omega → borelOn V Y (orderLineOpen V Y) (V.app F i)) →
    separatedSequence V F → UnionOf V F U → massSeries V X K x F U
  measurable : ∀ B, borelOn V Y (orderLineOpen V Y) B → ∀ v, V.mem v X →
    orderEvent V Y (fun x => bitLess V V.omega v (massValue V K x B))

def diracMass (V : ZFCModel.{0}) (Y f K : V.obj) :=
  ∀ x B, V.mem x Y → V.sub B Y →
    (V.mem (V.app f x) B → massValue V K x B = V.omega) ∧
    (¬ V.mem (V.app f x) B → massValue V K x B = V.empty)

end IU13B2.Dyadic.InternalTree.Loom

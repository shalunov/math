import HeisenbergBounded1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Heisenberg
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

def ClassTwo (V : Sets.{0}) (X M o I : V.obj) :=
  ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    Alternation.GroupCase.comm V M I (Alternation.GroupCase.comm V M I x y) z = o

def Kills (V : Sets.{0}) (X M o n x : V.obj) :=
  ∃ f, V.Map f V.omega X ∧ V.app f V.empty = o ∧
    (∀ i, V.mem i V.omega → V.app f (V.succ i) = V.productAt M (V.app f i) x) ∧ V.app f n = o

def Bound (V : Sets.{0}) (tag n X M o I : V.obj) :=
  (tag = V.empty → ∀ x, V.mem x X → Kills V X M o n x) ∧
  (tag ≠ V.empty → ∀ x y, V.mem x X → V.mem y X →
    Kills V X M o n (Alternation.GroupCase.comm V M I x y))

def Model (V : Sets.{0}) (X M o I K : V.obj) :=
  Conjugation.GroupOn V X M o I ∧ ClassTwo V X M o I ∧
  Standard V X K ∧ Discrete.Unary V X K I ∧ Discrete.PairOp V X K M

def Hosts (V : Sets.{0}) :=
  ∀ tag n, V.mem n V.omega → n ≠ V.empty →
    ∃ X M o I K, Model V X M o I K ∧ Bound V tag n X M o I ∧
    ∀ Y N p J, Conjugation.GroupOn V Y N p J → ClassTwo V Y N p J →
      Bound V tag n Y N p J → V.AtMost Y (V.power V.omega) → Language.Hom V Y N X M

theorem class_iff (G : GroupCode V) :
    ClassTwo V.toSets G.carrier G.mul G.id G.inv ↔ Two G :=
  ⟨fun h x y z => Point.ext (h _ _ _ x.mem y.mem z.mem),
    fun h _ _ _ a b c => congrArg Point.v (h ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩)⟩

theorem kills (x : Point G) (n : V.N) :
    Kills V.toSets G.carrier G.mul G.id n.val x.v ↔ power x n = 1 := by
  constructor
  · rintro ⟨w,m,r,t,u⟩
    have z (i : V.N) : V.ev w i.val = (power x i).v := by
      refine N.ind (P:=fun i => V.ev w i.val = (power x i).v)
        (DP.eq ((DF.const _ _).ev (DN.read (DF.input V)))
          (internal_power (DG.const _ _) (DN.read (DF.input V))).val) ?_ ?_ i
      · rw [ev_map m (0 : V.N).nat,start];exact r
      intro k a
      erw [ev_map m k.next.nat,t _ k.nat,←ev_map m k.nat,a,step]
      rfl
    exact Point.ext ((z n).symm.trans ((ev_map m n.nat).trans u))
  intro e
  have m := ((Exponents.schedule G).choose_spec x).1
  refine ⟨_,m,?_,?_,?_⟩
  · rw [←ev_map m V.laws.infinity.1.1]
    exact congrArg Point.v (start x)
  · intro i h
    let k : V.N := ⟨i,h⟩
    erw [←ev_map m k.next.nat,←ev_map m h]
    exact congrArg Point.v (step x k)
  rw [←ev_map m n.nat]
  exact congrArg Point.v e

def LawAt (tag : V.obj) (n : V.N) (G : GroupCode V) :=
  (tag = V.empty → Exponent G n) ∧ (tag ≠ V.empty → Derived G n)

theorem bound_iff (G : GroupCode V) (tag : V.obj) (n : V.N) :
    Bound V.toSets tag n.val G.carrier G.mul G.id G.inv ↔ LawAt tag n G := by
  constructor
  · exact fun h => ⟨fun e x => (kills x n).mp (h.1 e _ x.mem),
      fun e x y => (kills ⁅x,y⁆ n).mp (h.2 e _ _ x.mem y.mem)⟩
  exact fun h => ⟨fun e _ u => (kills ⟨_,u⟩ n).mpr (h.1 e _),
    fun e _ _ u v => (kills ⁅(⟨_,u⟩ : Point G),⟨_,v⟩⁆ n).mpr (h.2 e _ _)⟩

end Heisenberg
end Interval
end IU1636.Relative

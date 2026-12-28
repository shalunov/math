import SummandsTensor1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}

def Killed (V : Sets.{0}) (X M o : V.obj) :=
  ∃ n, V.mem n V.omega ∧ n ≠ V.empty ∧
    ∀ x, V.mem x X → ∀ w, V.Map w V.omega X → V.app w V.empty = o →
      (∀ i, V.mem i V.omega → V.app w (V.succ i) = V.productAt M (V.app w i) x) →
      V.app w n = o

theorem killed (G : GroupCode V) :
    Killed V.toSets G.carrier G.mul G.id ↔ Bounded G := by
  constructor
  · rintro ⟨n,h,e,d⟩
    let j : V.N := ⟨n,h⟩
    refine ⟨j,N.pos (fun k => e (congrArg N.val k)),fun x => Point.ext ?_⟩
    let w := (Exponents.schedule G).choose
    have l := ((Exponents.schedule G).choose_spec x).1
    change V.ev (V.ev w x.v) j.val = G.id
    rw [ev_map l j.nat]
    apply d _ x.mem _ l
    · rw [←ev_map l V.laws.infinity.1.1]
      exact ((Exponents.schedule G).choose_spec x).2.1
    intro i a
    let k : V.N := ⟨i,a⟩
    erw [←ev_map l k.next.nat,←ev_map l a]
    exact congrArg Point.v (step x k)
  rintro ⟨n,p,b⟩
  refine ⟨_,n.nat,fun e => p.ne' (by cases n;congr),?_⟩
  intro x h w m r t
  let y : Point G := ⟨x,h⟩
  have z (i : V.N) : V.ev w i.val = (power y i).v := by
    refine N.ind (P:=fun i => V.ev w i.val = (power y i).v)
      (DP.eq ((DF.const _ _).ev (DN.read (DF.input V)))
        (internal_power (DG.const _ _) (DN.read (DF.input V))).val) ?_ ?_ i
    · rw [ev_map m (0 : V.N).nat,start];exact r
    intro k a
    erw [ev_map m k.next.nat,t _ k.nat,←ev_map m k.nat,a,step]
    rfl
  rw [←ev_map m n.nat,z,b]
  rfl

def Linear (V : Sets.{0}) (X M Y N D T F : V.obj) :=
  (∃ B, V.Product X Y B ∧ V.Map F B D) ∧
    (∀ x y z, V.mem x X → V.mem y X → V.mem z Y →
      V.productAt F (V.productAt M x y) z =
        V.productAt T (V.productAt F x z) (V.productAt F y z)) ∧
    ∀ x y z, V.mem x X → V.mem y Y → V.mem z Y →
      V.productAt F x (V.productAt N y z) =
        V.productAt T (V.productAt F x y) (V.productAt F x z)

def Into (V : Sets.{0}) (X M Y N f : V.obj) :=
  V.Map f X Y ∧ V.InjOn f X ∧
    ∀ x y, V.mem x X → V.mem y X →
      V.app f (V.productAt M x y) = V.productAt N (V.app f x) (V.app f y)

end Summands
end Interval
end IU1636.Relative

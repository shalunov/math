import FiniteFormFactor1636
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
namespace FiniteForm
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

def Input (G : GroupCode V) (X M k : V.obj) :=
  V.Map k X G.carrier ∧ ∀ x y, V.mem x X → V.mem y X →
  V.ev k (V.ev M (V.ordered x y)) = V.ev G.mul (V.ordered (V.ev k x) (V.ev k y))

theorem inputD {X M k : 𝒳 → V.obj} (a : DF 𝒞 X) (b : DF 𝒞 M) (c : DF 𝒞 k) :
    DP 𝒞 (fun t => Input G (X t) (M t) (k t)) := by
  unfold Input
  apply DP.both (DP.graph c a (DF.const _ _))
  apply DP.every
  apply DP.every
  exact (DP.mem DF.here1 a.up.up).imp ((DP.mem (DF.here _) a.up.up).imp
    (DP.eq (c.up.up.ev (b.up.up.ev (DF.here1.ordered (DF.here _))))
      ((DF.const _ _).ev ((c.up.up.ev DF.here1).ordered (c.up.up.ev (DF.here _))))))

theorem input (p : Arrow H G) :
    ∃ k, Input G H.carrier H.mul k ∧ ∀ x, V.ev k x.v = (p.val x).v := by
  obtain ⟨k,m,h⟩ := V.func H.carrier G.carrier (fun x => (p.val (Point.read H x)).v)
    (p.df (DG.read (DF.input V))).val (fun _ _ => Point.mem _)
  have e (x : Point H) : V.ev k x.v = (p.val x).v := by rw [h _ x.mem,Point.read_v]
  refine ⟨k,⟨m,?_⟩,e⟩
  intro x y a b
  let i : Point H := ⟨x,a⟩
  let j : Point H := ⟨y,b⟩
  change V.ev k (V.ev H.mul (V.ordered i.v j.v)) = V.ev G.mul (V.ordered (V.ev k i.v) (V.ev k j.v))
  rw [←atom_product,e,e,e,p.times,atom_product]

def Labels (G : GroupCode V) (X M n K : V.obj) :=
  ∀ i, V.mem i n → Input G (V.ev X i) (V.ev M i) (V.ev K i)

theorem labelsD {n k : 𝒳 → V.obj} (a : DF 𝒞 n) (b : DF 𝒞 k) :
    DP 𝒞 (fun t => Labels G X M (n t) (k t)) :=
  DP.every ((DP.mem (DF.here _) a.up).imp (inputD ((DF.const _ X).ev (DF.here _))
    ((DF.const _ M).ev (DF.here _)) (b.up.ev (DF.here _))))

def Pool (V : ZFCModel.{0}) (U D : V.obj) := V.power (cross V U D)

theorem pooled (h : V.sub X U) (k : V.Map f X Y) : V.mem f (Pool V U Y) := by
  apply (V.laws.power_spec _ _).mpr
  intro t u
  obtain ⟨i,a,rfl⟩ := k.1 t u
  exact pair_mem (h _ a) (k.2 _ a).1

end FiniteForm
end Interval
end IU1636.Relative

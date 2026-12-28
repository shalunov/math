import AdicRootCorrection1636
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
namespace AdicRoot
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)
open AdicTor (depth depthD enough later divides)

variable (L : Completion F P₁) (d : Data P₁)

structure Stages where
  val : Point L.H → V.N → V.N → Point G
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point L.H} {n i : 𝒳 → V.N},
    DG 𝒞 x → DN 𝒞 n → DN 𝒞 i → DG 𝒞 (fun t => val (x t) (n t) (i t))
  zero : ∀ x n, val x n 0 = 1
  next : ∀ x n i, val x n i.next = correction L d x n i * val x n i

theorem stages : Nonempty (Stages L d) := by
  let X := cross V V.omega L.H.carrier
  obtain ⟨M,s⟩ := V.map_space X G.carrier
  obtain ⟨f,m,u⟩ := V.func X G.carrier (fun _ => (1 : Point G).v)
    (DF.const _ _) (fun _ _ => Point.mem _)
  let T (z t : V.obj) := correction L d (Point.read L.H (π₁ V t)) (topN V t) (topN V z) *
    Point.read G (V.ev (π₁ V z) t)
  have a {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {z t : 𝒳 → V.obj} (p : DF 𝒞 z) (q : DF 𝒞 t) :
      DG 𝒞 (fun i => T (z i) (t i)) :=
    (correctionD L d (DG.read (fieldDF _ true q)) (topD q) (topD p)).mul
      (DG.read ((fieldDF _ true p).ev q))
  obtain ⟨r,b⟩ := V.defineRel (cross V V.omega M) M
    (fun z g => ∀ t, V.mem t X → V.ev g t = (T z t).v)
    (DP.every ((DP.mem (DF.here _) (DF.const _ _)).imp
      (DP.eq (DF.here1.ev (DF.here _)) (a DF.here1.up (DF.here _)).val)))
  obtain ⟨g,k,h⟩ := select b (fun z _ => by
    obtain ⟨l,e,v⟩ := V.func X G.carrier (fun t => (T z t).v)
      (a (DF.const _ _) (DF.input V)).val (fun _ _ => Point.mem _)
    exact ⟨l,(s _).mpr e,v⟩)
  obtain ⟨p,v,j,l⟩ := TorsionPairs.recurse ((s _).mpr m) k
  let y (x : Point L.H) (n i : V.N) :=
    Point.read G (V.ev (V.ev p i.val) (V.ordered n.val x.v))
  refine ⟨⟨y,fun x n i => DG.read (((DF.const _ _).ev i).ev (DF.ordered n x.val)),?_,?_⟩⟩
  · intro x n
    change Point.read G (V.ev (V.ev p V.empty) _) = _
    rw [j,u _ (pair_mem n.nat x.mem),Point.read_v]
  intro x n i
  have e := pair_mem i.nat (ev_mem v i.nat)
  unfold y
  rw [l,ev_map k e,h _ e _ (pair_mem n.nat x.mem),Point.read_v]
  simp only [T,topN,π₀_pair,π₁_pair,N.read_val,Point.read_v]

end AdicRoot
end Interval
end IU1636.Relative

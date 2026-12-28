import AdicRootPlot1636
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
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}

structure Probe (F : Factorial V) (E : Cover V) where
  val : V.N → Point E.F → Point E.K
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {x : 𝒳 → Point E.F},
    DN 𝒞 i → DG 𝒞 x → DG 𝒞 (fun t => val (i t) (x t))
  spec : ∀ i x, E.At (F.val i) x (val i x)

theorem probe (F : Factorial V) (E : Cover V) : Nonempty (Probe F E) := by
  obtain ⟨r,d⟩ := V.defineRel (cross V V.omega E.F.carrier) E.K.carrier
    (fun t y => E.At (F.val (topN V t)) (Point.read E.F (π₁ V t)) (Point.read E.K y))
    (E.atD (F.df (topD DF.here1)) (DG.read (fieldDF _ true DF.here1)) (DG.read (DF.here _)))
  obtain ⟨f,m,e⟩ := select d (fun t _ => by
    obtain ⟨z,h⟩ := E.available (F.pos (topN V t)) (Point.read E.F (π₁ V t))
    exact ⟨_,z.mem,by rw [Point.read_v];exact h⟩)
  refine ⟨⟨fun i x => Point.read E.K (V.ev f (V.ordered i.val x.v)),
    fun i x => DG.read ((DF.const _ _).ev (DF.ordered i x.val)),?_⟩⟩
  intro i x
  have a := pair_mem i.nat x.mem
  rw [ev_map m a]
  simpa only [topN,π₀_pair,π₁_pair,N.read_val,Point.read_v] using e _ a

namespace Probe
variable (p : Probe F E)

theorem compare (x : Point E.F) {y : Point E.K} (h : E.At (F.val i) x y) :
    Cong (F.val i) (p.val i x) y := by
  obtain ⟨z,e⟩ := (p.spec i x).compare h (F.pos _)
  exact ⟨z,e.symm⟩

theorem coherent (x : Point E.F) (i : V.N) : Cong (F.val i) (p.val i x) (p.val i.next x) := by
  have a := p.spec i.next x
  rw [F.step] at a
  exact p.compare x a.lower

theorem times (x y : Point E.F) (i : V.N) :
    Cong (F.val i) (p.val i (x*y)) (p.val i x * p.val i y) :=
  p.compare _ ((p.spec i x).prod (p.spec i y))

theorem back (x : Point E.K) (i : V.N) : Cong (F.val i) (p.val i (E.r.val x)) x :=
  p.compare _ (Resolution.Cover.At.refl E x _)
end Probe

end AdicRoot
end Interval
end IU1636.Relative

import EnvelopePrescribe1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}
variable {u : Section G H} {U' : Foundation G} {J' : Partial u U'}

def rep (H : GroupCode V) (f : V.obj) (x : Point G) := Point.read H (V.ev f x.v)

theorem repD {p : 𝒳 → V.obj} {a : 𝒳 → Point G} (d : DF 𝒞 p) (h : DG 𝒞 a) :
    DG 𝒞 (fun t => rep H (p t) (a t)) := DG.read (d.ev h.val)

def Reduced (J : Partial u U') (n : V.N) (f : V.obj) :=
  (∀ x y : Point G, Cong n (rep H f (x*y)) (rep H f x * rep H f y)) ∧
  (∀ x : Point G, Cong n x (u.out.val (rep H f x))) ∧
  ∀ s, J.rel (u.out.val s) s → Cong n (rep H f (u.out.val s)) s

theorem reducedD (J : Partial u U') {k : 𝒳 → V.N} {p : 𝒳 → V.obj} (d : DN 𝒞 k) (h : DF 𝒞 p) :
    DP 𝒞 (fun t => Reduced J (k t) (p t)) := by
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact congD d.up.up (repD h.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))))
      ((repD h.up.up (DG.read DF.here1)).mul (repD h.up.up (DG.read (DF.here _))))
  apply DP.both
  · apply IU16410.DP.allG
    exact congD d.up (DG.read (DF.here _)) (u.out.df (repD h.up (DG.read (DF.here _))))
  apply IU16410.DP.allG
  exact (J.formula (u.out.df (DG.read (DF.here _))) (DG.read (DF.here _))).imp
    (congD d.up (repD h.up (u.out.df (DG.read (DF.here _)))) (DG.read (DF.here _)))

theorem trivial_reduction (J : Partial u U') (f : V.obj) : Reduced J 1 f :=
  ⟨fun _ _ => Cong.one _ _,fun _ => Cong.one _ _,fun _ _ => Cong.one _ _⟩

def lower (a : Reduced J' n f) (q : Cosets.Quot (multiples H n) D) : Arrow G D where
  val x := q.val (rep H f x)
  df h := q.df (repD (DF.const _ _) h)
  times x y := ((Cong.iff q).mp (a.1 x y)).trans (q.times _ _)

end Envelope
end Interval
end IU1636.Relative

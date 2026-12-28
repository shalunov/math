import SpliceSum1636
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
namespace Splice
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
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}
open AdicWord (Graph CompatibleWords Lattice Assignment Section projection)
open Resolution (Cover)
open AdicTor (Base)
open Rational (Dual)
open Normalized (along along_at inc cut)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H} {v : Spread.Reading S E Y}
variable {M : CompatibleWords E.L (AdicWord.evaluation v)}
  {B : Sparse.Sum E.F Y.H.carrier} {N : Sparse.Sum E.K Y.H.carrier}
  {PB : Presentation V B.H.carrier} {PN : Presentation V N.H.carrier}
  {T : Twist (null S.H B.H)} {PT : Presentation V T.H.carrier}

open Normalized (coord route_internal route_plot discrete)

def normalized (E : Cover V) (x : Point E.L.H) :=
  E.q.sectionAt x * (E.q.sectionAt 1)⁻¹

theorem normD (E : Cover V) : Internal (normalized E) :=
  fun h => (E.q.lift_df h).mul (DG.const _ _)

theorem normOne (E : Cover V) : normalized E 1 = 1 := mul_inv_cancel _

variable (M : CompatibleWords E.L (AdicWord.evaluation v)) (B : Sparse.Sum E.F Y.H.carrier)

def restore := route M.D.T.rat B (fun _ => normalized E)

theorem restoreD : Internal (restore M B) := route_internal _ _ (normD E)

theorem restore_plot {PB : Presentation V B.H.carrier} (a : Layout v.R v.Q E.F.id PB) :
    Regular M.D.T.m PB (restore M B) :=
  route_plot (B':=M.D.T.rat) (N':=B) M.D.T.high a (normD E) (normOne E)
    (discrete E.L.count (normD E))

theorem retrieve (x : Point M.D.T.rat.H) : (project M B).val (restore M B x) = x := by
  apply M.D.T.rat.ext
  intro i h
  change M.D.T.rat.get (route B M.D.T.rat (fun _ => E.q.val)
    (route M.D.T.rat B (fun _ => normalized E) x)) i = _
  rw [coord _ _ E.q.df E.q.toArrow.one _ h,coord _ _ (normD E) (normOne E) _ h,
    normalized,E.q.times,E.q.inverse,E.q.back,E.q.back,inv_one,mul_one]

theorem reduced (N : Sparse.Sum E.K Y.H.carrier) (x : Point B.H)
    (h : (project M B).val x = 1) : (inc B N).val (cut B N x) = x := by
  apply B.ext
  intro i k
  have a := congrArg (fun z => M.D.T.rat.get z i) h
  change M.D.T.rat.get (route B M.D.T.rat (fun _ => E.q.val) x) i = _ at a
  rw [coord _ _ E.q.df E.q.toArrow.one _ k,M.D.T.rat.one k] at a
  have b := E.r.back ((E.q.kernel _).mp a)
  change B.get (route N B (fun _ => E.r.val) (route B N (fun _ => Normalized.rem E) x)) i = _
  rw [coord _ _ E.r.df E.r.toArrow.one _ k,coord _ _ (Normalized.remD E)
    (Normalized.unit E) _ k,←b,←one_mul (E.r.val (Point.read E.K (B.get x i).v)),Normalized.slide,Normalized.unit,one_mul,one_mul]

end Splice
end Interval
end IU1636.Relative

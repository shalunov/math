import SpliceRestore1636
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

variable (M : CompatibleWords E.L (AdicWord.evaluation v)) (r : Reading v B PB)
  (T : Twist (null S.H B.H))

def inner : Arrow T.H S.L.H where
  val x := S.r.val ((Heisenberg.row T).val x) * r.val.val ((col T).val x)
  df x := (S.r.df ((Heisenberg.row T).df x)).mul (r.val.df ((col T).df x))
  times x y := by
    simp only [Arrow.times]
    let _ : CommGroup (Point S.L.H) :=
      { (inferInstance : Group (Point S.L.H)) with mul_comm := S.L.swap }
    ac_rfl

def combine := both M.D.U (compose (col T) (project M B)) (inner r T)

theorem admitted (x : Point T.H) : M.D.valid ((combine M r T).val x) := by
  obtain ⟨s,u,rfl⟩ := T.decompose x
  simp only [combine,both,Summands.compose,inner,Heisenberg.row_eq,Heisenberg.col_eq]
  apply (M.D.difference _ _ _ (compatible M r u)).mpr
  rw [mul_inv_cancel_right]
  exact S.r.mem _

def push : Arrow T.H M.H where
  val x := Point.read M.H ((combine M r T).val x).v
  df x := DG.read ((combine M r T).df x).val
  times x y := by
    apply M.r.inj
    rw [M.r.times,M.r.back (admitted M r T x),M.r.back (admitted M r T y),
      M.r.back (admitted M r T (x*y)),Arrow.times]

theorem push_pair (s : Point S.H) (u : Point B.H) :
    M.r.val ((push M r T).val (T.pair s u)) =
      M.D.U.pair ((project M B).val u) (S.r.val s * r.val.val u) := by
  refine (M.r.back (admitted M r T (T.pair s u))).trans ?_
  simp only [combine,both,Summands.compose,inner,Heisenberg.row_eq,Heisenberg.col_eq]

end Splice
end Interval
end IU1636.Relative

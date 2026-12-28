import SpliceLift1636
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
  (T : Twist (null S.H B.H)) (e : Arrow N.H S.H)
  (eval_atom : ∀ y : Point Y.H, ∀ k, e.val (N.atom y.v k) = Y.eval.val y k)

theorem erase (B : Sparse.Sum E.F Y.H.carrier) (N : Sparse.Sum E.K Y.H.carrier)
    (x : Point N.H) : (project M B).val ((inc B N).val x) = 1 := by
  apply M.D.T.rat.ext
  intro i h
  change M.D.T.rat.get (route B M.D.T.rat (fun _ => E.q.val)
    (route N B (fun _ => E.r.val) x)) i = _
  rw [Normalized.coord _ _ E.q.df E.q.toArrow.one _ h,Normalized.coord _ _ E.r.df
    E.r.toArrow.one _ h,E.back,M.D.T.rat.one h]

include eval_atom in
theorem on_kernel (x : Point N.H) : r.val.val ((inc B N).val x) = S.r.val (e.val x) := by
  refine Fold.unique (B':=N) (q:=compose (inc B N) r.val) (r:=compose e S.r.toArrow) ?_ x
  intro i h k
  let y : Point Y.H := ⟨i,h⟩
  change r.val.val ((along N B E.r.toArrow).val (N.atom y.v k)) = S.r.val (e.val (N.atom y.v k))
  rw [along_at,r.at_letter,eval_atom,v.agree]

include eval_atom in
theorem kernel (x : Point T.H) : (push M r T).val x = 1 ↔
    (Normalized.graph (B:=B) (N:=N) T S.swap e).image (whole N.H) x := by
  constructor
  · obtain ⟨s,u,rfl⟩ := T.decompose x
    intro a
    have t := congrArg M.r.val a
    rw [push_pair,M.r.toArrow.one,←M.D.U.identity] at t
    obtain ⟨p,q⟩ := M.D.U.same.mp t
    have b := reduced M B N u p
    refine ⟨cut B N u,trivial,?_⟩
    apply T.same.mpr
    refine ⟨S.r.inj ?_,b⟩
    change S.r.val (e.val (cut B N u))⁻¹ = _
    rw [S.r.toArrow.inverse,←on_kernel r e eval_atom,b,eq_inv_of_mul_eq_one_left q]
  rintro ⟨k,_,rfl⟩
  apply M.r.inj
  change M.r.val ((push M r T).val (T.pair (e.val k)⁻¹ ((inc B N).val k))) = _
  rw [push_pair,erase,on_kernel r e eval_atom,S.r.toArrow.inverse,inv_mul_cancel,M.D.U.identity,
    M.r.toArrow.one]

end Splice
end Interval
end IU1636.Relative

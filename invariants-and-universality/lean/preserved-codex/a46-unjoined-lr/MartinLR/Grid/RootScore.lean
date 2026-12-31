import MartinLR.Grid.Observed
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 370000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Observations
open Computes RR.Internal.Cubical
variable {X Y Z U D : Real M} (O : Observations X) (T : Tree M) {e : N M}

structure Raw (F : Fn M) (U Z D Y : Real M) (e k : N M) : Prop where
  ids : Inside F
  exponent : RootExponent k T.r
  den : 0 < T.q
  nonempty : 0 < T.root
  lenIn : Inside T.len
  costIn : Inside T.cost
  timelyD : LocalPred M (T.timely U e)
  terminal : InCyl Z (T.word T.last)
  lastUpper : rank Z (T.depth T.last) < T.right T.last
  completed : ∀ i, i < T.last → First U e (T.depth i) (T.right i) (T.stopAt i)
  tables : O.Reads T F D Y

theorem data (h : O.Raw T f U Z D Y e k) :
    (O.materialize T f Y).Data U Z D e k := by
  refine ⟨h.exponent,h.den,h.nonempty,h.lenIn,h.costIn,h.timelyD,?_,h.terminal,h.lastUpper,
    h.completed,fun i t => (h.tables i t).1,?_⟩
  · intro Γ A I i
    exact ((i.lt (Num.const _)).and (O.hitD h.ids D Y i)).congr
      (fun _ => (O.kept_eq T h.tables _).symm)
  intro i t
  obtain ⟨a,b⟩ := h.tables i t
  have z : O.listing T f Y i = look (O.list (O.address (f i) Y)) :=
    ite_eq_left t
  change Lists _ _ (O.listing T f Y i)
  rw [z]
  exact (O.full_list b a.2.2.2.1).2

/-- The functions being integrated in (7), before any fair fill. -/
def values (F : Fn M) (D : Real M) (i : N M) (x : Real M) :=
  bit (M:=M) (O.hit F D x i)

theorem scalar (b : Inside f) (D : Real M) : Scalar (O.values f D) := by
  intro Γ A I W i y
  let j := (FnV.fixed b).call i
  let w := (FnV.fixed O.nPC.1).call j
  let d := (FnV.fixed O.wPC.1).call j
  let t := (FnV.fixed O.listPC.1).call (j.cp (cylD y d))
  let a := (FnV.fixed O.clopen.hPC.1).call j
  let x := Num.norm (V.last A)
  apply bitD
  apply IU823FO.D.exN
  exact (x.lt t.lo.up).and ((x.lt (powD a).up).and ((t.up.look x).eq (cylD (RV.const D) w).up))

theorem mass_eq (h : O.Raw T f U Z D Y e k) :
    mass T.last T.len ((O.materialize T f Y).kept D) =
      weighted T.last T.len (O.values f D) Y := by
  have a : LocalPred M ((O.materialize T f Y).kept D) := (O.data T h).keptD
  apply sigma_eq (fnProd h.lenIn (pos_in (P:=(O.materialize T f Y).kept D) a))
    (fnProd h.lenIn (scalar_in (O.scalar h.ids D) Y))
  intro i t
  unfold values
  rw [propext (O.kept_eq T h.tables i),propext (and_iff_right t)]

theorem root_score (h : O.Raw T f U Z D Y e k)
    (a : (O.materialize T f Y).Fails D) (K : Real M) (c : Coins m) (v : 0 < m) :
    m*T.root < pow T.r * score c (Cut.mask K 0) (weighted T.last T.len (O.values f D)) Y := by
  rw [Cut.top,fullCut,←O.mass_eq T h]
  rw [show ∀ x y z : N M, x*(y*z) = y*(x*z) from fun _ _ _ => by grind]
  exact mul_llt v a

theorem theta_score {K : Real M} (h : MartinLR.Hyp.Full K)
    (i : N M) (Y D : Real M) :
    score (O.clopen.cube i) (Cut.mask K (S 0))
      (fun x => bit (O.clopen.hit i (Cyl D (O.n i)) x)) Y = O.clopen.score D i := by
  rw [Cut.theta h,zeroCut]
  rfl
end Schedule.Observations

end MartinLR.Grid

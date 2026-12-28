import OrdinalAscent1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

open IU1634.Syntax.LMSW (tri)
variable (l₀ : Layer P Q)

/-- A single bound works for *all* conditions over the strengthened projection.
In particular the lower component need not be fused along an uncountable run. -/
def RangeBelow (o a p : V.obj) (q A B : V.obj) :=
  ∀ z x y, Refines P z p → Refines Q (l₀.top z) q → V.mem x A → V.mem y V.omegaTwo →
    mark P o a z x y → V.mem y B

theorem rangeDP (c : Coded V P) (d : Coded V Q) (o a p : V.obj) :
    Internal3 V (RangeBelow l₀ o a p) := by
  intro W J _ _ _ q A B
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _).up.up (DF.const _ _))
  apply DP.imp (refinesDP d (l₀.formula (DF.here _).up.up) q.up.up.up)
  apply DP.imp (DP.mem (DF.here _).up A.up.up.up)
  apply DP.imp (DP.mem (DF.here _) (DF.const _ _))
  apply DP.imp (markDP c o a (DF.here _).up.up (DF.here _).up (DF.here _))
  exact DP.mem (DF.here _) B.up.up.up

theorem at_projection (c : Coded V P) (d : Coded V Q) (o a p q A : V.obj) :
    ∃ S, (∀ t, V.mem t S → l₀.item p o a A V.omegaTwo t ∧ Refines Q (l₀.top (π₀ V t)) q) ∧
      (∀ t u, V.mem t S → V.mem u S → t ≠ u → l₀.apart t u) ∧
      ∀ z x y, Refines P z p → Refines Q (l₀.top z) q → l₀.clean z → V.mem x A →
        V.mem y V.omegaTwo → mark P o a z x y →
        (∀ u, V.mem u S → l₀.apart (tri V.toSets z x y) u) → V.mem (tri V.toSets z x y) S := by
  obtain ⟨F,_,k,_⟩ := id c
  obtain ⟨T,t⟩ := V.cartesian A V.omegaTwo
  obtain ⟨H,h⟩ := V.cartesian F T
  obtain ⟨M,m⟩ := V.defineSet H
    (fun u => l₀.item p o a A V.omegaTwo u ∧ Refines Q (l₀.top (π₀ V u)) q) (by
      have i := fieldDF V false (DF.input V)
      have j := argDF V (DF.input V)
      have y := resDF V (DF.input V)
      apply DP.both _ (refinesDP d (l₀.formula i) (DF.const _ _))
      exact (refinesDP c i (DF.const _ p)).both ((l₀.test i i i).both
        ((DP.mem j (DF.const _ A)).both ((DP.mem y (DF.const _ _)).both (markDP c _ _ i j y)))))
  have dl : Bin V l₀.apart := by
    have i := fieldDF V false (DF.here (singleC V)).up
    have j := fieldDF V false (DF.here (bindC (singleC V)))
    exact ((refinesDP d (l₀.formula i) (l₀.formula j)).either
      (refinesDP d (l₀.formula j) (l₀.formula i))).both
      ((DP.eq (argDF V (DF.here _).up) (argDF V (DF.here _))).imp
        (DP.neg (DP.some ((refinesDP c (DF.here _) i.up).both (refinesDP c (DF.here _) j.up)))))
  obtain ⟨S,s,r,b⟩ := maximal M dl (fun _ _ _ _ a => ⟨a.1.symm,fun g h => a.2 g.symm h.symm⟩)
  refine ⟨S,fun _ j => ((m _).mp (s _ j)).2,r,?_⟩
  intro z x y zp zq u hx hy w
  apply b
  refine (m _).mpr ⟨(h _).mpr ⟨_,_,(k _).mpr zp.1,(t _).mpr ⟨_,_,hx,hy,rfl⟩,rfl⟩,?_⟩
  simp only [Layer.item,tri,arg,res,π₀_pair,π₁_pair]
  exact ⟨⟨zp,u,hx,hy,w⟩,zq⟩

end IU1636.Relative

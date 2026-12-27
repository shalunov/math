import IU11122RationalRayMass

set_option maxHeartbeats 6500000
set_option maxRecDepth 3000
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t : V.obj}
variable {A B C D : N V}

/-- Cancel a common first summand of two actual cut sums. At each
internal mesh the two grid indices differ by at most 2+1. -/
theorem cut_add_cancel_left {u v w z : V.obj}
    (cu : Cut V.toSets u) (cv : Cut V.toSets v)
    (cw : Cut V.toSets w) (cz : Cut V.toSets z)
    (uv : Add V.toSets u v z) (uw : Add V.toSets u w z) : v = w := by
  have bound {i l r s : N V} (lo : i+l ≤ s+1) (hi : s ≤ i+r+2) : l ≤ r+(2+1) := by
    apply le_of_not_gt
    intro gt
    have upper : i+l ≤ i+(r+(2+1)) := calc
      _ ≤ s+1 := lo
      _ ≤ i+r+2+1 := add_le_add_left hi _
      _ = _ := by rw [add_assoc (i+r),add_assoc]
    exact (plus_strict gt i).not_ge upper
  apply small_eq cv cw (2+1) (2+1)
  intro m pm
  have a := sum_grid cu cv cz uv pm
  have b' := sum_grid cu cw cz uw pm
  exact ⟨bound a.1 b'.2,bound b'.1 a.2⟩

variable (P : BinaryPushforward V j x b μ d S c F ν)
include P

/-- The literal signed-cut event (a/D,(a+h)/D] has cut mass h/D. -/
theorem rational_half_open (a h D : N V) (pD : 0 < D) (top : a+h ≤ D) :
    ∃ e, V.mem e c ∧
      (∀ y, V.mem y e ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) ∧
      Weight h D (V.app ν e) := by
  have le : a ≤ a+h := le_add_of_nonneg_right (N.nonneg h)
  obtain ⟨u,_,mu,hu,_,_,_,wu⟩ := rational_closed_lower P a D pD (le.trans top)
  obtain ⟨v,_,mv,hv,_,_,_,wv⟩ := rational_closed_lower P (a+h) D pD top
  have sub := rational_lower_sub P pD pD (mul_le_mul_of_nonneg_right le pD.le) hu hv
  obtain ⟨e,dif⟩ := difference V.laws v u
  have me := P.prob.1.2.2.1 _ _ _ mv mu dif
  refine ⟨e,me,?_,?_⟩
  · intro y
    rw [dif y,closed_lower_iff.mp hv y,closed_lower_iff.mp hu y]
    tauto
  have dis : Disjoint V.toSets u e := fun y m l => ((dif y).mp l).2 m
  have cover : UnionOf V.toSets u e v := by
    intro y
    rw [dif y]
    exact ⟨fun m => or_iff_not_imp_left.mpr (fun n => ⟨m,n⟩),
      fun l => l.elim (sub y) And.left⟩
  have ad := P.prob.2.2.2.2.2.1 _ _ _ mu me dis cover
  obtain ⟨z,wz⟩ := low_set h D
  have eq := cut_add_cancel_left (weight_cut pD wu) (P.prob.2.2.1 _ me)
    (weight_cut pD wz) (weight_cut pD wv) ad (weight_add pD wu wz wv)
  rw [eq]
  exact wz

end
end IU11122

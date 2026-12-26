import InternalDouchaValidRoster16410
import SINMetrization16410

/-! Decode the first-order cut table into the original typed radius
API. No topology or separation is assumed for the pseudometric part. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

namespace IU16410.DouchaRoster
open ZFCModel
variable {M : ZFCModel.{0}}

structure MetricCuts (G : GroupCode M) (d : M.obj) : Prop where
  finite : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∃ q : Radius M, q.small d x y
  upper : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q r : Radius M, q.le r → q.small d x y → r.small d x y
  rounded : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → ∃ r : Radius M, r.le q ∧ ¬q.le r ∧ r.small d x y
  diag : ∀ x, M.mem x G.carrier → ∀ q : Radius M, q.small d x x
  symm : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → q.small d y x
  triangle : ∀ x y z, M.mem x G.carrier → M.mem y G.carrier → M.mem z G.carrier →
    ∀ q r s : Radius M, q.sum r s → q.small d x y → r.small d y z → s.small d x z
  left : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod a x) (G.prod a y)
  right : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod x a) (G.prod y a)

theorem metric_cuts_of_raw {G : GroupCode M} {d : M.obj}
    (P : RawBiPseudo M G.carrier G.mul d M.omega M.empty M.one) : MetricCuts G d := by
  obtain ⟨fin,up,round,diag,symm,tri,l,r⟩ := P
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,b,h,c⟩ := fin x y hx hy
    exact ⟨actual_radius h,(cut_test_iff (actual_radius h) _ _ _).mp c⟩
  · intro x y hx hy q r le hit
    exact (cut_test_iff r _ _ _).mp (up x y _ _ _ _ hx hy (radius_valid q) (radius_valid r)
      ((compare_iff q r).mpr le) ((cut_test_iff q _ _ _).mpr hit))
  · intro x y hx hy q hit
    obtain ⟨a,b,h,le,no,test⟩ := round x y _ _ hx hy (radius_valid q) ((cut_test_iff q _ _ _).mpr hit)
    let r := actual_radius h
    exact ⟨r,(compare_iff r q).mp le,fun d' => no ((compare_iff q r).mpr d'),
      (cut_test_iff r _ _ _).mp test⟩
  · exact fun x hx q => (cut_test_iff q _ _ _).mp (diag x _ _ hx (radius_valid q))
  · exact fun x y hx hy q hit => (cut_test_iff q _ _ _).mp (symm x y _ _ hx hy (radius_valid q)
      ((cut_test_iff q _ _ _).mpr hit))
  · exact fun x y z hx hy hz q r s sum p q' =>
      (cut_test_iff s _ _ _).mp (tri x y z _ _ _ _ _ _ hx hy hz (radius_valid q) (radius_valid r)
        (radius_valid s) ((add_iff q r s).mpr sum) ((cut_test_iff q _ _ _).mpr p)
        ((cut_test_iff r _ _ _).mpr q'))
  · intro a x y ha hx hy q
    have law := l a x y _ _ _ _ ha hx hy ((mul_values_iff G ha hx).mpr rfl)
      ((mul_values_iff G ha hy).mpr rfl) (radius_valid q)
    exact (cut_test_iff q _ _ _).symm.trans (law.trans (cut_test_iff q _ _ _))
  · intro a x y ha hx hy q
    have law := r a x y _ _ _ _ ha hx hy ((mul_values_iff G hx ha).mpr rfl)
      ((mul_values_iff G hy ha).mpr rfl) (radius_valid q)
    exact (cut_test_iff q _ _ _).symm.trans (law.trans (cut_test_iff q _ _ _))

theorem metric_separation_of_raw {G : GroupCode M} {d x y : M.obj}
    (S : CutSeparates M G.carrier d M.omega M.empty M.one)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (ne : x ≠ y) :
    ∃ q r : Radius M, q.sum q r ∧ ¬r.small d x y := by
  obtain ⟨a,b,c,e,ha,hb,sum,no⟩ := S x y hx hy ne
  let q := actual_radius ha
  let r := actual_radius hb
  exact ⟨q,r,(add_iff q q r).mp sum,fun h => no ((cut_test_iff r _ _ _).mpr h)⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.metric_cuts_of_raw
#print axioms IU16410.DouchaRoster.metric_separation_of_raw

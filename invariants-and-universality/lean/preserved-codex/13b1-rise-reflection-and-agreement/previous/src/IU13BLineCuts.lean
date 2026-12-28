import IU13BLineClock
import SignedLine1796

namespace IU13B.ModelBT.Line.Cuts
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {L : Line M} {P S f m W F x y z : M.obj}
set_option maxHeartbeats 2000000

open IU16410.SINMetric IU16411 IU1796.Ground IU1796.History

/-- The actual internal cuts, two operation graphs and principal
unit cut. There is no cardinality bound on the cut space here. -/
theorem coefficients (M : ZFCModel.{0}) :
    ∃ Q R f g w, Coefficients M Q R f g w := by
  obtain ⟨Q,q,_⟩ := fractions M
  obtain ⟨R,r⟩ := upper_line q
  obtain ⟨⟨_,s⟩,⟨_,t⟩⟩ := frac_ops q
  obtain ⟨f,a⟩ := real_graph q r s radius_sum_exists
  obtain ⟨g,b⟩ := real_graph q r t times_exists
  obtain ⟨w,u,e⟩ := principal q (unitRadius M)
  exact ⟨Q,R,f,g,w,r,a,b,(r _).mpr u,e⟩

theorem signed (M : ZFCModel.{0}) (Q R : M.obj) :
    ∃ S, SignedLine M Q R S := by
  obtain ⟨T,t⟩ := M.cartesian M.two R
  obtain ⟨S,s⟩ := M.cut T (push M.empty (push M.one (push Q (M.env R))))
    (fun v => (∃ a, M.mem a (v 4) ∧ v 0 = M.ordered (v 1) a) ∨
      (∃ a, M.mem a (v 4) ∧ a ≠ v 3 ∧ v 0 = M.ordered (v 2) a)) (by sets16410)
  refine ⟨S,fun z => ⟨fun h => ((s _).mp h).2,fun h => (s _).mpr ⟨?_,h⟩⟩⟩
  rcases h with ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩
  · have y : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
    exact (t _).mpr ⟨_,_,y,ha,rfl⟩
  · exact (t _).mpr ⟨_,_,(M.mem_succ _ _).mpr (.inr rfl),ha,rfl⟩

def StrictPart (M : ZFCModel.{0}) (S W G : M.obj) :=
  M.Rel S S G (fun x y => M.atPair W x y ∧ x ≠ y)

theorem strict_part (M : ZFCModel.{0}) (S W : M.obj) :
    ∃ G, StrictPart M S W G :=
  M.relate S S (M.env W) (fun v => M.atPair (v 2) (v 0) (v 1) ∧ v 0 ≠ v 1) (by sets16410)

end IU13B.ModelBT.Line.Cuts

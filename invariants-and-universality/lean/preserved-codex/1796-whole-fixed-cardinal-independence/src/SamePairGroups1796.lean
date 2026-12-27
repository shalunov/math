import GroupCardinals1796
import JointBounds1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def PositiveGroups (M : ZFCModel.{0}) :=
  GroupUniversal M (MetricClass M (fun _ => True)) ∧
  GroupUniversal M (MetricClass M Abelian) ∧ GroupUniversal M (AllAbelian M) ∧
  ∀ L, WordSystem M L → GroupUniversal M (MetricClass M (fun G => Satisfies G L))

theorem positive_group_classes (E : CohenExtension.{0}) (g : GroundAndUpper E) :
    PositiveGroups E.ground := by
  let V := E.ground
  have metric {C : GroupCode V → Prop} (u : UniversalMetric V C) :
      GroupUniversal V (MetricClass V C) := by
    obtain ⟨H,t,_,_,_,m,b,c,p⟩ := u
    exact ⟨H,t,⟨m,b,c⟩,fun G s h => p G s h.1 h.2.1 h.2.2⟩
  obtain ⟨_,_,_,_,_,m,a,t,w,_⟩ := g
  obtain ⟨P,T,h,c,b,p⟩ := t
  exact ⟨metric m,metric a,⟨P,T,⟨h,c,b⟩,fun G s z => p G s z.1 z.2.1 z.2.2⟩,
    fun L e => metric (w L e)⟩

/-- One actual Cohen pair. Part (a) is decided in opposite directions
    at the same preserved aleph. The real positive and upper statements
    and reduction to additive groups from the original pair are retained. -/
theorem group_independence_17_9_6 (h : IU16410.ConZFC) :
    ∃ E : CohenExtension.{0}, GroundAndUpper E ∧ RealBounds E.extension ∧
      PositiveGroups E.ground ∧ ExactGroups E.extension ∧ Omits E.extension ∧
      ∃ b, E.ground.Next E.ground.K b ∧
        E.extension.Equinum (E.extension.power E.extension.K) (E.includeGround b) := by
  obtain ⟨E,g,r⟩ := joint_bounds_17_9_6 h
  have d := g
  obtain ⟨_,raw,pr,_,_,_,_,_,_,_,_,_,_,_,upper⟩ := d
  have negative := cohen_omission E raw pr
  exact ⟨E,g,r,positive_group_classes E g,exact_groups negative upper,negative,
    extension_power_next E raw pr⟩

end IU1796.Lower

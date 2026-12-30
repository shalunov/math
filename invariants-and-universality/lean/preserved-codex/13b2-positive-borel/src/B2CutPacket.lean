import B2HighRuns
import SharpActualEMCrossSilver
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {κ δ i j n m J E G d e w z : V.obj}

def crossingTest (V : ZFCModel.{0}) (A γ : V.obj) (H : V.obj → Prop) :=
  ∃ k v W Q D E S, SharpEMSearchBound V A γ k ∧ H v ∧ V.mem k v ∧
    sharpEMCutFrame V A v W Q D E S ∧
    ∀ d, V.Ordinal d → ∃ σ L Y F t X,
      SharpEMRealizationTest V A γ k v σ L Y H ∧
      V.Map F (V.succ d) t ∧ sharpEMAccum V H t ∧
      (∀ h, V.mem h (V.succ d) → V.mem v (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
        sharpEMRealizingLevel V A γ σ σ L L (V.app F h) t X) ∧
      (∀ h l, V.mem h (V.succ d) → V.mem l (V.succ d) → V.mem h l → V.mem (V.app F h) (V.app F l)) ∧
      ∀ G : SharpEMDecoder V,
        sharpEMCrossGap G A γ σ L Y v W Q S H ∨ sharpEMCrossTrial G A Y W Q S

theorem packetBarrier.crossing_iff {H : V.obj → Prop} :
    packetBarrier V A γ H ↔ crossingTest V A γ H := by
  refine exists_congr fun k => exists_congr fun v => exists_congr fun W => exists_congr fun Q =>
    exists_congr fun D => exists_congr fun E => exists_congr fun S =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun g => forall_congr' fun d => imp_congr_right fun _ =>
    exists_congr fun σ => exists_congr fun L => exists_congr fun Y => exists_congr fun F =>
    exists_congr fun t => exists_congr fun X => and_congr_right fun q => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun G => ?_
  have e := or_congr (q.cross_gap G g) (q.cross_change G g)
  refine ⟨fun h => e.mp h.2,fun h => ⟨?_,e.mpr h⟩⟩
  intro i r K Z O C N P R C' N' P' l f g'
  exact ⟨q.local_closed G l f g',q.local_truth G l f g'⟩

end IU13B2.Dyadic.InternalTree.Loom

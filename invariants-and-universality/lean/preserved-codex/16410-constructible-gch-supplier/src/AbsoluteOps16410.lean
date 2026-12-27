import AbsoluteCyl16410
import AbsoluteSeq16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

namespace U
theorem mPlot (i A R : Nat) : U (fun M _ s => M.mem (s i) (plot M (s A) (s R))) := by
  have p : U (fun M _ s => M.mem (s i) (s A) ∧
      ∃ x, M.mem x (s R) ∧ M.mem x (seq M (s A)) ∧ s i=M.ev x M.empty) := by
    apply U.both; apply U.mem;apply U.exIn;apply U.both;apply seqMem;apply zeroVal
  apply p.congr; intro M _ _ s _
  rw [plot_iff]
  exact and_congr Iff.rfl (exists_congr fun _ =>
    ⟨fun ⟨m,a,b⟩ => ⟨a,b.symm,m⟩,fun ⟨a,b,m⟩ => ⟨m,a,b.symm⟩⟩)

theorem plotG (z A R : Nat) :
    U (fun M _ s => s z=Construct.plot M (s A) (s R)) := by
  apply setGraph
  · apply mPlot
  intro M D h s b x m
  exact h.down (b A) ((plot_iff M _ _ _).mp m).1
end U

variable {u v R : M.obj}
theorem plot_inL (hA : InL M A) (hR : InL M R) :
    InL M (plot M A R) := by
  apply Small.set_by_test (fun _ m => inL_down hA ((plot_iff M A R _).mp m).1)
    ((U.mPlot 0 1 2).test M)
    (push ⟨A,hA⟩ (fun _ => ⟨R,hR⟩))
  exact fun _ => Iff.rfl
end Readback
end IU16410.Construct

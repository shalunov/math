import FirstJump.ShiftedFacts
import FirstJump.ObservedProgram
import FirstJump.CylinderReceiver

/-! The selection from (iv) supplies the closed sections, probability
space, row programs and all local witnesses used in recovery. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.Internal.Shifted FirstJump.AttainmentInternal
open FirstJump.ShiftedFacts FirstJump.RecoveryInternal FirstJump.EstimateReceiver
open FirstJump.Majorants.Internal.L2 (grid selected_event)
open RR.Internal.Listing (blank)
noncomputable section
namespace FirstJump.ShiftedReceiver
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
variable {E : Real M} {d : N M} {f β C τ μ : Real M → Real M}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

theorem local_rows (h : Selection F E d f β C τ μ) :
    ∃ a, ReadbackInternal.Rows (condition β C τ μ d) a (sample (hi d)) (lo (hi d)) μ
      (fun n x s => selected_event β C d n x s (μ x)) := by
  obtain ⟨a,g⟩ := ObservedProgram.program (lo (lo d))
  refine ⟨a,fun x r v => ?_⟩
  obtain ⟨V,k,c⟩ := CylinderReceiver.cut v.2.2
  refine ⟨V,k,fun s t => ?_⟩
  obtain ⟨z,W,u,w,l⟩ := g (join r s)
  exact ⟨z,W,u,w,fun n => difference h x (c s t) n (l n)⟩

theorem recover (ad : AD M) (dc : DC M) (map : DegreeMap F)
    (dom : OnCone (Internal.Above F)) (t : Internal.Cofinal (Internal.Tested F))
    (h : Selection F E d f β C τ μ) {G : Cuts M}
    (dg : Defined G) (op : OpenCuts G)
    (lower : Lower G (grid (tables C) (chartRow d)) (selected_event β C d) (sample (hi d)) (lo (hi d)))
    (out : Exterior G) (sep : Separation G) :
    OnCone (Internal.AboveJump F) := by
  obtain ⟨a,r⟩ := local_rows h
  have min : OnCone (fun b => Least (sectionK β C b) (μ b) ∧ MartinLof b (μ b)) :=
    ⟨blank M,fun b _ => ⟨least h b,h.params.random b⟩⟩
  exact EstimateReceiver.recover ad map dom (adjoins ad dc map dom t) h.grid
    (ShiftedFacts.sectionD h) (closed h) min (same h) (predicate h) h.params.condition
    r dg op lower out sep

/-- The tests produce a *single* selection. Every base subsequently
used for the cuts and the degree identities can depend on that selection. -/
theorem from_tests (ad : AD M) (dc : DC M) (map : DegreeMap F)
    (dom : OnCone (Internal.Above F)) (t : Internal.Cofinal (Internal.Tested F)) :
    ∃ E d f β C τ μ, Selection F E d f β C τ μ ∧
      ∀ G, Defined G → OpenCuts G →
        Lower G (grid (tables C) (chartRow d)) (selected_event β C d) (sample (hi d)) (lo (hi d)) →
        Exterior G → Separation G → OnCone (Internal.AboveJump F) := by
  obtain ⟨E,d,f,β,C,τ,μ,h⟩ := iv ad dc map dom (Transfer.Internal.cofinal_tested_iff.mp t)
  exact ⟨E,d,f,β,C,τ,μ,h,fun _ => recover ad dc map dom t h⟩

end FirstJump.ShiftedReceiver

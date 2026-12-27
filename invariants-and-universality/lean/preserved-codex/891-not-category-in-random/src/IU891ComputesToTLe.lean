import IU891TraceSimulation

/-! A physical computation yields a native reduction in the original model. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
namespace IU891.Simulation
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

def stopTime (code : N M) (oracle : Real M) (i : N M) :=
  pick 0 (first code oracle i)

theorem first_time (code : N M) (oracle : Real M) (i : N M)
    (exists_halt : ∃ k, halt code (run code oracle i k) = 0) :
    first code oracle i (stopTime code oracle i) := by
  have d : D (base M) (fun x => halt code (run code oracle i (asN M x)) = 0) := by
    rw [← (run_inside code oracle i).graph.fun_eq,← (halt_comp (o:=bit oracle) code).1.graph.fun_eq]
    fd
  obtain ⟨k,hk⟩ := Machine.least (P:=fun j => halt code (run code oracle i j) = 0) d exists_halt
  have eq : stopTime code oracle i = k :=
    pick_spec (p:=first code oracle i) hk (fun _ h => Machine.Smallest.eq h hk)
  rw [eq]
  exact hk

theorem computes_to_TLe {oracle output : Real M}
    (h : Internal884.Computes oracle.v output.v) : TLe output oracle := by
  obtain ⟨p,⟨l,hl,g⟩,runs⟩ := h
  let len : N M := ⟨l,hl⟩
  let code := binary M p len
  have result (i : N M) : ∃ k, first code oracle i k ∧
      tag code (run code oracle i k) = bit output i := by
    rcases runs _ i.ok with ⟨yes,h₁⟩|⟨no,h₀⟩
    · change M.mem i.v output.v at yes
      rw [bit,ite_eq_left yes]
      exact trace_sim (len:=len) g (.inr rfl) h₁
    · change ¬ M.mem i.v output.v at no
      rw [bit,ite_eq_right no]
      exact trace_sim (len:=len) g (.inl rfl) h₀
  have least (i : N M) : first code oracle i (stopTime code oracle i) := by
    obtain ⟨k,hk,_⟩ := result i
    exact first_time _ _ _ ⟨k,hk.1⟩
  have search : Computes (bit oracle) (stopTime code oracle) := by
    apply ((halt_comp code).ap (run_comp code oracle)).search
    intro i
    simp only [lo_cp,hi_cp]
    exact least i
  have calcState := (run_comp code oracle).ap (Computes.ident.pair search)
  apply ((tag_comp code).ap calcState).cong
  intro i
  obtain ⟨k,hk,eq⟩ := result i
  rw [lo_cp,hi_cp,Machine.Smallest.eq (least i) hk]
  exact eq

end IU891.Simulation

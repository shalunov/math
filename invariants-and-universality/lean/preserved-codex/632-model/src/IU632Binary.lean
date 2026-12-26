import IU632Space
import IU632Data
import IU632Markers

/-! A complete binary tail invariant of an admissible ternary word. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical
def repeats (p : Fn M) : Real M := tape (fun i => if p i = p (S (S i)) then 1 else 0)

theorem rv_repeats {Γ : Type u} {A : Ctx M Γ} {p : Γ → Fn M} (h : FnV A p) :
    RV A (fun a => repeats (p a)) := by
  obtain ⟨_,_,rfl⟩ := h.repr
  apply FnV.tape
  unfold FnV
  fd

theorem mem_repeats {p : Fn M} (hp : Inside p) (i : N M) :
    M.mem i.v (repeats p).v ↔ p i = p (S (S i)) := by
  have h : Inside (fun i => if p i = p (S (S i)) then 1 else 0) := by
    rw [← hp.graph.fun_eq]
    apply graph_exists
    fd
  rw [repeats,h.spec.2]
  by_cases e : p i = p (S (S i)) <;> simp [e,nz]

theorem orbit_tail {p q : Fn M} (ip : Inside p) (iq : Inside q)
    (hp : Admissible p) (hq : Admissible q) :
    orbit p = orbit q ↔ Tail (bit (repeats p)) (bit (repeats q)) := by
  have k (i j) : bit (repeats p) i = bit (repeats q) j ↔
      (p i = p (S (S i)) ↔ q j = q (S (S j))) := by
    unfold bit
    rw [mem_repeats ip,mem_repeats iq]
    by_cases e : p i = p (S (S i)) <;> by_cases f : q j = q (S (S j)) <;>
      simp [e,f,nz,Ne.symm nz]
  rw [orbit_eq ip iq hq, F_iff_repeats ip iq hp hq]
  simp only [Tail,k]

theorem repeats_surj (x : Real M) :
    ∃ p : Fn M, Inside p ∧ Admissible p ∧ repeats p = x := by
  obtain ⟨p,hp,ha,hb,h⟩ := markers x
  exact ⟨p,hp,⟨ha,hb⟩,Real.by_mem fun i => (mem_repeats hp i).trans (h i).symm⟩

end InvariantsUniversality.Chapter6.InternalJ

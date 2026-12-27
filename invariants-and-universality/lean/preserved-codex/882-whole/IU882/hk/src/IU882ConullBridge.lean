import IU882BudgetBridge
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Fair
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}

open IU821FO

theorem row_matches (B : Real M) (n : N M) : Matches B (row B n) n := by
  intro w
  have h := row_bit B n w
  unfold bit at h
  unfold Mark
  by_cases l : M.mem (cp n w).v B.v <;> by_cases m : M.mem w.v (row B n).v <;>
    simp [l,m,nz,Ne.symm nz] at h ⊢

theorem wrap (O : Real M) : ∃ B, ∀ n, Matches B O n := by
  obtain ⟨U,k⟩ := sep M.omega ((Num.norm (V.root M)).hi.v.mem (V.const O.v))
  let B : Real M := ⟨U,fun _ h => ((k _).mp h).1⟩
  refine ⟨B,fun n w => ?_⟩
  change M.mem (cp n w).v U ↔ _
  rw [k,and_iff_right (cp n w).ok,asN_v,hi_cp]

theorem code_iff (P : Real M → Prop) :
    Conull M P ↔ ∀ n : N M, ∃ B : Real M,
      Capacity B n ∧ ∀ x, ¬ P x → OpenAt B n x := by
  constructor
  · intro h n
    obtain ⟨O,d,t⟩ := h n
    obtain ⟨B,k⟩ := wrap O
    refine ⟨B,to_capacity (k n) d,fun x e => ?_⟩
    obtain ⟨w,a,u⟩ := t x e
    exact ⟨w,(k n w).mpr a,u⟩
  · intro h n
    obtain ⟨B,d,t⟩ := h n
    refine ⟨row B n,to_budget (row_matches B n) d,fun x e => ?_⟩
    obtain ⟨w,a,u⟩ := t x e
    exact ⟨w,(row_matches B n w).mp a,u⟩

theorem small_cover (B : Real M) (h : Small B) {P : Real M → Prop}
    (e : ∀ x, ¬ P x → AllOpen B x) : Conull M P :=
  (code_iff P).mpr (fun n => ⟨B,h n,fun x l => e x l n⟩)
end IU882.Fair

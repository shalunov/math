import IU222Rows
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

/-- The bound belongs to the model, and may depend on the row. -/
def TailEq (x y : Real M) := ∃ n : N M, ∀ i, n ≤ i → bit x i = bit y i

theorem overwrite_prefix (x y : Real M) (n : N M) :
    Computes (bit y) (fun i => if i < n then bit x i else bit y i) := by
  apply D.ind (r:=fun k => Computes (bit y) (fun i => if i < k then bit x i else bit y i))
    _ _ _ n
  · obtain ⟨f,h⟩ := (bitIn x).repr
    obtain ⟨g,k⟩ := (bitIn y).repr
    rw [h,k]
    apply D.comp
    · fg
    · unfold FnV; fg
  · exact (Computes.self (bitIn _)).cong (fun i => (ite_eq_right (lt0 i)).symm)
  intro k ih
  open Computes in
    apply (ident.iflt (kon k) ih
      (ident.iflt (kon (S k)) (kon (bit x k)) (self (bitIn y)))).cong
    intro i
    by_cases h : i < k
    · simp only [h,trans h (next k),ite_true]
    rw [ite_eq_right h]
    split
    next hi => rw [(ltS.mp hi).resolve_right h]
    next => rfl

theorem tail_le {x y : Real M} (e : TailEq x y) : TLe x y := by
  obtain ⟨n,h⟩ := e
  apply (overwrite_prefix x y n).cong
  intro i
  split
  · rfl
  next d => exact (h _ ((total _ _).resolve_right d)).symm

theorem tail_degree {x y : Real M} (e : TailEq x y) : degree x = degree y := by
  apply (degree_eq _ _).mpr
  refine ⟨tail_le e,tail_le ?_⟩
  obtain ⟨n,h⟩ := e
  exact ⟨n,fun _ hi => (h _ hi).symm⟩

theorem roster_flip {I r t : M.obj}
    (h : ∀ i, M.mem i I → TailEq (row M r i) (row M t i))
    (a H : M.obj) :
    M.sUnion (read M H (draw M I a r)) = M.sUnion (read M H (draw M I a t)) := by
  rw [draw_congr (fun i hi => tail_degree (h i hi))]

end IU222FO

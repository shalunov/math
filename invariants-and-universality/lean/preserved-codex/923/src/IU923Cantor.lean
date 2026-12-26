import IU491FreeBits
import IU923Graph
import IU923Trees

namespace IU923

open InvariantsUniversality.JPCube

/-- Use one infinite column, then set every free bit of the resulting
partial assignment to false. Both the blank digit and the false digit
map to zero under predecessor. -/
theorem cantor_basis {A : Set (ℕ → Bool)}
    (h : light (fun x : ℕ → Bool => fun n => (x n).toNat) (fun x => x ∈ A))
    (ha : ¬IsMeagre A ∨ 0 < fairHaar A) :
    ∃ x, x ∈ A ∧ hyp (fun n => (x n).toNat) := by
  let col : ℕ → Unit := fun _ => ()
  have hc : ColumnInfinite col := by
    intro j
    have e : col ⁻¹' {j} = Set.univ := Set.ext (fun _ => by simp [col])
    rw [e]
    exact Set.infinite_univ
  have hr : RecursiveColumns col := by
    apply Computable.computablePred
    exact (Computable.const true).of_eq (by intros; simp [col])
  have cubes := (printed_free_bits_4_9_1 hc).2 h.toJPCube hr
  obtain ⟨a, F, _, hsub, hh⟩ := ha.elim cubes.1 cubes.2
  let x : ℕ → Bool := fun i => (assignment a F i).getD false
  refine ⟨x, hsub ?_, ?_⟩
  · intro i hi
    simp [x, assignment, hi]
  · have hg : hyp (fun i => Encodable.encode (assignment a F i)) :=
      hyp_of_graph_proj (proj_of_sigma11 hh.1)
    have e : run .pred ∘ (fun i => Encodable.encode (assignment a F i)) =
        (fun n => (x n).toNat) := by
      funext i
      simp only [Function.comp_apply, PR.run_pred, x]
      cases assignment a F i with
      | none => rfl
      | some b => cases b <;> rfl
    rw [← e]
    exact hyp_map hg .pred

end IU923

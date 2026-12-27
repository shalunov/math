import DyadicLaw
import DyadicOpenCode

/-! For a single relation coding the entire sequence of tests, internal
real choice can select a sequence of open covers at the geometric prices. -/
namespace IU872.ZF
universe u
variable {V : Type u} {E : V → V → Prop}

namespace Ops
variable (M : Ops V)

/-- Eligible covers for the column n of a coded family C. -/
def ColumnCover (I R C k n O : V) : Prop :=
  ∃ j, M.AddTrace k n j ∧ M.CostCover I R (M.succ j) O ∧
    ∀ x, M.E x R → M.App C x n ∨ M.E x O

theorem column_cover_fo (I R C k : V) :
    M.FO (fun a : V × V => M.ColumnCover I R C k a.1 a.2) := by
  unfold ColumnCover
  apply FO.ex
  apply FO.and
  · unfold AddTrace
    zf_form
  apply FO.and
  · exact FO.subst₂ (p := M.CostCover I R) (M.cost_fo I R) (.succ .last) (.prev .last)
  · zf_form

end Ops

namespace ZFAD
variable (z : ZFAD E) {I : V}

/-- A single internal incidence relation suffices. Every selected witness
is a genuine open set in the model, and the sequence of opens is internal. -/
theorem dyadic_ae_family (sub : z.ops.Sub I z.ops.N)
    {p : z.ops.El (z.model.space I z.model.tape) → z.ops.El z.ops.N → Prop}
    (fam : z.ops.Family (z.model.space I z.model.tape) z.ops.N p)
    (each : ∀ n, z.ops.AE I (z.model.space I z.model.tape) (fun x => p x n)) :
    z.ops.AE I (z.model.space I z.model.tape) (fun x => ∀ n, p x n) := by
  obtain ⟨C,ec⟩ := fam
  let R := z.model.space I z.model.tape
  apply z.model.ae_coded_covers sub
  intro k hk
  have total : ∀ n, E n z.ops.N → ∃ O, z.ops.SquareOpen I R O ∧
      z.ops.ColumnCover I R C k n O := by
    intro n hn
    obtain ⟨j,hj,e,_⟩ := z.model.add_total hk hn
    obtain ⟨O,co,w⟩ := each ⟨n,hn⟩ _ (z.model.ind.2 _ hj)
    exact ⟨O,co.1,j,e,co,fun x hx =>
      (w ⟨x,hx⟩).imp_left (ec ⟨x,hx⟩ ⟨n,hn⟩).mpr⟩
  obtain ⟨f,ff,ef⟩ := z.dyadic_choose_opens sub (z.ops.ColumnCover I R C k)
    (z.ops.column_cover_fo I R C k) total
  refine ⟨f,ff,?_⟩
  intro n U j hn nu add
  obtain ⟨l,e,co,w⟩ := ef _ _ nu
  obtain rfl := z.model.add_eq hk hn e add
  exact ⟨co,fun x => (w x.val x.property).imp_left (ec x ⟨n,hn⟩).mp⟩

end ZFAD
end IU872.ZF

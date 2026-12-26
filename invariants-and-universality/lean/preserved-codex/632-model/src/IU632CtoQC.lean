import IU632Model

namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU16410
universe u

/-- Read the class of the even bits and the real on the odd bits.
Both projections use the model's own natural numbers. -/
theorem c_to_qc (M : Model.{u}) :
    Onto (M := M) (cantor M) (product M.mem (quot M) (cantor M)) := by
  let left : M.obj → Fn M := fun a i => bit (view M a) (plus i i)
  let right : M.obj → Fn M := fun a i => bit (view M a) (S (plus i i))
  have h := (RV.view (V.root M)).up.bit
  have i := Num.norm (V.last (base M))
  have hl : FnV (base M) left := h.call (i.add i)
  have hr : FnV (base M) right := h.call (i.add i).s
  obtain ⟨g, hg, he⟩ := graph_exists_on (M := M) (cantor M)
    (B := product M.mem (quot M) (cantor M)) ((v_cls hl.tape).ord hr.tape.v) (by
      intro a _
      exact ⟨_, _, (mem_quot M _).mpr ⟨tape (left a), rfl⟩,
        (M.power_spec _ _).mpr (tape (right a)).sub, (op_iff M _ _ _).mpr rfl⟩)
  refine ⟨g, hg, ?_⟩
  rintro p ⟨a, b, ha, hb, hp⟩
  obtain ⟨x, rfl⟩ := (mem_quot M a).mp ha
  let y : Real M := ⟨b, (M.power_spec _ _).mp hb⟩
  let w := IU823FO.join x y
  have el : tape (left w.v) = x := by
    apply Real.by_bit
    intro n
    rw [(hl.internal w.v).bit_tape]
    simp only [left, view_eq, bit_bool]
    exact (join_spec x y n).1
  have er : tape (right w.v) = y := by
    apply Real.by_bit
    intro n
    rw [(hr.internal w.v).bit_tape]
    simp only [right, view_eq, bit_bool]
    exact (join_spec x y n).2
  have hw : M.mem w.v (cantor M) := (M.power_spec _ _).mpr w.sub
  refine ⟨w.v, hw, ?_⟩
  rw [(op_iff M _ _ _).mp hp, ← el]
  change app M.mem g w.v (M.ordered (cls (tape (left w.v))) y.v)
  rw [← er]
  exact he _ hw

end InvariantsUniversality.Chapter6.InternalJ

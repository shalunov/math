import IU862CommuteSwap
import IU862LiftCutOpen
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200


def rectPart (M : Model.{u}) (A B : M.obj) (n j : N M) :=
  if IU821FO.Level n j ∧ M.mem (WordTape j).v A then
    PhysicalRectangle M B n (WordTape j) else M.empty

theorem rectPart_spec (A B : M.obj) (n j : N M) (r : Real M) :
    M.mem r.v (rectPart M A B n j) ↔
      M.mem (IU881.row M r 0).v (LabelCylinder M A n j) ∧ M.mem (TailTape M r).v B := by
  unfold rectPart LabelCylinder
  split
  · rw [physicalRectangle_spec,tapeCylinder_spec,view_eq,view_eq,
      and_iff_right ((C_spec _).mpr ⟨r,rfl⟩),
      and_iff_right ((C_spec _).mpr ⟨IU881.row M r 0,rfl⟩)]
  · exact iff_of_false (M.empty_spec _) (fun h => M.empty_spec _ h.1)

theorem rect_roster {A B : M.obj} {n : N M} (loc : TapeLocal M B (TailDepth n)) :
    ∃ G, Maps M M.omega (ActualBorel M) G ∧ DisjointRoster M G ∧
      ∀ j : N M, read M G j.v = rectPart M A B (HeadDepth n) j := by
  have d : V (base M) (fun x => rectPart M A B (HeadDepth n) (asN M x)) := by
    let j := Num.norm (V.root M)
    exact V.ite ((dWordLevel (Num.const _) j).and ((rvWordTape j).v.mem (V.const A)))
      (vPhysicalRectangle (V.const B) (Num.const _) (rvWordTape j)) (V.const M.empty)
  have t (x : M.obj) (_ : M.mem x M.omega) :
      M.mem (rectPart M A B (HeadDepth n) (asN M x)) (ActualBorel M) := by
    unfold rectPart
    split
    · exact clopen_is_borel (physical_rectangle_clopen n _ loc)
    · exact borel_empty M
  obtain ⟨G,g,e⟩ := realize M.omega (ActualBorel M) _ d t
  have eq (j : N M) : read M G j.v = rectPart M A B (HeadDepth n) j := by
    rw [e _ j.ok,asN_v]
  refine ⟨G,g,?_,eq⟩
  intro i j ij z h
  have hz := ((actualBorel_spec _).mp (g.2 _ i.ok)).1 _ h.1
  obtain ⟨r,rfl⟩ := (C_spec _).mp hz
  rw [eq,eq,rectPart_spec,rectPart_spec] at h
  apply labelRoster_disjoint A (HeadDepth n) i j ij (IU881.row M r 0).v
  rw [labelRoster_read,labelRoster_read]
  exact ⟨h.1.1,h.2.1⟩

theorem clopen_rectangle {A B laws : M.obj} (ad : AD M)
    (μ : CodedRowProbabilities M (ActualBorel M) laws)
    (m : BorelProbability M (read M laws (0 : N M).v))
    (a : InternallyClopen M A) (b : InternallyClopen M B) :
    ∃ E, InternallyClopen M E ∧
      (∀ r : Real M, M.mem r.v E ↔ M.mem (IU881.row M r 0).v A ∧ M.mem (TailTape M r).v B) ∧
      read M (ActualMeasure M (ProductClopen M laws)) E =
        CutMul M (read M (read M laws (0 : N M).v) A)
          (read M (ActualMeasure M (ProductClopen M (ShiftLawBank M laws 1))) B) := by
  obtain ⟨n,h,t⟩ := headTail_succ_depth_widen a.2.choose b.2.choose
  have ha := tapeLocal_mono a.2.choose_spec h
  have hb := tapeLocal_mono b.2.choose_spec t
  obtain ⟨G,g,d,e⟩ := rect_roster (A := A) hb
  let k := HeadDepth (S n)
  have cell (r : Real M) : M.mem r.v (RosterUnion M G) ↔
      M.mem (IU881.row M r 0).v A ∧ M.mem (TailTape M r).v B := by
    rw [rosterUnion_spec,and_iff_right ((C_spec _).mpr ⟨r,rfl⟩)]
    have hu := labelRoster_union a.1 ha
    have eq := rosterUnion_spec (LabelRoster M A k) (IU881.row M r 0).v
    rw [show RosterUnion M (LabelRoster M A k) = A from hu,
      and_iff_right ((C_spec _).mpr ⟨IU881.row M r 0,rfl⟩)] at eq
    rw [eq]
    simp only [e,rectPart_spec,labelRoster_read,exists_and_right,k]
  refine ⟨RosterUnion M G,⟨fun _ q => ((rosterUnion_spec _ _).mp q).1,S n,?_⟩,cell,?_⟩
  · intro x y p
    have q := (tape_prefix_exact_head_tail _ _ _).mp p
    rw [cell,cell]
    exact and_congr (ha _ _ q.1) (hb _ _ q.2)
  · let μ₁ := ActualMeasure M (ProductClopen M (ShiftLawBank M laws 1))
    have p := (actual_borel_product_probability ad μ).1
    have p₁ : BorelProbability M μ₁ := (actual_borel_product_probability ad
      (shifted_row_probabilities μ 1)).1
    have bc := p₁.1.2 B (clopen_is_borel b)
    let row := read M laws (0 : N M).v
    have g₀ := labelRoster_borel A k
    have bound := m.1.2 _ (clopen_is_borel a)
    have first : read M row A = CountableCutSum M (Values M row (LabelRoster M A k)) := by
      have v := m.2.2.2 _ g₀ (labelRoster_disjoint _ _)
      rw [show RosterUnion M (LabelRoster M A k) = A from labelRoster_union a.1 ha] at v
      exact v
    rw [p.2.2.2 G g d,cutMul_comm bound bc,first]
    apply countable_cut_sum_scale (probability_values_maps m g₀) (probability_values_maps p g) bc
    intro i
    rw [values_read,values_read,e,labelRoster_read,rectPart,LabelCylinder]
    dsimp only [k]
    split
    · rw [measured_clopen_physical_rectangle μ ad m n _ b.1 hb]
      exact cutMul_comm (m.1.2 _ (μ.has_cyl _ _)) bc
    · rw [m.2.1,p.2.1,cut_mul_zero bc]

end IU862.Native.Bridge
end

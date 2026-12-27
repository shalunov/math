import IU862Rectangle

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem shift_swap_eq {laws laws' : M.obj} (s : Swapped M laws' laws) :
    ShiftLawBank M laws' (S 1) = ShiftLawBank M laws (S 1) :=
  graphOn_eq (shiftLawBank_graph _ _) (shiftLawBank_graph _ _)
    (fun z _ => s.2.2 _ (tll (IU823FO.next 1) (leP _ (asN M z))))

theorem first_pair_rectangle {A B D laws W : M.obj} (ad : AD M)
    (p : GenuineRepresentingRows M laws W)
    (a : InternallyClopen M A) (b : InternallyClopen M B) (d : InternallyClopen M D) :
    ∃ E, InternallyClopen M E ∧
      (∀ r : Real M, M.mem r.v E ↔ M.mem (IU881.row M r 0).v A ∧
        M.mem (IU881.row M r 1).v B ∧ M.mem (TailTape M (TailTape M r)).v D) ∧
      read M (ProductClopen M laws) E =
        CutMul M (CutMul M (read M (read M laws (0 : N M).v) A)
          (read M (read M laws (1 : N M).v) B))
          (read M (ActualMeasure M (ProductClopen M (ShiftLawBank M laws (S 1)))) D) := by
  have μ := genuine_rows_projective p
  have h := (p.2.2 0).1
  have k := (p.2.2 1).1
  have k' : BorelProbability M (read M (ShiftLawBank M laws 1) (0 : N M).v) := by
    rw [shiftLawBank_at_zero]
    exact k
  obtain ⟨F,f,w,v⟩ := clopen_rectangle ad (shifted_row_probabilities μ 1) k' b d
  obtain ⟨E,e,y,z⟩ := clopen_rectangle ad μ h a f
  refine ⟨E,e,?_,?_⟩
  · intro r
    rw [y,w,tail_head]
  · have t := (actual_borel_product_probability ad (shifted_row_probabilities μ (S 1))).1
    rw [← actual_borel_probability_clopen (numeric_product_content μ) e,z,v,
      shiftLawBank_at_zero,shiftLawBank_step,
      cut_mul_assoc (h.1.2 _ (clopen_is_borel a)) (k.1.2 _ (clopen_is_borel b))
        (t.1.2 _ (clopen_is_borel d))]

theorem cyl_rows (n : N M) (x z : Real M) :
    M.mem z.v (TapeCylinder M n x) ↔
    M.mem (IU881.row M z 0).v (TapeCylinder M (HeadDepth n) (IU881.row M x 0)) ∧
    M.mem (IU881.row M z 1).v (TapeCylinder M (HeadDepth (TailDepth n)) (IU881.row M x 1)) ∧
    M.mem (TailTape M (TailTape M z)).v
      (TapeCylinder M (TailDepth (TailDepth n)) (TailTape M (TailTape M x))) := by
  have f := tape_exact_rectangle n (IU881.row M x 0) (TailTape M x) z
  have g := tape_exact_rectangle (TailDepth n) (IU881.row M (TailTape M x) 0)
    (TailTape M (TailTape M x)) (TailTape M z)
  rw [headTail_eta,tail_head,tail_head] at g
  rw [headTail_eta,g] at f
  exact f

theorem swapped_cylinder {laws laws' W W' : M.obj} (ad : AD M)
    (p : GenuineRepresentingRows M laws W) (q : GenuineRepresentingRows M laws' W')
    (s : Swapped M laws' laws) (n : N M) (x : Real M) :
    ∃ E', InternallyClopen M E' ∧
      (∀ r : Real M, M.mem r.v (TapeCylinder M n x) ↔ M.mem (SwapTape r).v E') ∧
      read M (ProductClopen M laws) (TapeCylinder M n x) = read M (ProductClopen M laws') E' := by
  have a := tapeCylinder_clopen (HeadDepth n) (IU881.row M x 0)
  have b := tapeCylinder_clopen (HeadDepth (TailDepth n)) (IU881.row M x 1)
  have d := tapeCylinder_clopen (TailDepth (TailDepth n)) (TailTape M (TailTape M x))
  obtain ⟨E,e,h,v⟩ := first_pair_rectangle ad p a b d
  obtain ⟨F,f,k,u⟩ := first_pair_rectangle ad q b a d
  have eq : TapeCylinder M n x = E := by
    apply M.ext
    intro z
    by_cases hz : M.mem z (C M)
    · obtain ⟨r,rfl⟩ := (C_spec _).mp hz
      exact (cyl_rows n x r).trans (h r).symm
    · exact iff_of_false (fun t => hz ((tapeCylinder_clopen n x).1 _ t)) (fun t => hz (e.1 _ t))
  refine ⟨F,f,fun r => ?_,?_⟩
  · rw [cyl_rows,k,swap_head,swap_second,and_left_comm,swap_tail]
  · rw [eq,v,u,s.1,s.2.1,shift_swap_eq s,
      cutMul_comm ((p.2.2 0).1.1.2 _ (clopen_is_borel a)) ((p.2.2 1).1.1.2 _ (clopen_is_borel b))]

end IU862.Native.Bridge
end

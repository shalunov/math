import IUBadForestShift

/-! The projection is injective within each connected component.
Cutting tail equivalence at a finite level thus gives a finite-class
Borel exhaustion of the shift graph. -/
namespace IUA11.Shift
open Game SimpleGraph Set
noncomputable section

def walkAlong (f : Vertex) (w : Word) : Vertex := w.foldl (fun g i => shift i g) f

theorem walk_meas (w : Word) : Measurable (fun f => walkAlong f w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (shift_meas i)

theorem reachable_iff (f g : Vertex) : graph.Reachable f g ↔ ∃ w, walkAlong f w = g := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨[],rfl⟩
    | cons e _ ih =>
      obtain ⟨i,rfl⟩ := e
      obtain ⟨w,hw⟩ := ih
      exact ⟨i :: w,hw⟩
  · rintro ⟨w,rfl⟩
    induction w generalizing f with
    | nil => exact .refl _
    | cons i w ih =>
      exact (show graph.Adj f (shift i f) from ⟨i,rfl⟩).reachable.trans (ih _)

theorem reach_meas : MeasurableSet {p : Vertex × Vertex | graph.Reachable p.1 p.2} := by
  simp only [reachable_iff,ofPred_exists]
  exact MeasurableSet.iUnion fun w => measurableSet_eq_fun ((walk_meas w).comp measurable_fst)
    measurable_snd

def stage (n : ℕ) (f g : Vertex) :=
  graph.Reachable f g ∧ ∀ j ≥ n, root f j = root g j

theorem stage_equiv (n : ℕ) : Equivalence (stage n) where
  refl _ := ⟨.refl _,fun _ _ => rfl⟩
  symm h := ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩
  trans h k := ⟨h.1.trans k.1,fun j hj => (h.2 j hj).trans (k.2 j hj)⟩

theorem stage_fin (n : ℕ) (f : Vertex) : {g | stage n f g}.Finite := by
  apply Set.Finite.of_injOn (f := fun g (i : Fin n) => root g i.val)
    (mapsTo_univ _ _) _ (finite_univ)
  intro g hg u hu he
  apply root_inj (hg.1.symm.trans hu.1)
  funext j
  rcases lt_or_ge j n with hj | hj
  · exact congrFun he ⟨j,hj⟩
  exact (hg.2 j hj).symm.trans (hu.2 j hj)

theorem stage_reach (f g : Vertex) : graph.Reachable f g ↔ ∃ n, stage n f g := by
  refine ⟨?_,fun ⟨_,h⟩ => h.1⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact ⟨0,(stage_equiv _).refl _⟩
  | @cons f g u h q ih =>
    obtain ⟨n,r,hr⟩ := ih
    obtain ⟨_,m,_,e⟩ := show ∃ i, Along i (root f) (root g) from projection.map_rel' h
    refine ⟨max n (m+1),h.reachable.trans r,fun j hj => ?_⟩
    exact (toggle_other (show j ≠ m by omega) (root f)).symm.trans
      ((congrFun e j).trans (hr j (by omega)))

def exhaustion : GH.Exhaust graph where
  rel := stage
  eqv := stage_equiv
  inc h _ _ r := ⟨r.1,fun j hj => r.2 j (h.trans hj)⟩
  fin := stage_fin
  reach := stage_reach

theorem borels : GH.Borels graph exhaustion := by
  refine ⟨measurable_adj,fun n => ?_⟩
  change MeasurableSet {p : Vertex × Vertex | stage n p.1 p.2}
  have hh (j : ℕ) : MeasurableSet {p : Vertex × Vertex |
      j ≥ n → root p.1 j = root p.2 j} := by
    by_cases he : j ≥ n
    · simp only [he,forall_const]
      exact measurableSet_eq_fun (root_meas.comp measurable_fst).eval
        (root_meas.comp measurable_snd).eval
    simp [he]
  unfold stage
  rw [ofPred_and,ofPred_forall]
  exact reach_meas.inter (MeasurableSet.iInter hh)

end
end IUA11.Shift

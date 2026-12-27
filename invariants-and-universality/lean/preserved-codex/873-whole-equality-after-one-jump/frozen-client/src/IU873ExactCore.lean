import IUS73Result

/-! §8.7.3 on the original internal event. The reverse direction recovers
the actual essential-row incidence from the lower bound on that event. -/
open IU16410 IU823FO IU881 IU873 IU873Support Classical
noncomputable section
namespace IU873Client
universe u
variable {M : Model.{u}} {I a H : M.obj} {b : Real M}

/-- For this very map the jump event is full exactly when the original
support obligations hold. The matched receiver supplies the forward
mathematics, including the common joint and output jump identity. -/
theorem event_iff_support (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    M.mem (fullEvent I a H b) (coins M I a) ↔ SupportFacts I a H := by
  refine ⟨fun full => ?_,fun facts => (internal_event_of_support ad d h facts).2⟩
  obtain ⟨l⟩ := (listing_iff _).mp (finite_support ad d h).1
  have allRows := ((event_iff ad d h l).mp full).1
  refine ⟨finite_essentials ad d h,supports ad d h,fun i hi => ?_⟩
  apply (row_test a H i (essentials_sub I a H _ hi)).mpr
  exact fair_mono allRows (fun _ incidence => incidence i hi)

/-- A missed jump event localizes at an essential index of the same I, a,
H and b. Each of the two fair sections is realized in the same model. -/
theorem obstruction_at_row {i : N M} (s : suspects I a H b i) :
    ∃ x u : Real M, Obstruction (frozen I a H i x) b (join (param a i) u) := by
  obtain ⟨x,t⟩ := fair_nonempty s
  obtain ⟨u,r⟩ := fair_nonempty t
  exact ⟨x,u,r⟩

theorem missing_event_row (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (bad : ¬M.mem (fullEvent I a H b) (coins M I a)) :
    ∃ i : N M, M.mem i.v (essentials I a H) ∧ suspects I a H b i ∧
      ∃ x u : Real M, Obstruction (frozen I a H i x) b (join (param a i) u) := by
  have absent : ¬ ∀ i : N M, M.mem i.v (essentials I a H) →
      M.mem (rowEvent I H i) (coins M I a) :=
    fun r => bad ((event_iff_support ad d h).mpr
      ⟨finite_essentials ad d h,supports ad d h,r⟩)
  obtain ⟨i,w⟩ := not_forall.mp absent
  obtain ⟨hi,v⟩ := not_imp.mp w
  have s : suspects I a H b i := byContradiction fun e => v ((row_iff ad d h i hi).mpr e)
  exact ⟨i,hi,s,obstruction_at_row s⟩

theorem failure_witness (f : Failure M) :
    ∃ K : M.obj, ∃ b c : Real M, Obstruction K b c := by
  obtain ⟨I,a,H,b,_,_,i,_,s⟩ := f
  obtain ⟨x,u,e⟩ := obstruction_at_row s
  exact ⟨frozen I a H i x,b,join (param a i) u,e⟩

theorem printed_iff_needed (M : Model.{u}) : IU873.Printed M ↔ Needed872 M :=
  ⟨fun p ad I a d H b h => (event_iff_support ad d h).mp (p ad I a d H b h).2,
    receiver_873 M⟩

theorem missing_jump_iff (M : Model.{u}) :
    ¬IU873.Printed M ↔ AD M ∧ Failure M := by
  refine ⟨failure_of_missing_jump M,?_⟩
  exact fun e p => (remaining M).mp ((printed_iff_needed M).mp p) e.1 e.2

end IU873Client

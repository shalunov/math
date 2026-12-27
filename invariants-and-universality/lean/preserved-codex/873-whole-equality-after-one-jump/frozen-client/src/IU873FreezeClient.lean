import IU873ExactCore
import IU881Obstacle

/-! §8.7.3 consumes the public §8.8.1 failure code. The base and degree
map in the missed-base witness are precisely those of the frozen row. -/
open IU16410 IU823FO IU881 IU873 IU873Support
open IU881.Freeze (obs diffuse forgets missedBase failureCode code_from_base)
noncomputable section
namespace IU873Client
universe u
variable {M : Model.{u}} {K I a H : M.obj} {b c : Real M}

theorem observation_eq (K : M.obj) (c t : Real M) :
    obs K c t = draw K c t := rfl

theorem diffuse_of_avoidance (h : Atomless K c) : diffuse K c := by
  intro w fixed
  obtain ⟨t,avoid,constant⟩ := IU873.fair_nonempty (IU873.fair_both (h w) fixed)
  exact avoid constant

/-- An actual representative on the good set converts the existential
comparison of public degrees to the very comparison forbidden there. -/
theorem forgets_of_obstruction (h : Obstruction K b c) : forgets K c := by
  obtain ⟨_,_,_,G,C,E,graph,small,good,_⟩ := h
  unfold forgets
  apply IU873.small_fair small
  intro t outside le
  obtain ⟨y,hy⟩ := graph.2.1 t
  have ready := good t outside y hy
  rw [observation_eq,← ready.1] at le
  exact ready.2.2.1 ((IU881.below_deg c y).mp le)

theorem frozen_witness (h : Obstruction K b c) :
    Maps M (degrees M) (degrees M) K ∧ diffuse K c ∧ forgets K c :=
  ⟨h.1,diffuse_of_avoidance h.2.1,forgets_of_obstruction h⟩

theorem failure_to_missedBase (f : Failure M) : missedBase M := by
  obtain ⟨K,b,c,h⟩ := failure_witness f
  exact ⟨c,K,frozen_witness h⟩

theorem failure_to_failureCode (ad : AD M) (f : Failure M) : failureCode M :=
  code_from_base ad (failure_to_missedBase f)

/-- The local contrapositive also keeps the original map, essential row,
frozen array and added random half visible before coding. -/
theorem code_of_missing_event (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (bad : ¬M.mem (fullEvent I a H b) (coins M I a)) :
    (∃ (i : N M) (x u : Real M), M.mem i.v (essentials I a H) ∧
      diffuse (frozen I a H i x) (join (param a i) u) ∧
      forgets (frozen I a H i x) (join (param a i) u)) ∧ failureCode M := by
  obtain ⟨i,hi,_,x,u,o⟩ := missing_event_row ad d h bad
  have r := frozen_witness o
  exact ⟨⟨i,x,u,hi,r.2⟩,code_from_base ad ⟨_,_,r⟩⟩

theorem code_of_missing_jump (M : Model.{u}) (bad : ¬IU873.Printed M) :
    AD M ∧ failureCode M := by
  obtain ⟨ad,f⟩ := failure_of_missing_jump M bad
  exact ⟨ad,failure_to_failureCode ad f⟩

theorem needed872_of_no_failureCode (M : Model.{u}) (exclude : AD M → ¬failureCode M) :
    Needed872 M :=
  (remaining M).mpr (fun ad f => exclude ad (failure_to_failureCode ad f))

/-- Conditional client. The public failure-code exclusion remains an argument. -/
theorem printed_equality_after_one_jump_of_no_failureCode (M : Model.{u})
    (exclude : AD M → ¬failureCode M) : IU873.Printed M :=
  receiver_873 M (needed872_of_no_failureCode M exclude)

end IU873Client

import FirstJump.AD
import FirstJump.Internal.Estimates
import FirstJump.ShiftedReceiver
import FirstJump.ModelStatement
import FirstJump.GenericBridge

open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Prescribed.Internal (StrictInterval DenseOpens OneGeneric)
open FirstJump.GenericBridge (Counted)
noncomputable section
namespace FirstJump.Internal
universe u
variable {M : Model.{u}} {F : Real M → M.obj}

/-- Theorem 1, (iv) implies (i). Fix the actual selection first,
then use the quantitative cuts for this single family. -/
theorem tested_jump (ad : AD M) (dc : DC M) (map : DegreeMap F)
    (dom : OnCone (Above F)) (t : Cofinal (Tested F)) : OnCone (AboveJump F) := by
  obtain ⟨_,_,_,_,_,_,_,sel,use⟩ := ShiftedReceiver.from_tests ad dc map dom t
  obtain ⟨G,d,o,l,e,s⟩ := Estimates.for_receiver ad sel
  exact use G d o l e s

/-- Theorem 1 in an arbitrary model of the monograph. -/
theorem first_jump : FirstJump.Internal.ADTheorem.{u} := by
  intro M a d F f l
  obtain ⟨ab,bc,ce⟩ := MinimumReceiver.forward l
  have ea := tested_jump a d f l
  exact ⟨⟨ab,fun b => ea (ce (bc b))⟩,⟨bc,fun c => ab (ea (ce c))⟩,
    ⟨ce,fun e => bc (ab (ea e))⟩⟩

theorem interval : FirstJump.Internal.ADInterval.{u} := by
  intro M a d F f p
  rcases interval_cases a d f p with h|h
  · exact Or.inl h
  have lower := (StatementAudit.interval_exact (F:=F)).mp p
  exact Or.inr (upper_eq p ((first_jump M a d F f lower.1).1.mpr (cone_cofinal h)))

theorem strict_interval (a : AD M) (d : DC M) (f : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun x => F x = degree (jump x)) :=
  Prescribed.Internal.jump_cone interval a d f h

theorem prescribed (a : AD M) (d : DC M) (f : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y → ∀ g, DenseOpens (jump y) g →
      OneGeneric b g ∧ TLe (jump (join b g)) (join (jump b) g) ∧
      TLe (join (jump b) g) (join y g) ∧
      (∀ v, F (join b g) = degree v → ∀ r, MartinLof (join b g) r →
        TLe r v → Counted b y g r) ∧
      ∃ r, MartinLof (join b g) r ∧ (∀ v, F (join b g) = degree v → TLe r v) ∧
        Counted b y g r) :=
  GenericBridge.prescribed interval a d f h

theorem audited : StatementAudit.TheoremOne.{u} :=
  ModelStatement.comparison.mp first_jump

theorem audited_interval : StatementAudit.Corollary.{u} :=
  ModelStatement.corollary.mp interval

theorem graph (M : Model.{u}) (ad : AD M) (dc : DC M) (H : M.obj)
    (h : MapsDegrees M H) (l : OnCone (Above (pull M H))) :
    Criteria (pull M H) :=
  first_jump M ad dc _ (pull_degree h) l

theorem graph_interval (M : Model.{u}) (ad : AD M) (dc : DC M) (H : M.obj)
    (h : MapsDegrees M H) (l : OnCone (Interval (pull M H))) :
    IntervalConclusion (pull M H) :=
  interval M ad dc _ (pull_degree h) l

end FirstJump.Internal

import Predecessor.ModelUpper
import Predecessor.ModelExceptions

/-! Theorem 1.1 in an arbitrary model of the monograph's ZF interface.
AD suffices for the fair-cover conclusions. DC permits coding the null
exception by one test. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


theorem theorem_one (ad : AD M) (A : Real M) : Printed A := by
  apply (localization_iff ad A).mpr
  rintro ⟨G,e,w,g,p⟩
  exact no_failure ad g p

theorem recover (ad : AD M) (A G : Real M) (g : OneGeneric A G) :
    AE (fun r => ∀ V Z, TLe V (join (join A G) r) → TLe Z (join (join A G) r) →
      MartinLof (join A V) Z → TLe G (join (join A V) Z) → TLe G (join A V)) :=
  (theorem_one ad A).1 G g

theorem prescribed (ad : AD M) (A G : Real M) (g : OneGeneric A G) :
    AE (fun r => Recovers A G r ∧
      Least (M:=M) (degree A) (degree (join (join A G) r)) (degree (join A G))) :=
  simultaneous_least ((theorem_one ad A).1 G g)

theorem least (ad : AD M) (A : Real M) :
    ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G →
      AE (fun r => Least (M:=M) (degree A) (degree (join (join A G) r)) (degree (join A G))) :=
  (theorem_one ad A).2

theorem degree_reader (ad : AD M) (A G : Real M) (g : OneGeneric A G) :
    AE (fun r => reader (M:=M) (degree A) (degree (join (join A G) r)) = degree (join A G)) :=
  (prescribed ad A G g).mono fun _ h => reader_exact h.2

theorem simultaneous_code (ad : AD M) (dc : DC M) (A G : Real M) (g : OneGeneric A G) :
    ∃ B : Real M, Budget B ∧ ∀ r, ¬ AllOpen B r →
      Recovers A G r ∧ Least (M:=M) (degree A) (degree (input A G r)) (degree (join A G)) := by
  obtain ⟨B,u,h⟩ := (code_iff dc A G).mp ((theorem_one ad A).1 G g)
  exact ⟨B,u,fun r l => byContradiction fun t => l (h r t)⟩

theorem null_set (ad : AD M) (A G : Real M) (g : OneGeneric A G) :
    ∃ E : M.obj, M.sub E (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v E ↔ ¬Outcome A G r) ∧ FairNull M E :=
  (exceptional_iff A G).mp ((theorem_one ad A).1 G g)

theorem theorem_one_ad_dc (M : Model.{u}) (ad : AD M) (dc : DC M) (A : Real M) :
    Printed A ∧ ∀ G, OneGeneric A G → ∃ c : Real M, ∀ x, TLe c x →
      ∀ r, MartinLof x r → Outcome A G r :=
  ⟨theorem_one ad A,(printed_oracle_iff dc A).mp (theorem_one ad A)⟩

end LeastPred.Internal

import Predecessor.ModelEndpoint
import FirstJump.Minima.Internal.Null
import YuFixedNull

/-! A single internal exceptional set for all forward and reverse
programs, all outputs, and the degree conclusion. -/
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


def Outcome (A G R : Real M) :=
  Recovers A G R ∧ Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G))

theorem recoversD (A G : Real M) : Region M (Recovers A G) := by
  intro Γ C X x
  have t : D C (fun s => ∀ i, ¬failure A G i (X s)) := by
    apply D.allN
    exact (failureD A G (Num.norm (V.last C)) x.up).neg
  exact t.congr fun _ => recovers_iff.symm

theorem outcomeD (A G : Real M) : Region M (Outcome A G) := by
  intro Γ C X x
  let a : RV C _ := RV.const A
  let y := a.join (RV.const G)
  exact (recoversD A G x).and (leastD (V.degree a) (V.degree (y.join x)) (V.degree y))

def ExceptionalSet (A G : Real M) (E : M.obj) :=
  M.sub E (M.power M.omega) ∧ (∀ r : Real M, M.mem r.v E ↔ ¬Outcome A G r) ∧ FairNull M E

theorem exceptional_iff (A G : Real M) :
    AE (Recovers A G) ↔ ∃ E, ExceptionalSet A G E := by
  have h := FirstJump.Minima.Internal.null_iff (P:=fun r => ¬Outcome A G r)
    (fun x => (outcomeD A G x).neg)
  exact ⟨fun t => h.mp (simultaneous_least t),fun t =>
    (show AE (Outcome A G) from h.mpr t).mono fun _ z => z.1⟩

theorem code_iff (dc : DC M) (A G : Real M) :
    AE (Recovers A G) ↔
      ∃ B : Real M, Budget B ∧ ∀ r, ¬Outcome A G r → AllOpen B r := by
  constructor
  · intro h
    obtain ⟨E,_,u,v⟩ := (exceptional_iff A G).mp h
    obtain ⟨B,b,t⟩ := pack_null dc v
    exact ⟨B,b,fun r p => t r ((u r).mpr p)⟩
  rintro ⟨B,b,t⟩ k
  refine ⟨B,(bound_iff _ _).mpr ?_,fun x h => t x (fun z => h z.1) k⟩
  intro n
  have h := b k n
  rw [stretch_s] at h
  exact ll (leP _ _) h

theorem oracle_iff (dc : DC M) (A G : Real M) :
    AE (Recovers A G) ↔
      ∃ c : Real M, ∀ x, TLe c x → ∀ r, MartinLof x r → Outcome A G r := by
  constructor
  · intro h
    obtain ⟨E,_,u,v⟩ := (exceptional_iff A G).mp h
    obtain ⟨c,t⟩ := fixed_null dc v
    exact ⟨c,fun x l r p => byContradiction fun f => t x l r p ((u r).mpr f)⟩
  rintro ⟨c,h⟩
  exact (random_ae c).mono fun _ p => (h c (TLe.refl _) _ p).1

theorem printed_oracle_iff (dc : DC M) (A : Real M) :
    Printed A ↔ ∀ G, OneGeneric A G → ∃ c : Real M, ∀ x, TLe c x →
      ∀ r, MartinLof x r → Outcome A G r := by
  refine ⟨fun h G g => (oracle_iff dc A G).mp (h.1 G g),?_⟩
  intro t
  have f := fun G g => (oracle_iff dc A G).mpr (t G g)
  obtain ⟨B,u,v⟩ := generic_residual A
  exact ⟨f,B,u,fun G g => (simultaneous_least (f G (v G g))).mono fun _ z => z.2⟩

end LeastPred.Internal

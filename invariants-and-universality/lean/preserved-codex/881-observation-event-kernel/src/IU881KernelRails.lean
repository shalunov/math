import IU881KernelGraph
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

variable {W : Real M → M.obj}

/-- This form has only internal quantifiers. It is also the form used
for the induction on the length of a partial sum below. -/
def allRailCodes (M : Model.{u}) (W : Real M → M.obj) :=
  ∀ i : N M, M.mem (tapeSet M (fun z => cutHas (W z) (qRead M i.v))) (ActualBorel M)

theorem rail_codes (c : CutRails M W) : allRailCodes M W := fun _ => c.test _

theorem rails_from_codes
    (v : ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y → V A (fun t => W (y t)))
    (u : ∀ y, M.mem (W y) (NumberCuts M)) (h : allRailCodes M W) : CutRails M W := by
  refine ⟨v,u,fun q => ?_⟩
  have l := h (cp q.num q.den)
  change M.mem (tapeSet M (fun z => cutHas (W z) (qRead M (qCode q)))) (ActualBorel M) at l
  rwa [qRead_code] at l

def eventValue (E : M.obj) (z : Real M) := read M (eventLaw d z) E

theorem eventValueV (e : V A f) (v : RV A y) :
    V A (fun t => eventValue d (f t) (y t)) := (eventLawV d v).rd e

theorem eventValue_cut (ad : AD M) (s : historySets d) (e : M.mem E (ActualBorel M)) (z : Real M) :
    M.mem (eventValue d E z) (NumberCuts M) := (event_probability d ad s z).1.2 _ e

theorem eventRailD (e : V A f) : D A (fun t => allRailCodes M (eventValue d (f t))) := by
  apply D.allN
  have i := Num.norm (V.last A)
  exact (vcut (V.const (IU882.C M)) ((qReadV i.v).up.mem
    (eventValueV d e.up.up (RV.view (V.last _))))).mem (V.const _)

def readableEvents := cut M (ActualBorel M) (fun E => allRailCodes M (eventValue d E))

theorem readable_spec (ad : AD M) (s : historySets d) (E : M.obj) :
    M.mem E (readableEvents d) ↔ M.mem E (ActualBorel M) ∧ CutRails M (eventValue d E) := by
  rw [readableEvents,mem_cut _ (eventRailD d (V.root M))]
  exact and_congr_right fun u =>
    ⟨rails_from_codes (fun v => eventValueV d (V.const E) v) (eventValue_cut d ad s u),rail_codes⟩

theorem cylinder_rails (s : historySets d) (n : N M) (x : Real M) :
    CutRails M (eventValue d (TapeCylinder M n x)) := by
  have j := d.m.1.1.2 _ (native_borel_cylinder n x)
  have c := CutRails.branch (test_mem (names_borel d)) (history_rails d (Cyl x n)) (fixedRails j)
  have e : eventValue d (TapeCylinder M n x) = fun z : Real M =>
      if M.mem z.v (kernelNames d) then historyQ d (Cyl x n) z else read M d.μ (TapeCylinder M n x) := by
    funext z
    split
    · rename_i u
      exact event_cylinder d s u n x
    rename_i u
    rw [eventValue,eventLaw,ite_eq_right u]
  rw [e]
  exact c

theorem empty_rails (ad : AD M) (s : historySets d) : CutRails M (eventValue d M.empty) := by
  rw [show eventValue d M.empty = fun _ => M.empty from funext fun z => (event_probability d ad s z).2.1]
  exact fixedRails (numerical_zero _)

end IU881.Freeze

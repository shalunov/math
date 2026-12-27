import IU881CarryHistory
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
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def lineHistory (a w b h : N M) (E : M.obj) :=
  marked M h (linePull a w b (obsPull M d.G d.B E))

def linePrediction (a w b k j : N M) (z : Real M) :=
  realised d k (lineSymbol a w b k z j) (lineTranslate a w b z)

theorem line_history_mem (a w b h : N M) (E : M.obj) (z : Real M) :
    M.mem z.v (lineHistory d a w b h E) ↔
      InCyl z h ∧ M.mem (observes d (lineTranslate a w b z)).v E := by
  rw [lineHistory,marked,tapeMeet_spec,inputCell_spec,line_pull_mem,pull_mem,view_eq,view_eq,
    and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),
    and_iff_right (show M.mem (lineTranslate a w b z).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _))]
  rfl

theorem line_history_borel (a h : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) (e : M.mem E (ActualBorel M)) :
    M.mem (lineHistory d a w b h E) (ActualBorel M) :=
  marked_borel h (line_pull_law d.m a s t (pull_borel d.e e)).1

theorem line_history_pull (a h l : N M) (s : 0 < w) (t : b = 0 ∨ b = 1)
    (e : M.mem E (ActualBorel M)) (v : ∀ z, InCyl z h ↔ InCyl (lineTranslate a w b z) l) :
    lineHistory d a w b h E = linePull a w b (historyEvent d l E) := by
  symm
  apply event_congr (P:=fun z => M.mem (lineTranslate a w b z).v (historyEvent d l E))
    (fun v => (translateV _ _ _ v).v.mem (V.const _)) (line_history_borel d a h s t e)
  intro z
  rw [history_mem,line_history_mem,v]

theorem line_unit (a k j : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    UnitRail M (linePrediction d a w b k j) := by
  have g (l : N M) := translate_rails d.m a s t (realised_rails d k l)
  refine ⟨?_,fun _ => next_bound d _ _ _⟩
  have e : linePrediction d a w b k j = fun z =>
      if carryAt a w b k z then realised d k (toggleBit j) (lineTranslate a w b z)
      else realised d k j (lineTranslate a w b z) := by
    funext z
    unfold linePrediction lineSymbol
    split <;> rfl
  rw [e]
  exact CutRails.branch (carry_test a w b k) (g _) (g _)

theorem line_prediction_test (ad : AD M) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1)
    {h j : N M} (r : Level k h) (u : j = 0 ∨ j = 1) (e : M.mem E (ActualBorel M)) :
    railIntegral (linePrediction d a w b k j) d.μ (lineHistory d a w b h E) =
      read M d.μ (lineHistory d a w b (extend h j) E) := by
  obtain ⟨x,rfl⟩ := r
  let y := lineTranslate a w b x
  let c := lineSymbol a w b k x j
  have p : Level k (Cyl y k) := ⟨y,rfl⟩
  have g := symbol_valid a w b k x u
  have v : UnitRail M (fun z => realised d k c (lineTranslate a w b z)) :=
    ⟨translate_rails d.m a s t (realised_rails d k c),fun _ => next_bound d _ _ _⟩
  have l := line_history_borel d a (Cyl x k) s t e
  have f := history_borel d (Cyl y k) e
  have o := history_borel d (extend (Cyl y k) c) e
  have eq := rail_local_eq (line_unit d a k j s t) v (fair_law d.m) l (by
    intro z hz
    have q : TapePrefix M k x z := agreeCyl ((line_history_mem d _ _ _ _ _ z).mp hz).1
    unfold linePrediction c lineSymbol
    rw [carry_prefix a b s q])
  rw [eq,line_history_pull d a _ _ s t e (line_word a b s t k x),
    translate_integral d.m a s t (realised_rails d k c) f,
    (actual_history_integral d (data_readback d ad) p g e).2.2.2,
    line_history_pull d a _ _ s t e (fun z => line_child a b s t k x z u),
    (line_pull_law d.m a s t o).2]
  rfl

end IU881.Freeze

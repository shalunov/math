import IU881KernelPartial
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

def partialTest (F : M.obj) (q : QPos M) (n : N M) (z : Real M) := cutHas (eventPartial d F n z) q

def partialRoster (F : M.obj) (q : QPos M) := tapeRoster M (partialTest d F q)

theorem partial_sequence (F : M.obj) (q : QPos M) : tapeSequence M (partialTest d F q) :=
  fun i v => (V.const _).mem (eventPartialV d F i v)

theorem union_test (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (h : DisjointRoster M F) (q : QPos M) (z : Real M) :
    cutHas (eventValue d (RosterUnion M F) z) q ↔ ∃ n, partialTest d F q n z := by
  rw [cutHas,eventValue,(event_probability d ad s z).2.2.2 _ (readable_roster d ad s u) h]
  exact countableCutSum_has _ _

theorem union_roster (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (h : DisjointRoster M F) (q : QPos M) :
    Maps M M.omega (ActualBorel M) (partialRoster d F q) ∧
    (∀ n : N M, read M (partialRoster d F q) n.v = tapeSet M (partialTest d F q n)) ∧
    Increasing M (partialRoster d F q) ∧
    tapeSet M (fun z => cutHas (eventValue d (RosterUnion M F) z) q) =
      RosterUnion M (partialRoster d F q) := by
  have v : tapeSequence M (partialTest d F q) := partial_sequence d F q
  obtain ⟨a,b,g⟩ := tape_roster v (fun i => (partial_rails d ad s u i).test q)
  refine ⟨a,b,?_,?_⟩
  · intro i j l
    unfold partialRoster
    rw [b,b]
    intro t
    have ri : Region M (partialTest d F q i) := fun z => v (Num.const _) z
    have rj : Region M (partialTest d F q j) := fun z => v (Num.const _) z
    rw [tapeSet_mem ri,tapeSet_mem rj]
    intro w
    have inc := partial_increasing d ad s u (view M t) i j l
    rw [sumBank_read,sumBank_read] at inc
    exact ⟨w.1,inc _ w.2⟩
  rw [show (fun z => cutHas (eventValue d (RosterUnion M F) z) q) =
    (fun z => ∃ n, partialTest d F q n z) from funext fun z => propext (union_test d ad s u h q z)]
  exact g

theorem readable_union (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (h : DisjointRoster M F) : M.mem (RosterUnion M F) (readableEvents d) := by
  have b := (actualBorel_sigma M).2.2.2 _ (readable_roster d ad s u)
  refine (readable_spec d ad s _).mpr ⟨b,fun z => eventValueV d (V.const _) z,
    eventValue_cut d ad s b,fun q => ?_⟩
  obtain ⟨a,_,_,e⟩ := union_roster d ad s u h q
  rw [e]
  exact (actualBorel_sigma M).2.2.2 _ a

end IU881.Freeze

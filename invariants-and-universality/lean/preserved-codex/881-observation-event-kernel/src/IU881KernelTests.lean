import IU881KernelSigma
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

/-- A single internal table of all rational tests, indexed first by an
actual raw Borel event and then by the code of a positive rational. -/
def kernelTest (E : M.obj) (q : QPos M) :=
  tapeSet M (fun z => cutHas (read M (read M (kernelGraph d) z.v) E) q)

def kernelRow (E : M.obj) := wordGraph M (fun i => kernelTest d E (qRead M i.v))

def kernelTable := graphOn M (ActualBorel M) (kernelRow d)

theorem kernelTestV (u : V A f) (v : V A g) :
    V A (fun t => kernelTest d (f t) (qRead M (g t))) :=
  vcut (V.const _) ((qReadV v).up.mem (((V.const (kernelGraph d)).rd (RV.view (V.last A)).v).rd u.up))

theorem kernelRowV (u : V A f) : V A (fun t => kernelRow d (f t)) :=
  vgraph (V.const _) (kernelTestV d u.up (Num.norm (V.last _)).v)

theorem kernel_row (ad : AD M) (s : historySets d) (e : M.mem E (ActualBorel M)) :
    wordTable M (ActualBorel M) (fun i => kernelTest d E (qRead M i.v)) :=
  word_table (kernelTestV d (V.const E) (Num.norm (V.root M)).v)
    (fun _ => (kernel_event_rails d ad s e).test _)

theorem kernel_table (ad : AD M) (s : historySets d) :
    Maps M (ActualBorel M) (MapSpace M M.omega (ActualBorel M)) (kernelTable d) ∧
    ∀ E, M.mem E (ActualBorel M) → ∀ q : QPos M,
      read M (read M (kernelTable d) E) (qCode q) = kernelTest d E q := by
  have v := kernelRowV d (V.root M)
  refine ⟨maps_graph v (fun _ e => (mapSpace_spec _ _ _).mpr (kernel_row d ad s e).1),fun E e q => ?_⟩
  rw [kernelTable,rd_graph v e]
  have r := (kernel_row d ad s e).2 (cp q.num q.den)
  change read M (kernelRow d E) (qCode q) = kernelTest d E (qRead M (qCode q)) at r
  rwa [qRead_code] at r

theorem kernel_test_mem (ad : AD M) (s : historySets d) (e : M.mem E (ActualBorel M))
    (q : QPos M) (z : Real M) :
    M.mem z.v (read M (read M (kernelTable d) E) (qCode q)) ↔
      cutHas (read M (read M (kernelGraph d) z.v) E) q := by
  rw [(kernel_table d ad s).2 E e q]
  exact tapeSet_real ((kernel_event_rails d ad s e).has q).code z

end IU881.Freeze

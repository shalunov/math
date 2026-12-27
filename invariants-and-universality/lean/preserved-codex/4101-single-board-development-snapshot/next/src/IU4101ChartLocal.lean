import IU4101ChartFlags
open IU4101RawNameCircuit
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}

def token (s : Setting M) (q : N M) := cp (rankIndex s.P s.z) (cp (S q) 0)

theorem token_read (hd : M.mem d s.P.X) (q : N M) :
    query s.P (columns s h) (diagonal s) d (token s q) ↔ probe s h d q := by
  rw [probe_exact s h hd]
  simp only [token,lo_cp,hi_cp,(rank_index_actual s.za).2,flag,sn,pred_s,
    true_or,false_or,iff_true,true_and]

theorem holds_single (P : M.obj → N M → Prop) (d : M.obj) (j : N M) :
    ListHolds P d (single j) ↔ P d j := by
  constructor
  · intro f
    simpa only [single_read] using f 0 (by rw [single_len]; exact next 0)
  intro f k less
  rw [single_len] at less
  rcases ltS.mp less with rfl|l
  · rwa [single_read]
  · exact (lt0 _ l).elim

theorem holds_top (P : M.obj → N M → Prop) (d : M.obj) : ListHolds P d (topWord M) := by
  intro k kh
  rw [topWord,lo_tab] at kh
  exact (lt0 _ kh).elim

theorem stable (hd : M.mem d s.P.X) (j : N M) :
    ∃ w, Seen s.P s.R (columns s h) (diagonal s) d w ∧
      ∀ x, M.mem x s.P.X → Seen s.P s.R (columns s h) (diagonal s) x w →
        (probe s h d j ↔ probe s h x j) := by
  have top := (top_word_rows s.P s.basis d).mpr hd
  let u := single (token s j)
  by_cases p : probe s h d j
  · refine ⟨cp (topWord M) (cp u (topWord M)),?_,?_⟩
    · simp only [Seen,lo_cp,hi_cp]
      exact ⟨top,(holds_single _ _ _).mpr ((token_read s h hd j).mpr p),holds_top _ _⟩
    intro x hx seen
    simp only [Seen,lo_cp,hi_cp] at seen
    exact iff_of_true p ((token_read s h hx j).mp ((holds_single _ _ _).mp seen.2.1))
  refine ⟨cp (topWord M) (cp (topWord M) u),?_,?_⟩
  · simp only [Seen,lo_cp,hi_cp]
    exact ⟨top,holds_top _ _,(holds_single _ _ _).mpr (mt (token_read s h hd j).mp p)⟩
  intro x hx seen
  simp only [Seen,lo_cp,hi_cp] at seen
  exact iff_of_false p (mt (token_read s h hx j).mpr ((holds_single _ _ _).mp seen.2.2))

theorem settled : ¬ Unsettled (pane s h) := by
  rintro ⟨d,hd,j,ar,bad⟩
  obtain ⟨w,seen,agree⟩ := stable s h hd j
  apply bad
  refine ⟨w,seen,fun t ht st => ?_⟩
  have p := agree t ht st
  exact ⟨fun e => (p.mp ⟨ar,e⟩).2,fun e => (p.mpr ⟨ar,e⟩).2⟩

/-- Original carrier, Core, guard order, source map, target basis and
tree action, with additional Boolean columns for the input tests. -/
theorem chart_local (act : Actual s h D₀) : Local (pane s h) :=
  local_of_leaves (pane s h) s.basis act.graph
    (control_of_numerical (pane s h) s.basis act.graph (settled s h))
    (IU4101Lock.physical s h act)

end IU4101Chart

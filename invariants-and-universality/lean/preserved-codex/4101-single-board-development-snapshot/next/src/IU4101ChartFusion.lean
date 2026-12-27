import IU4101ChartLocal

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

theorem flag_presented (p : Presented s.R s.P.X (probe s h)) :
    Presented s.R s.P.X (flag s h) :=
  (Presented.static s.P s.basis (B:=fun i => i = 0) (fun i => i.eq (Num.const 0))).or
    (p.pull (f:=pred) (fun i => i.pred))

theorem chart_presented (p : Presented s.R s.P.X (probe s h)) :
    Presented s.R s.P.X (Seen s.P s.R (columns s h) (diagonal s)) := by
  have x := (flag_presented s h p).pull (f:=fun i => lo (hi i)) (fun i => i.hi.lo)
  have y := (flag_presented s h p).pull (f:=fun i => hi (hi i)) (fun i => i.hi.hi)
  have ar := Presented.static s.P s.basis (B:=fun i => active s.P (lo i)) (fun i => active_code s.P i.lo)
  have q : Presented s.R s.P.X (query s.P (columns s h) (diagonal s)) := by
    refine (ar.and ((x.neg.or y).and (y.neg.or x))).congr (fun d hd i => ?_)
    rw [probe_exact s h hd]
    exact and_congr Iff.rfl (by by_cases a : flag s h d (lo (hi i)) <;> simp [a])
  exact ((row_presented s.P.X s.R).pull (f:=lo) (fun i => i.lo)).and
    (((list_presented q).pull (f:=fun i => lo (hi i)) (fun i => i.hi.lo)).and
      ((list_presented q.neg).pull (f:=fun i => hi (hi i)) (fun i => i.hi.hi)))

/-- The new observation columns control the schedule only. Evaluate
equivalence using the original diagram and tower of the setting. -/
theorem landing (act : Actual s h D₀) (hd : M.mem d s.P.X) (fx : IU4102.val h.F d x) :
    ReadsAll (pane s h) d (point (pane s h) d) ∧ M.mem (point (pane s h) d) D₀ ∧
      IU4102.meet s.J s.P.a x (point (pane s h) d) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have loc := chart_local s h act
  obtain ⟨reindex,coherent⟩ := action_spec (pane s h) loc hd
  obtain ⟨r,gr,_,_,move,eq⟩ := diagram.reindex s.P.H s.P.hw s.trees.height s.trees.ladders s.tower reindex
  have hx := (IU4103.typed act.graph fx).2
  obtain ⟨v,img⟩ := IU4103.total gr hx
  have hv := (IU4103.typed gr img).2
  have moved := ((move _ _).mp img).2
  have all : ReadsAll (pane s h) d v := ⟨hv,fun j =>
    stable_atom (pane s h) loc hd fx hx s.trees j (.inl rfl) reindex (coherent (readAt j)) hv moved⟩
  have core := (act.bank.exact_core v hv).mpr (fun j =>
    core_window (pane s h) loc hd fx hx s.basis s.trees j reindex (coherent (coreAt j)) hv moved)
  rw [point_unique _ all]
  exact ⟨all,core,eq _ _ img⟩

def route := graphSet s.P.X (point (pane s h))

theorem route_exact (act : Actual s h D₀) :
    IU4102.graph (route s h) (IU4102.el s.P.X) (IU4102.el D₀) ∧
    ∀ u v, IU4102.val (route s h) u v ↔ M.mem u s.P.X ∧ v = point (pane s h) u :=
  built_graph s.P.X (point_code (pane s h) (V.root M)) (fun _ hd =>
    (landing s h act hd (legal_read_old act.graph hd)).2.1)

theorem route_compare (act : Actual s h D₀) (du : IU4102.val (route s h) d x)
    (tv : IU4102.val (route s h) t y) {cut : M.obj} (ca : IU4102.le cut s.P.a) :
    IU4102.meet s.J cut (prepared (bookOf s h) d) (prepared (bookOf s h) t) ↔
      IU4102.meet s.J cut x y := by
  obtain ⟨hd,rfl⟩ := ((route_exact s h act).2 _ _).mp du
  obtain ⟨ht,rfl⟩ := ((route_exact s h act).2 _ _).mp tv
  have u := (act.reads d _).mpr ⟨hd,rfl⟩
  have v := (act.reads t _).mpr ⟨ht,rfl⟩
  obtain ⟨hx,_,eq⟩ := landing s h act hd u
  obtain ⟨hy,_,eq'⟩ := landing s h act ht v
  exact compare_all (contextOf s h) (native_data s h act).1 ca
    (IU4103.typed act.graph u).2 (IU4103.typed act.graph v).2 hx.1 hy.1 eq eq'

end IU4101Chart

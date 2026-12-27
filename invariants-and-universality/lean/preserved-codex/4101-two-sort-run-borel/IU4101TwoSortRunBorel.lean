import IU4101CanonicalUpperBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel
open IU4101NumericBorelTrace IU4101TwoSortStageBorel IU4101CanonicalUpperBorel
open IU4101TwoSortFamily IU4101TwoSortRun IU4101CircuitExtension Classical
noncomputable section
namespace IU4101TwoSortRunBorel
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def StepIndex (n v w : N M) := cp (cp n v) w

/-- The already fixed canonical upper target is bound into the original
    transition predicate before the least search is evaluated. -/
theorem actual_transition (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x j =>
      let e' := withSource e x
      Transition e' (canonicalTarget e') (lo (lo j)) (hi (lo j)) (hi j)) := by
  let p (a : N M) := cp (lo (lo (lo a))) (hi a)
  let t (a : N M) := cp (lo (lo (lo a))) (cp (hi (lo (lo a))) (cp (hi (lo a)) (hi a)))
  have cc := (actual_canonical_target e basis za sa zv one).pull (f:=p) (fun d => d.lo.lo.lo.cp d.hi)
  have tr := (actual_transition_at e basis raw za sa zv one).pull (f:=t)
    (fun d => d.lo.lo.lo.cp (d.lo.lo.hi.cp (d.lo.hi.cp d.hi)))
  refine ((cc.and tr).exists_where (Rel:=fun a b => a = lo b) (fun a b => a.eq b.lo)).congr (fun x _ j => ?_)
  simp only [p,t,lo_cp,hi_cp]
  constructor
  · rintro ⟨a,eq,h0,step⟩
    subst j
    unfold Transition at step ⊢
    rw [← h0]
    exact step
  · intro step
    let b := canonicalTarget (withSource e x) (lo (lo j))
    refine ⟨cp j b,(lo_cp _ _).symm,?_⟩
    simpa only [lo_cp,hi_cp,b,Transition] using (And.intro (rfl : b = b) step)

theorem actual_least_initial (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q => hi q = leastInitial (withSource e x) (lo q)) := by
  refine (actual_choice e.P basis (actual_initial e basis raw za sa zv one)).congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  exact choice_iff (initial_family (withSource e x) (V.const x) (Num.const (lo q)) (Num.norm (V.root M))) (hi q)

theorem actual_least_step (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q =>
      let e' := withSource e x
      hi q = leastStage e' (canonicalTarget e') (lo (lo q)) (hi (lo q))) := by
  refine (actual_choice e.P basis (actual_transition e basis raw za sa zv one)).congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  let e' := withSource e x
  exact choice_iff (transition_code e' (FnV.fixed (canonical_inside e'))
    (Num.const (lo (lo q))) (Num.const (hi (lo q))) (Num.norm (V.root M))) (hi q)

theorem actual_run_value (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q =>
      let e' := withSource e x
      hi (hi q) = run e' (canonicalTarget e') (leastInitial e' (lo q)) (lo (hi q))) := by
  have i := actual_least_initial e basis raw za sa zv one
  have s := (actual_least_step e basis raw za sa zv one).pull (f:=fun q => cp (cp (lo (hi q)) (lo (hi (hi q)))) (hi (hi (hi q))))
    (fun d => (d.hi.lo.cp d.hi.hi.lo).cp d.hi.hi.hi)
  refine (trace_projection e.P basis i s).congr (fun x _ q => ?_)
  let e' := withSource e x
  let tar := canonicalTarget e'
  change _ ↔ hi (hi q) = iter (leastInitial e' (lo q)) (leastStage e' tar) (lo (hi q))
  apply trace_correct
  · exact fun a b => least_stage_code e' (FnV.fixed (canonical_inside e')) a b
  · intro j
    simp [e']
  · intro n a b
    simp [sequenceIndex,e',tar]

end IU4101TwoSortRunBorel

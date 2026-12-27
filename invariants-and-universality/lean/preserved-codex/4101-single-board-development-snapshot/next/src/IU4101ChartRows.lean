import IU4101ChartFusion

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

theorem signed_rows {f : M.obj → M.obj} (inside : ∀ d, M.mem d s.P.X → M.mem (f d) s.P.X)
    (atoms : Presented s.R s.P.X (fun d j => IU4102.row s.P.O j.v (f d))) :
    Presented s.R s.P.X (fun d j => IU4102.row s.R j.v (f d)) := by
  let index (q : N M) := pred (look (lo q) (hi q))
  let sign (q : N M) := hi (index q) = 0
  have pos := atoms.pull (f:=fun q => lo (index q)) (fun q => (q.lo.look q.hi).pred.lo)
  have yes := Presented.static s.P s.basis (B:=sign) (fun q => (q.lo.look q.hi).pred.hi.eq (Num.const 0))
  have lit := (yes.and pos).or (yes.neg.and pos.neg)
  have all := lit.all_where (Rel:=fun w p => lo p = w ∧ hi p < lo w ∧ look w (hi p) ≠ 0)
    (fun w p => (p.lo.eq w).and ((p.hi.lt w.lo).and ((w.look p.hi).eq (Num.const 0)).neg))
  refine all.congr (fun d hd w => ?_)
  have hx := inside d hd
  rw [s.basis.rows,and_iff_right hx]
  have test (p : N M) : ((sign p ∧ IU4102.row s.P.O (lo (index p)).v (f d)) ∨
      (¬ sign p ∧ ¬ IU4102.row s.P.O (lo (index p)).v (f d))) ↔
      IU4102.row s.signed (index p).v (f d) := by
    rw [s.basis.signed_rows,and_iff_right hx]
    unfold sign signed
    by_cases a : hi (index p) = 0 <;> simp only [a,true_and,not_true,false_and,or_false,ite_true,
      false_or,ite_false,not_false_eq_true]
  constructor
  · intro run k hk nz
    have h := (test (cp w k)).mp (run _ ⟨lo_cp _ _,by rwa [hi_cp],by rwa [hi_cp]⟩)
    simpa only [index,lo_cp,hi_cp] using h
  · rintro run p ⟨rfl,hk,nz⟩
    exact (test p).mpr (run _ hk nz)

theorem route_borel (act : Actual s h D₀) (p : Presented s.R s.P.X (probe s h)) :
    IU4101.Borel M.omega s.R s.R (route s h) := by
  have all (d : M.obj) (hd : M.mem d s.P.X) :=
    (landing s h act hd (legal_read_old act.graph hd)).1
  have reads := decided_presented (pane s h) s.basis (chart_presented s h p)
  exact IU4101SecondPrefixRange.Borel_of_presented
    (fun _ _ e => ((route_exact s h act).2 _ _).mp e)
    (signed_rows s (f:=point (pane s h)) (fun d hd => (all d hd).1)
      (reads.congr (fun d hd j => ((all d hd).2 j).symm)))

end IU4101Chart

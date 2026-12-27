import IU4101ChartIterations
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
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


def stride (s : Setting M) (d p : M.obj) (u j last : N M) :=
  pack s d (rungIndex s.P s.L u j) (asN M (read M p j.v))
    (if j = 0 then noParent M else parentFrom s.P last)

def walk (s : Setting M) (d p : M.obj) (u : N M) := iter 0 (stride s d p u)

theorem stride_num {D p : Γ → M.obj} {v j last : Γ → N M}
    (d : V A D) (e : V A p) (u : Num A v) (i : Num A j) (z : Num A last) :
    Num A (fun t => stride s (D t) (p t) (v t) (j t) (last t)) :=
  pack_num s d (rung_index_code s.P s.L u i) (Num.norm (e.rd i.v))
    (Num.cond (i.eq (Num.const 0)) (Num.const _) (parent_from_code s.P z))

theorem walk_num {D p : Γ → M.obj} {v j : Γ → N M}
    (d : V A D) (e : V A p) (u : Num A v) (i : Num A j) :
    Num A (fun t => walk s (D t) (p t) (v t) (j t)) :=
  Num.iter (s:=fun t a b => stride s (D t) (p t) (v t) a b) (Num.const 0) i
    (stride_num s d.up.up e.up.up u.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

def ObjectCode (p : N M → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {q : Γ → N M}, Num A q → V A (fun z => p (q z))

theorem walk_graph {p : N M → M.obj} {u n : N M → N M} (dp : ObjectCode p)
    (du : MapCode u) (dn : MapCode n) :
    Fun s (fun d q => walk s d (p q) (u q) (n q)) := by
  let step := fun d q => stride s d (p (lo q)) (u (lo q)) (lo (hi q)) (hi (hi q))
  have ds : Internal step := fun d q => stride_num s d (dp q.lo) (du q.lo) q.hi.lo q.hi.hi
  have sg : Fun s step := pack_graph
    (static s.P s.basis (f:=fun q => rungIndex s.P s.L (u (lo q)) (lo (hi q)))
      (fun q => rung_index_code s.P s.L (du q.lo) q.hi.lo))
    (static s.P s.basis (f:=fun q => asN M (read M (p (lo q)) (lo (hi q)).v))
      (fun q => Num.norm ((dp q.lo).rd q.hi.lo.v)))
    (static s.P s.basis (f:=fun q => if lo (hi q) = 0 then noParent M else parentFrom s.P (hi (hi q)))
      (fun q => Num.cond (q.hi.lo.eq (Num.const 0)) (Num.const _) (parent_from_code s.P q.hi.hi)))
  have it := graph_iter s.P s.basis (b:=fun _ => 0) (fun _ => Num.const 0) dn ds sg
  refine Presented.congr it (fun d _ q => ?_)
  have e : traceStep step d (lo q) = stride s d (p (lo q)) (u (lo q)) := by
    funext i w
    simp only [traceStep,step,lo_cp,hi_cp]
  rw [IU4101FiniteRenderBorel.run,e]
  rfl

theorem walk_exact (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (d p : M.obj) (n : N M) :
    walk s d p r n = along s.P s.L s.B s.C s.E d p r n := by
  let Q j := walk s d p r j = along s.P s.L s.B s.C s.E d p r j
  have dc : D (base M) (fun j => Q (asN M j)) :=
    (walk_num s (V.const d) (V.const p) (Num.const r) (Num.norm (V.root M))).eq
      (along_code s.P s.L s.B s.C s.E (V.const d) (V.const p) (Num.const r) (Num.norm (V.root M)))
  have e : Step (stride s d p r) := fun i z => stride_num s (V.const d) (V.const p) (Num.const r) i z
  apply D.ind (r:=Q) dc _ _ n
  · unfold Q
    rw [walk,along,iter_zero 0 e,iter_zero _ (fun i z =>
      along_step_code s.P s.L s.B s.C s.E (V.const d) (V.const p) (Num.const r) i z)]
  intro j ih
  have hr : Ready s (rungIndex s.P s.L r j) :=
    ⟨(rung_predecessor s.trees s.zero s.allocation ar li j).1,(IU4101Lock.rung_info s ar li j).1⟩
  unfold Q walk at ih ⊢
  rw [iter_succ 0 e,ih,along_succ,stride,alongStep,pack_exact hr]

end IU4101Chart

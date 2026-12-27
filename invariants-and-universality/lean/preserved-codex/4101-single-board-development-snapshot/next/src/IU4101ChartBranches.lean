import IU4101ChartFresh
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101MarkerOwnership IU4101LimitActualDigits IU4101ParentWordLift IU4101LimitAlphabet IU4101LimitMessages IU4101LimitFreeBranch IU4101LimitSlotBorel
open IU4101CanonicalLimitPacket IU4101CanonicalLimitRoster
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


theorem test_branch (hr : Lim s r) (hd : M.mem d s.P.X) (a j m : N M) :
    read M (branchAt s.P s.L s.W s.B s.C s.E d r a) j.v = m.v ↔
      (j < lo (lo a) ∧ look (lo a) j = m) ∨ (¬ j < lo (lo a) ∧ compare s d r a j m) := by
  obtain ⟨typed,early,late,_⟩ := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation hr.1 hr.2 (lo a) (lo (hi a)) (hi (hi a))
  unfold branchAt
  by_cases lt : j < lo (lo a)
  · rw [early j lt,and_iff_right lt,or_iff_left (fun e => e.1 lt)]
    exact ⟨N.ext,congrArg N.v⟩
  rw [or_iff_right (fun e => lt e.1),and_iff_right lt]
  have u : Ready s (rungIndex s.P s.L r j) :=
    ⟨(rung_predecessor s.trees s.zero s.allocation hr.1 hr.2 j).1,(IU4101Lock.rung_info s hr.1 hr.2 j).1⟩
  dsimp only [compare]
  rw [and_iff_right u,specify_exact s hr hd,code,ite_eq_left u]
  have e := late j
  dsimp only [limitLine] at e
  rw [(extend_line_spec _ _ _ _ _ _ _ _ _ _ _ _ _).2 j,line,ite_eq_right lt] at e
  rw [← e]
  constructor
  · intro w
    rw [w,asN_v]
    rfl
  intro w
  have y := ranked_record_inj (i:=m) w
  exact (num_back (IU4103.typed typed (legal_read_old typed j.ok)).2).symm.trans (congrArg N.v y.symm)

theorem branch_graph : Test s (fun d q => Lim s (lo q) ∧
    read M (branchAt s.P s.L s.W s.B s.C s.E d (lo q) (lo (hi q))) (lo (hi (hi q))).v =
      (hi (hi (hi q))).v) := by
  have early := Presented.static s.P s.basis
    (B:=fun q => lo (hi (hi q)) < lo (lo (lo (hi q)))) (fun q => q.hi.hi.lo.lt q.hi.lo.lo.lo)
  have test := Presented.static s.P s.basis
    (B:=fun q => look (lo (lo (hi q))) (lo (hi (hi q))) = hi (hi (hi q)))
    (fun q => (q.hi.lo.lo.look q.hi.hi.lo).eq q.hi.hi.hi)
  exact select (s:=s) (G:=fun q => Lim s (lo q)) (fun q => lim_code s q.lo)
    ((early.and test).or (early.neg.and (compare_graph s)))
    (fun _ hd _ hr => (test_branch s hr hd _ _ _).symm)

theorem ranked_graph : Test s (fun d q => Lim s (lo q) ∧
    read M (rankedBranch s.P s.L s.W s.B s.C s.E d (lo q) (lo (hi q))) (lo (hi (hi q))).v =
      (hi (hi (hi q))).v) := by
  have c := Graph.pull (index_graph s) (g:=fun q => cp (lo q) (lo (hi q))) (fun q => q.lo.cp q.hi.lo)
  have v := pair (static s.P s.basis (f:=lo) (fun q => q.lo))
    (pair c (static s.P s.basis (f:=fun q => hi (hi q)) (fun q => q.hi.hi)))
  refine (compose v (branch_graph s)).congr (fun _ _ q => ?_)
  simp only [lo_cp,hi_cp]
  apply and_congr_right
  intro hr
  rw [index,ite_eq_left hr]
  rfl

end IU4101Chart

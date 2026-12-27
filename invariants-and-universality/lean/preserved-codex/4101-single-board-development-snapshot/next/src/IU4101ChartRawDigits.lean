import IU4101ChartLower
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101MarkerOwnership IU4101LimitActualDigits IU4101ParentWordLift IU4101LimitAlphabet IU4101LimitMessages IU4101LimitFreeBranch IU4101LimitSlotBorel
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


theorem byGuard {s : Setting M} {f : M.obj → N M → N M} {G : N M → Prop}
    (dc : TestCode G) (g : Test s (fun d q => G (lo q) ∧ hi q = f d (lo q))) :
    Fun s (fun d q => if G q then f d q else 0) := by
  have c := Presented.static s.P s.basis (B:=fun q => ¬ G (lo q) ∧ hi q = 0)
    (fun q => (dc q.lo).neg.and (q.hi.eq (Num.const 0)))
  exact (g.or c).congr (fun _ _ q => by by_cases e : G (lo q) <;> simp [e])

theorem num_back {w : M.obj} (e : M.mem w M.omega) : (asN M w).v = w :=
  congrArg N.v (asN_v (⟨w,e⟩ : N M))

def rawDigit (s : Setting M) (d : M.obj) (r k j : N M) :=
  if Lim s r then asN M (read M (rawPath (rank s.P.I r) d k) j.v) else 0

theorem raw_num {D : Γ → M.obj} {v k j : Γ → N M}
    (d : V A D) (r : Num A v) (a : Num A k) (i : Num A j) :
    Num A (fun t => rawDigit s (D t) (v t) (k t) (j t)) :=
  Num.cond (lim_code s r) (Num.norm (((d.rd (rank_code (V.const _) r)).rd a.v).rd i.v)) (Num.const _)

theorem raw_graph : Fun s (fun d q => rawDigit s d (lo q) (lo (hi q)) (hi (hi q))) := by
  obtain ⟨T,g,e⟩ := all_raw_leaves s.P s.basis
  let f := fun q : N M => cp (lo (lo q)) (cp (lo (hi (lo q))) (cp (hi (hi (lo q))) (hi q)))
  have tst := g.pull (f:=f) (fun q => q.lo.lo.cp (q.lo.hi.lo.cp (q.lo.hi.hi.cp q.hi)))
  apply byGuard (G:=fun q => Lim s (lo q)) (fun q => lim_code s q.lo)
    (f:=fun d q => asN M (read M (rawPath (rank s.P.I (lo q)) d (lo (hi q))) (hi (hi q)).v))
  apply select (G:=fun q => Lim s (lo (lo q))) (fun q => lim_code s q.lo.lo) tst
  intro d hd q hr
  have a := e d hd (f q) _ (by rw [show lo (f q) = lo (lo q) from lo_cp _ _]; exact hr.1)
  have b := IU4101LimitDigitBorel.exact_raw_limit_test s.P (active_mem hr.1) hr.2 hd
    (cp (cp (lo (hi (lo q))) (hi (hi (lo q)))) (hi q))
  simp only [f,lo_cp,hi_cp,IU4101LimitDigitBorel.digit] at a b
  refine (a.trans b).trans ?_
  have typed := raw_path_typed s.P (active_mem hr.1) hr.2 hd (lo (hi (lo q)))
  have w := num_back (IU4103.typed typed (legal_read_old typed (hi (hi (lo q))).ok)).2
  exact ⟨fun k => by rw [k,asN_v],fun k => w.symm.trans (congrArg N.v k.symm)⟩

def prefixDigits (s : Setting M) (d : M.obj) (r k n : N M) :=
  tab (S n) (rawDigit s d r k)

theorem prefix_graph : Fun s (fun d q => prefixDigits s d (lo q) (lo (hi q)) (hi (hi q))) := by
  let f := fun d q => rawDigit s d (lo (lo q)) (lo (hi (lo q))) (hi q)
  have df : Internal f := fun d q => raw_num s d q.lo.lo q.lo.hi.lo q.hi
  have g := Graph.pull (raw_graph s) (g:=fun q => cp (lo (lo q)) (cp (lo (hi (lo q))) (hi q)))
    (fun q => q.lo.lo.cp (q.lo.hi.lo.cp q.hi))
  have fg : Fun s f := Presented.congr g (fun _ _ _ => by simp only [f,lo_cp,hi_cp])
  have v := tab_graph (n:=fun q => S (hi (hi q))) (fun q => q.hi.hi.s) df fg
  exact Presented.congr v (fun _ _ _ => by simp only [prefixDigits,f,lo_cp,hi_cp])

end IU4101Chart

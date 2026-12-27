import IU4101ChartBank
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101RenderedRestrictionWords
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


variable {s : Setting M}
theorem pair {f g : M.obj → N M → N M} (a : Fun s f) (b : Fun s g) :
    Fun s (fun d q => cp (f d q) (g d q)) := Graph.pair s.P s.basis a b

theorem map {f : M.obj → N M → N M} (a : Fun s f)
    (u : N M → N M) (du : MapCode u) : Fun s (fun d q => u (f d q)) :=
  Graph.after a (static s.P s.basis du)

theorem tab_graph {n : N M → N M} (dn : MapCode n)
    {f : M.obj → N M → N M} (df : Internal f) (g : Fun s f) :
    Fun s (fun d q => tab (n q) (fun j => f d (cp q j))) := by
  let step := fun d q => cp (f d (cp (lo q) (lo (hi q)))) (hi (hi q))
  have sg : Fun s step := pair (Graph.pull g
    (g:=fun q => cp (lo q) (lo (hi q))) (fun q => q.lo.cp q.hi.lo))
    (static s.P s.basis (f:=fun q => hi (hi q)) (fun q => q.hi.hi))
  have ds : Internal step := fun d q => (df d (q.lo.cp q.hi.lo)).cp q.hi.hi
  have it := graph_iter s.P s.basis (b:=fun _ => 0) (fun _ => Num.const 0) dn ds sg
  refine pair (static s.P s.basis dn) (Presented.congr it (fun d _ q => ?_))
  have e : traceStep step d (lo q) = fun i w => cp (f d (cp (lo q) i)) w := by
    funext i w
    simp only [traceStep,step,lo_cp,hi_cp]
  rw [IU4101FiniteRenderBorel.run,e]
  rfl

def pack (s : Setting M) (d : M.obj) (r j p : N M) :=
  packet (beforeRank s.P r) r p (code s d r j)

theorem pack_num (s : Setting M) {D : Γ → M.obj} {u i p : Γ → N M}
    (d : V A D) (r : Num A u) (j : Num A i) (q : Num A p) :
    Num A (fun z => pack s (D z) (u z) (i z) (p z)) :=
  packet_code (before_rank_code s.P r) r q (code_num s d r j)

theorem pack_graph {u i p : M.obj → N M → N M}
    (r : Fun s u) (j : Fun s i) (q : Fun s p) :
    Fun s (fun d z => pack s d (u d z) (i d z) (p d z)) := by
  have e := Graph.after (pair r j) (code_graph s)
  have c : Fun s (fun d z => code s d (u d z) (i d z)) :=
    Presented.congr e (fun _ _ _ => by simp only [lo_cp,hi_cp])
  refine pair (map r _ (fun dr => before_rank_code s.P dr)) (pair r (pair
    (static s.P s.basis (f:=fun _ => IU4101RecordKeyFilter.emptyNum M) (fun _ => Num.const _)) (pair q c)))

theorem pack_exact (hr : Ready s r) (d : M.obj) (j p : N M) :
    pack s d r j p = packetAt s.P s.B s.C s.E d r j p := by
  rw [pack,code,ite_eq_left hr]
  rfl

end IU4101Chart

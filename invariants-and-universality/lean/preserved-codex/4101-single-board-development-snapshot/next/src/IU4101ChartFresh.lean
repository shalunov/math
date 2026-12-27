import IU4101ChartMessages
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


def serial (k m i marks : N M) := if i = k then beginMessage m marks else continueMessage M

def specify (s : Setting M) (d : M.obj) (r a j : N M) :=
  let w := hi (hi a)
  cp (serial (lo (lo a)) (lo (hi a)) j (marks s d r w)) (cp (message s d r j w (lo w)) (cp 0 0))

theorem specify_exact (hr : Lim s r) (hd : M.mem d s.P.X) (a j : N M) :
    value s d (rungIndex s.P s.L r j) (specify s d r a j) =
    freshRecord s.P s.L s.W s.B s.C s.E d r (lo (lo a)) (lo (hi a)) (lo (hi (hi a)))
      (wordAt s.P s.B s.C s.E d r (hi (hi a))) j := by
  let t := rungIndex s.P s.L r j
  have g := (triples_read s.P s.B s.C s.E d (beforeRank s.P t) t (cp 0 0)).1
  rw [lo_cp] at g
  have oe : IU311Internal.On M M.empty M.empty := fun p =>
    ⟨fun h => (M.empty_spec p h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  have e := IU311Internal.On.ext g oe (fun i hi => (M.empty_spec i hi).elim)
  simp only [value,recordAt,specify,lo_cp,hi_cp,marks_exact s hr,message_exact s hr hd]
  rw [e]
  rfl

theorem specify_graph :
    Fun s (fun d q => specify s d (lo q) (lo (hi q)) (lo (hi (hi q)))) := by
  let w := fun q : N M => hi (hi (lo (hi q)))
  have mk := Graph.pull (marks_graph s) (g:=fun q => cp (lo q) (w q)) (fun q => q.lo.cp q.hi.lo.hi.hi)
  have ms := Graph.pull (message_graph s) (g:=fun q => cp (lo q) (cp (lo (hi (hi q))) (w q)))
    (fun q => q.lo.cp (q.hi.hi.lo.cp q.hi.lo.hi.hi))
  have tagG := binary (static s.P s.basis (f:=id) (fun q => q)) mk
    (fun q m => serial (lo (lo (lo (hi q)))) (lo (hi (lo (hi q)))) (lo (hi (hi q))) m)
    (fun q m => Num.cond (q.hi.hi.lo.eq q.hi.lo.lo.lo)
      ((Num.const 0).cp (q.hi.lo.hi.lo.cp m)) (Num.const _))
  have g := pair tagG (pair ms (static s.P s.basis (f:=fun _ => cp 0 0) (fun _ => Num.const _)))
  exact Presented.congr g (fun _ _ _ => by simp only [specify,id,w,lo_cp,hi_cp])

def compare (s : Setting M) (d : M.obj) (r a j m : N M) :=
  let u := rungIndex s.P s.L r j
  Ready s u ∧ value s d u (code s d u m) = value s d u (specify s d r a j)

theorem compare_graph :
    Test s (fun d q => compare s d (lo q) (lo (hi q)) (lo (hi (hi q))) (hi (hi (hi q)))) := by
  let u := fun q => rungIndex s.P s.L (lo q) (lo (hi (hi q)))
  have g := static s.P s.basis (f:=u) (fun q => rung_index_code s.P s.L q.lo q.hi.hi.lo)
  have c := Graph.after (pair g (static s.P s.basis (f:=fun q => hi (hi (hi q))) (fun q => q.hi.hi.hi))) (code_graph s)
  have a := record s (u:=lo) (a:=fun q => lo (hi q)) (b:=fun q => hi (hi q))
    (fun q => q.lo) (fun q => q.hi.lo) (fun q => q.hi.hi)
  exact (compose (pair g (pair c (specify_graph s))) a).congr
    (fun _ _ _ => by simp only [compare,u,lo_cp,hi_cp])

end IU4101Chart

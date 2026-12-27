import IU4101ChartLimitView
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101CanonicalRawPoint
open IU4101CanonicalLimitRoster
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


theorem path_graph : Test s (fun d q => Lim s (lo q) ∧
    branchAt s.P s.L s.W s.B s.C s.E d (lo q) (lo (hi q)) =
    branchAt s.P s.L s.W s.B s.C s.E d (lo q) (hi (hi q))) := by
  have a := Graph.pull (picture_graph s) (g:=fun q => cp (lo q) (lo (hi q))) (fun q => q.lo.cp q.hi.lo)
  have b := Graph.pull (picture_graph s) (g:=fun q => cp (lo q) (hi (hi q))) (fun q => q.lo.cp q.hi.hi)
  have base := pair (static s.P s.basis (f:=lo) (fun q => q.lo)) (pair a b)
  have v := word s (u:=lo) (a:=fun q => hi (lo (hi q))) (b:=fun q => hi (hi (hi q)))
    (fun q => q.lo) (fun q => q.hi.lo.hi) (fun q => q.hi.hi.hi)
  have e := Presented.static s.P s.basis (B:=fun q => lo (lo (hi q)) = lo (hi (hi q)))
    (fun q => q.hi.lo.lo.eq q.hi.hi.lo)
  apply select (s:=s) (G:=fun q => Lim s (lo q)) (fun q => lim_code s q.lo) (compose base (e.and v))
  intro d hd q hr
  simp only [lo_cp,hi_cp]
  rw [path_iff s hr hd,and_iff_right hr.1]

def index (s : Setting M) (d : M.obj) (r j : N M) :=
  IU4101InternalEnumeration.enum
    (if Lim s r then IU4101CanonicalLimitRoster.firstIndices s.P s.L s.W s.B s.C s.E d r else M.empty) j

theorem index_graph : Fun s (fun d q => index s d (lo q) (hi q)) := by
  have no := (path_graph s).neg.all_where (Rel:=fun q z => lo z = lo q ∧ hi (hi z) = hi q ∧ lo (hi z) < hi q)
    (fun q z => (z.lo.eq q.lo).and ((z.hi.hi.eq q.hi).and (z.hi.lo.lt q.hi)))
  apply maskBank (s:=s) (G:=Lim s) (F:=fun d r =>
    IU4101CanonicalLimitRoster.firstIndices s.P s.L s.W s.B s.C s.E d r) (lim_code s)
  apply select (G:=fun q => Lim s (lo q)) (fun q => lim_code s q.lo) no
  intro d _ q hr
  rw [IU4101CanonicalLimitRoster.first_indices_read]
  constructor
  · intro h j hj eq
    have a := h (cp (lo q) (cp j (hi q))) (by simp only [lo_cp,hi_cp]; exact ⟨trivial,trivial,hj⟩)
    simp only [lo_cp,hi_cp] at a
    exact a ⟨hr,eq⟩
  rintro h z ⟨u,v,t⟩ ⟨_,e⟩
  rw [u,v] at e
  exact h _ t e

def limitPrint (s : Setting M) (d : M.obj) (r j : N M) := picture s d r (index s d r j)

theorem limitPrint_graph : Fun s (fun d q => limitPrint s d (lo q) (hi q)) := by
  have a := Graph.after (pair (static s.P s.basis (f:=lo) (fun q => q.lo)) (index_graph s)) (picture_graph s)
  exact Presented.congr a (fun _ _ _ => by simp only [limitPrint,lo_cp,hi_cp])

theorem limitPrint_exact (hr : Lim s r) (d : M.obj) (j : N M) :
    limitPrint s d r j = limitViewAt s.P s.L s.W s.B s.C s.E d r j := by
  rw [limitPrint,picture_exact s hr,index,ite_eq_left hr]
  rfl

end IU4101Chart

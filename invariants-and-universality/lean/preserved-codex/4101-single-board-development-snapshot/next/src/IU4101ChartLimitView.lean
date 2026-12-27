import IU4101ChartPackets
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101CanonicalRawPoint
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


def Lim (s : Setting M) (r : N M) := active s.P r ∧ IU4102.lim (rank s.P.I r)

theorem lim_code : TestCode (Lim s) :=
  fun q => (active_code s.P q).and (IU4101RawCoordinates.limit_code (rank_code (V.const _) q))

def history (s : Setting M) (d : M.obj) (r p : N M) :=
  tab (lo p) (fun j => walk s d (pad p) r (S j))

theorem history_graph : Fun s (fun d q => history s d (lo q) (hi q)) := by
  let f := fun d q => walk s d (pad (hi (lo q))) (lo (lo q)) (S (hi q))
  have df : Internal f := fun d q => walk_num s d (pad_code q.lo.hi) q.lo.lo q.hi.s
  have g : Fun s f := walk_graph s (p:=fun q => pad (hi (lo q)))
    (u:=fun q => lo (lo q)) (n:=fun q => S (hi q))
    (fun q => pad_code q.lo.hi) (fun q => q.lo.lo) (fun q => q.hi.s)
  have e := tab_graph (n:=fun q => lo (hi q)) (fun q => q.hi.lo) df g
  exact Presented.congr e (fun _ _ _ => by simp only [history,f,lo_cp,hi_cp])

def picture (s : Setting M) (d : M.obj) (r a : N M) :=
  let bank := history s d r (lo a)
  cp (cp (lo (hi a)) (endpointLabelBody bank (hi (hi a)))) (endpointWord s.P s.L r bank (hi (hi a)))

theorem picture_graph : Fun s (fun d q => picture s d (lo q) (hi q)) := by
  let out := fun q : N M => cp (cp (lo (hi (hi (lo q)))) (endpointLabelBody (hi q) (hi (hi (hi (lo q))))))
    (endpointWord s.P s.L (lo (lo q)) (hi q) (hi (hi (hi (lo q)))))
  have dc : MapCode out := by
    intro Γ A q dq
    let b := dq.hi
    let v := dq.lo.hi.hi.hi
    exact (dq.lo.hi.hi.lo.cp (v.lo.cp (b.lo.cp (old_labels_code b)))).cp
      (append_code (lifted_path_words_code s.P s.L dq.lo.lo b) v)
  have g := Graph.pull (history_graph s) (g:=fun q => cp (lo q) (lo (hi q))) (fun q => q.lo.cp q.hi.lo)
  have e := map (pair (static s.P s.basis (f:=id) (fun q => q)) g) out dc
  exact Presented.congr e (fun _ _ _ => by simp only [out,id,lo_cp,hi_cp,picture])

theorem picture_exact (hr : Lim s r) (d : M.obj) (a : N M) :
    picture s d r a = IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r (lo a) (lo (hi a)) (hi (hi a)) := by
  have e : history s d r (lo a) = oldPackets s.P s.L s.B s.C s.E d r (lo a) :=
    congrArg (tab (lo (lo a))) (funext fun j => walk_exact s hr.1 hr.2 _ _ (S j))
  dsimp only [picture,IU4101CanonicalLimitPacket.view]
  rw [e]

theorem path_iff (hr : Lim s r) (hd : M.mem d s.P.X) (a b : N M) :
    IU4101CanonicalLimitRoster.branchAt s.P s.L s.W s.B s.C s.E d r a =
    IU4101CanonicalLimitRoster.branchAt s.P s.L s.W s.B s.C s.E d r b ↔
      lo (picture s d r a) = lo (picture s d r b) ∧
      IU4101OrdinalWords.entry s.P s.B s.C s.E d r (hi (picture s d r a)) =
      IU4101OrdinalWords.entry s.P s.B s.C s.E d r (hi (picture s d r b)) := by
  rw [picture_exact s hr,picture_exact s hr]
  constructor
  · intro e
    obtain ⟨l,w⟩ := IU4101Lock.path_alias s hd hr.1 hr.2 e
    exact ⟨l,IU4101Lock.same_entry w⟩
  rintro ⟨l,e⟩
  exact IU4101Lock.same_branch s hr.1 hr.2 ⟨l,fun j hj _ => (IU4101Lock.cross_entry e).2 j hj⟩

end IU4101Chart

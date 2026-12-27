import IU4101ChartLimitBank
open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101InternalEnumeration IU4101FirstAlphabetBorel IU4101OrdinalWords
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalConeAction IU4101ActualAddressDepth
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101CanonicalRawPoint
open IU4101BottomRecords IU4101BottomBoard IU4101CanonicalBottomBank IU4101RawCoordinates IU4101PhysicalLabelWord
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


theorem bottom_graph (a : Actual s h D₀) :
    Fun s (fun d q => IU4101CanonicalBottomBank.codeAt (Aligned h.p) s.z d q) := by
  obtain ⟨L,ml,wf,go⟩ := IU4101RawNameCircuit.actual_bottom_payload_equality_circuit s.P s.basis s.za s.zero a.raw
  have g : Test s (fun d q => outputAt (Aligned h.p) s.z d (lo q) = outputAt (Aligned h.p) s.z d (hi q)) := by
    refine ⟨M.empty,L,fun q => cp (lo q) (hi q),fun q => q.lo.cp q.hi,
      IU4101RawNameCircuit.empty_matrix M,ml,wf,?_⟩
    intro d hd
    obtain ⟨t,e,r⟩ := go d hd
    exact ⟨t,e,fun _ => r _ _⟩
  have no := g.neg.all_where (Rel:=fun q z => hi z = q ∧ lo z < q)
    (fun q z => (z.hi.eq q).and (z.lo.lt q))
  have m : Test s (fun d q => M.mem (hi q).v (IU4101CanonicalBottomBank.firstIndices (Aligned h.p) s.z d)) := by
    refine (no.pull (f:=hi) (fun q => q.hi)).congr (fun d _ q => ?_)
    rw [IU4101CanonicalBottomBank.first_indices_read]
    constructor
    · intro e j lt
      simpa only [lo_cp,hi_cp] using e (cp j (hi q)) ⟨hi_cp _ _,by rwa [lo_cp]⟩
    rintro e j ⟨u,v⟩
    rw [u]
    exact e _ v
  have b := enum_graph (s:=s) (F:=fun d _ => IU4101CanonicalBottomBank.firstIndices (Aligned h.p) s.z d) m
  exact Presented.congr (Graph.pull b (g:=fun q => cp 0 q) (fun q => (Num.const 0).cp q))
    (fun _ _ _ => by simp only [hi_cp,IU4101CanonicalBottomBank.codeAt])

theorem bottomView_graph (a : Actual s h D₀) :
    Fun s (fun d q => bottomView (Aligned h.p) s.z d (lo q) (hi q)) := by
  let f := fun q : N M =>
    cp (cp (lo (hi q)) (lo (hi (hi q)))) (tab (lo (hi (hi q))) (fun j => cp (single (lo q)) (look (hi (hi q)) j)))
  have dc : MapCode f := by
    intro Γ A i q
    exact (q.hi.lo.cp q.hi.hi.lo).cp
      (q.hi.hi.lo.tab ((single_code q.lo).up.cp (q.hi.hi.up.look (Num.norm (V.last A)))))
  have g := map (pair (static s.P s.basis (f:=lo) (fun q => q.lo))
    (Graph.pull (bottom_graph s h a) (g:=hi) (fun q => q.hi))) f dc
  exact Presented.congr g (fun _ _ _ => by simp only [f,lo_cp,hi_cp,bottomView])

theorem bottom_bits (a : Actual s h D₀) :
    Test s (fun d q => (hi (hi q)).v =
      (bit (IU823FO.view M (IU4101CanonicalBottomBank.valueAt (Aligned h.p) s.z d (lo q))) (lo (hi q))).v) := by
  obtain ⟨L,ml,wf,go⟩ := IU4101RawPrefixCircuit.actual_bottom_payload_bit_circuit s.P s.basis s.za s.zero a.raw
  have g : Test s (fun d q => bit (IU823FO.view M (outputAt (Aligned h.p) s.z d (lo q))) (lo (hi q)) =
      IU823FO.bool (hi (hi q))) := by
    refine ⟨M.empty,L,fun q => cp (lo q) (cp (lo (hi q)) (hi (hi q))),fun q => q.lo.cp (q.hi.lo.cp q.hi.hi),
      IU4101RawNameCircuit.empty_matrix M,ml,wf,?_⟩
    intro d hd
    obtain ⟨t,e,r⟩ := go d hd
    exact ⟨t,e,fun _ => r _ _ _⟩
  have e := compose (pair (Graph.pull (bottom_graph s h a) (g:=lo) (fun q => q.lo))
    (static s.P s.basis (f:=hi) (fun q => q.hi))) g
  have f := Presented.static s.P s.basis (B:=fun q => IU823FO.bool (hi (hi q)) = hi (hi q))
    (fun q => q.hi.hi.bool.eq q.hi.hi)
  refine (e.and f).congr (fun d _ q => ?_)
  simp only [hi_cp,lo_cp,IU4101CanonicalBottomBank.valueAt]
  exact ⟨fun u => congrArg N.v (u.1.trans u.2).symm,fun u => by rw [N.ext u,bit_bool]; exact ⟨rfl,rfl⟩⟩

end IU4101Chart

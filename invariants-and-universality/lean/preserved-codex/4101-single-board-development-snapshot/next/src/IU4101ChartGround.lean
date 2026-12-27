import IU4101ChartProfiles
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101BottomWords IU4101BottomRecords IU4101RawNameCircuit IU4101CanonicalBottomBank IU4101CanonicalBottomMatches IU4101BottomBoard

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


theorem ground_entry (ar : active s.P r) (zr : IU4102.void (rank s.P.I r))
    (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (a b : N M) :
    symbolAt s.P s.B s.C s.E d r (cp (single r) a) = symbolAt s.P s.B s.C s.E t r (cp (single r) b) ↔
      (nameAt (rank s.P.I r) d a).v = (nameAt (rank s.P.I r) t b).v := by
  rw [from_valid (single_legal ar),from_valid (single_legal ar),ordered_eq,and_iff_right rfl]
  unfold leafValue nameAt
  rw [show origin (single r) = r from single_read r]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left ha,ite_eq_left hb]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left ha,ite_eq_right hb]
    exact ⟨fun e => (nz (N.ext (op_inj e).1).symm).elim,fun e => (dummy_ne_letter _ (Real.ext e)).elim⟩
  · rw [ite_eq_right ha,ite_eq_left hb,ite_eq_right ha,ite_eq_left hb]
    exact ⟨fun e => (nz (N.ext (op_inj e).1)).elim,fun e => (dummy_ne_letter _ (Real.ext e.symm)).elim⟩
  rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right ha,ite_eq_right hb,ordered_eq,and_iff_right rfl]
  obtain ⟨Y,row⟩ := IU4101.rowSet s.tower.1 (.inl (active_mem ar))
  have e := IU4103.emptyEq s.P.H zr M.empty_spec
  have hy (x : M.obj) : M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits := (row x).trans (by rw [e]; exact IU4101TargetRows.zeroRow M s.tower (.inl (e ▸ active_mem ar)) x)
  refine (zero_test s (active_mem ar) zr hd ht (pred a) (pred b)).trans ?_
  exact ⟨fun eq => congrArg (fun z => (IU4101BottomWords.letter (IU4101ProductRows.zeroEncode z)).v) eq,
    fun w => zero_encode_inj s.P.H hy
      (IU4103.typed (physical_zero_roster (active_mem ar) zr hd)
        (legal_read_old (physical_zero_roster (active_mem ar) zr hd) (pred a).ok)).2
      (IU4103.typed (physical_zero_roster (active_mem ar) zr ht)
        (legal_read_old (physical_zero_roster (active_mem ar) zr ht) (pred b).ok)).2
      (letter_readback (Real.ext w))⟩

theorem payload_cross (act : Actual s h D₀) (z d t : M.obj) (a b : N M) :
    outputAt (Aligned h.p) z d a = outputAt (Aligned h.p) z t b ↔
    lo a = lo b ∧ lo (hi a) = lo (hi b) ∧ ∀ j : N M, j < lo (hi a) →
      (nameAt z d (look (hi a) j)).v = (nameAt z t (look (hi b) j)).v := by
  have u := (word_at_is_word z d (hi a)).1
  have v := (word_at_is_word z t (hi b)).1
  constructor
  · intro eq
    obtain ⟨m,n,w⟩ := payload_readback act.raw u v eq
    refine ⟨m,n,fun j lt => ?_⟩
    exact (bit_word_inputs z d (hi a) j lt).symm.trans
      ((congrArg (fun p => read M p j.v) w).trans (bit_word_inputs z t (hi b) j (n ▸ lt)))
  rintro ⟨m,n,w⟩
  have ev : wordAt z d (hi a) = wordAt z t (hi b) := by
    apply IU311Internal.On.ext u.1 (n.symm ▸ v.1)
    intro i p
    let j : N M := ⟨i,IU311Internal.bounded_nat (lo (hi a)) i p⟩
    exact (bit_word_inputs z d (hi a) j p).trans
      ((w j p).trans (bit_word_inputs z t (hi b) j (n ▸ p)).symm)
  unfold outputAt
  rw [m,n,ev]

theorem ground_item (act : Actual s h D₀) (d t : M.obj) (k l : N M) :
    item (bookOf s h) d s.z k = item (bookOf s h) t s.z l ↔
      valueAt (Aligned h.p) s.z d k = valueAt (Aligned h.p) s.z t l := by
  have prep := prepared_mem _ (native_data s h act).2
  refine (zero_test s s.za s.zero (prep d) (prep t) k l).trans ?_
  dsimp only [rawPath,prepared,bookOf]
  rw [bottom_read act.raw h.table s.trees s.zero s.allocation s.za,
    bottom_read act.raw h.table s.trees s.zero s.allocation s.za]
  have a := canonical_board_exact (D:=d) (z:=s.z) act.raw
  have b := canonical_board_exact (D:=t) (z:=s.z) act.raw
  rw [← a.2 k,← b.2 l]
  exact ⟨equal_board_payload a.1 b.1,fun e => by unfold bottomDatum; rw [e]⟩

end IU4101Chart

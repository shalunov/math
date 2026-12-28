import IU4102SplitLower

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}
open IU4101OrderedNumericWords IU4101PhysicalPacketRoster IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalLookupJoin IU4101MarkerSpine IU4101RecordKeyFilter
variable {H : M.obj} {template δ label part cap val' V' : N M}
variable (s : Setting M) (h : Batch M)
open IU4101BottomBoard IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank
open IU4101CanonicalBottomMatches IU4101BottomPhysicalPlacement IU4101ZeroPrefix
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101LimitEndpointPlacement IU4101PhysicalWordSemantics IU4101PhysicalLabelWord
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101ActualMixedChild
open IU4101FreshScalar IU4101MixedPhysicalPlacement IU4101MixedTemplate IU4101PhysicalInteger
open IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction IU4101UpperSemanticPlacement
open IU4101PhysicalCandidate IU4101ActualSuccessorNOR IU4101OrdinalWords
open IU4101RecordPayloadIdentity IU4101MarkerOwnership IU4101SuccessorRecords
set_option maxHeartbeats 87000000
set_option maxRecDepth 22000


abbrev splitLow (d p i : M.obj) (q w r l : N M) (Y : M.obj) :=
  physicalDemands s.P s.T s.B s.C s.E d (full s d (rank s.P.I r) q)
    (splitRequests s h (i:=i) d p w (dbits s Y p w r l))

theorem splitLowSide (d p i : M.obj) (q w r l : N M) (Y : M.obj) :
    ∀ j, j < lo (splitLow s h d p i q w r l Y) →
      IU4101RankLabelledDemands.side (look (splitLow s h d p i q w r l Y) j) = 0 := by
  intro j hj
  rw [splitLow,physicalDemands,lo_tab] at hj
  rw [splitLow,physical_demands_read _ _ _ _ _ _ _ _ hj]
  rw [splitRequests,request_len,classHigh,upperPackets,lo_tab,lo_zero,p0] at hj
  rw [splitRequests,reads_left _ _ _ _ hj]
  simp only [compileRow,IU4101RankLabelledDemands.side,lowerRow,lo_cp]

theorem splitScalar (act : Actual s h D₀) (hd : M.mem d₀ s.P.X)
    (sh : Shape s w) (ar : active s.P r) (pk : IU4102.succ p (rank s.P.I r))
    (q : N M) (big : scalarBound s.P s.L s.W s.B s.C s.E d₀ (rank s.P.I r) w < val')
    (run : ∀ j, j < lo (splitLow s h d₀ p i q w r l Y) →
      bit h.table (actualEdge val' r (rankIndex s.P i) (look (splitLow s h d₀ p i q w r l Y) j))
        = expected (look (splitLow s h d₀ p i q w r l Y) j)) :
    let a := full s d₀ (rank s.P.I r) q
    ∃ m : N M, Siblings M.omega s.P.a s.L s.W (rank s.P.I r) q.v m.v ∧
      ¬ SourceUsed w (cp r m) ∧ DownFit s (prepared (bookOf s h) d₀) Y w r m l ∧
      lo (term (bookOf s h) d₀ (rank s.P.I r) m) = cp val' (hi (physicalLabel a)) ∧
      Cross s.P s.B s.C s.E d₀ d₀ r
        (hi (term (bookOf s h) d₀ (rank s.P.I r) m)) (physicalWord s.P a) := by
  let k := rank s.P.I r
  let a := full s d₀ k q
  have ka := active_mem ar
  have pa := s.trees.height.1 _ ka _ (IU4103.succMem pk)
  obtain ⟨sr,rr⟩ := full_ranks s ka pk d₀ q
  obtain ⟨m,sib,eq,dn,_⟩ := place_physical s h act hd ka pk q (a:=vary a val')
    ⟨(sRank_vary _ _).trans sr,(rRank_vary _ _).trans rr⟩ (parent_vary _ _)
    (by rw [triples_vary]; exact full_distinct s ka pk _ _)
  obtain ⟨sp,rp⟩ := full_ranks s ka pk d₀ m
  have one := sp.trans ((sRank_vary a val').trans sr).symm
  have two := rp.trans ((rRank_vary a val').trans rr).symm
  have par := (parent_parts s d₀ sib).symm.trans (parent_vary a val').symm
  have sem := record_readback one two par eq
  have scalar := sem.scalar.trans (integer_vary a val')
  have nz : ¬ IU4102.void k := fun z => z _ (IU4103.succMem pk)
  have nl : ¬ IU4102.lim k := fun li => li.2 ⟨_,pk⟩
  have view : term (bookOf s h) d₀ k m =
      cp (physicalLabel (full s d₀ k m)) (physicalWord s.P (full s d₀ k m)) := by
    dsimp only [term,bookOf,lowerView]
    rw [ite_eq_right nz,ite_eq_right nl]
  refine ⟨m,sib,?_,?_,?_,?_⟩
  · rintro ⟨v,hv⟩
    apply fresh_above_bound (P:=s.P) (i:=k) (D:=d₀) (L:=s.L) (W:=s.W)
      (B:=s.B) (C:=s.C) (E:=s.E) _ hv
    exact scalar.symm ▸ big
  · intro b c bc bk
    have eb : lo b = rankIndex s.P p := by
      rw [← IU4101.succUniq s.P.H bk pk,rank_index_read (sh.2.2 _ _ bc)]
    obtain ⟨o,oh,ev,ok⟩ := signs_read sh (down_code Y k l) bc eb
    let dl := classLow s h d₀ p (slots w (rankIndex s.P p))
    let db := dbits s Y p w r l
    let ul := classHigh s d₀ i 0
    have ol : o < lo dl := by simpa only [dl,classLow,lowerViews,lo_tab] using oh
    have req : o < lo (requests dl ul db 0) :=
      (request_len dl ul db 0).symm ▸ tll ol (leP _ _)
    have obs := run o (by rw [splitLow,physicalDemands,lo_tab]; exact req)
    rw [splitLow,physical_demands_read _ _ _ _ _ _ _ _ req,compiled_edge,compiled_expected,
      reads_left dl ul db 0 ol] at obs
    rw [succ_mask (P:=s.P) ka pk (prepared_mem _ (native_data s h act).2 d₀) m (hi b),
      answer_read s h act ka pk,dn,rank_index_read ar]
    have obs' : bit h.table (edgeWord r (lo (term (bookOf s h) d₀ p (hi b)))
        (restriction s.P s.T s.B s.C s.E d₀
          (withTests (vary a val') (hi (term (bookOf s h) d₀ p (hi b))))))
        = IU823FO.bool (look db o) := by
      simpa only [actualPhysicalEdge,dl,IU4101RankLabelledDemands.side,observed,expected,
        lowerRow,lo_cp,hi_cp,ite_true,class_low_read s h _ _ _ oh,ev] using obs
    exact (show _ ↔ IU823FO.bool (look db o) = 1 from
      ⟨fun z => obs'.symm.trans z,fun z => obs'.trans z⟩).trans ok
  · rw [view,lo_cp,label_readback par sem,label_vary]
  have sa : active s.P (sRank (full s d₀ k m)) := sp.symm ▸ (rank_index_actual pa).2
  have ra : active s.P (rRank (full s d₀ k m)) := rp.symm ▸ (rank_index_actual ka).2
  have step : MarkStep s.P (sRank (full s d₀ k m)) (rRank (full s d₀ k m)) := by
    rw [MarkStep,sp,rp,(rank_index_actual pa).1,(rank_index_actual ka).1]; exact .inl pk
  have word := word_of_record_semantic one two sa ra step sem
  rw [rp,rank_index_read ar,word_vary] at word
  rw [view,hi_cp]
  exact word

#print axioms splitLowSide
#print axioms splitScalar
end IU4102Physical

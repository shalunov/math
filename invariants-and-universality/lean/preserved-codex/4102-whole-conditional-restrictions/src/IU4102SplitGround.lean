import IU4102SplitSupply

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

theorem adjDifferent (_ar : active s.P r) (ki : IU4102.succ (rank s.P.I r) i) :
    r ≠ rankIndex s.P i ∨ ¬ M.mem i s.P.a := by
  by_cases ia : M.mem i s.P.a
  · left
    intro eq
    rw [eq,(rank_index_actual ia).1] at ki
    exact no_loop _ ki
  exact .inr ia

theorem sharedCopy {U : N M}
    (ok : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) U) :
    ∃ V', Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P (rank s.P.I r)) U V' :=
  over_copy s h (fun _ hx => ((shared_iff _ _ _ _ _).mp hx).2) ok

theorem splitGround (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (hy : M.mem Y s.P.X) (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (mixed : MixedTable s h d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l')
    (extra : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) δ)
    (zr : IU4102.void (rank s.P.I r)) (n b₀ : N M) :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  obtain ⟨W,good,run⟩ := mixed
  let U := append δ W
  obtain ⟨U',uv⟩ := sharedCopy s h (within_append s extra good)
  obtain ⟨board,gb,_,br⟩ := original_board s.chart (active_mem ar) zr hy
  let z := rank s.P.I r
  let real : Real M := ⟨read M board (S l).v,(M.power_spec _ _).mp (gb.1.2 _ (S l).ok)⟩
  let names := namesWord s.P r U
  let V := IU4101BottomRecords.wordAt z d₀ names
  let cap := bottomCap (Aligned h.p) z d₀ w
  have none (j : N M) (ht : j < lo (cp (0 : N M) 0)) : False := lt0 j ((lo_cp (0 : N M) 0) ▸ ht)
  obtain ⟨m,part,big,_,obs,obs'⟩ := run _ _ uv (fun _ o => occurs_append s o)
    (lo U) (IU4101Dictionary.node real n) cap r (cp 0 0) (adjDifferent s ar ki)
    (fun _ _ h => (none _ h).elim) (fun _ h => (none _ h).elim)
  have len : lo names = lo U := lo_tab _ _
  have word : IU4101BottomWords.Word (lo U) V :=
    len ▸ (IU4101BottomRecords.word_at_is_word z d₀ names).1
  have named : ∀ j, M.mem j (lo U).v → IU4101BottomRecords.letters z d₀ (read M V j) := by
    intro j jh
    exact ⟨_,(IU4101BottomRecords.word_at_is_word z d₀ names).2 j (len.symm ▸ jh)⟩
  obtain ⟨k,val,fresh⟩ := fresh_value_slot (r:=r) act.raw word named big
  have physical : IU311Internal.Near M n real.v (payload (Aligned h.p) m (lo U) V) := by
    have p := act.located m _ ((IU311Internal.real_iff _ _).mpr ⟨wordName (lo U) V,rfl⟩)
    have length : lo (IU4101Dictionary.node real n) = n := lo_tab _ _
    rw [part,length] at p
    exact fun j jh => (near_of_same_word (real_fits_node real n) (real_fits_word _) j
      (length.symm ▸ jh)).trans (p j jh)
  have cb := canonical_board_exact (z:=z) (D:=d₀) act.raw
  have near : IU311Internal.Near M n (read M board (S l).v)
      (read M (canonicalBoard (Aligned h.p) z d₀) (S k).v) := by
    rw [cb.2,val]
    exact physical
  have alloc : ∀ i n j, IU4102.rel s.L i n j → TripleRank M.omega s.P.a (rank s.P.I r) j := by
    rw [IU4103.emptyEq s.P.H zr s.zero]; exact s.allocation
  have ready : Vertex s.P s.L s.W (prepared (bookOf s h) d₀) Y n w r k l := by
    refine ⟨fresh,?_,fun li => (li.1 zr).elim⟩
    intro _ j jn u
    have rd : read M h.F d₀ = prepared (bookOf s h) d₀ := source_read s h act e.left
    rw [← rd]
    have hx := (IU4103.typed act.graph (legal_read_old act.graph e.left)).2
    rw [digit_read hx (active_mem ar) zr,digit_read hy (active_mem ar) zr,source_read s h act e.left,
      bottom_read act.raw h.table s.trees zr alloc (active_mem ar),← br,
      read_old (bottom_roster_actual board).1 ((bottom_roster_actual board).2 l)]
    exact payload_digit cb.1 gb.1 near j jn u
  have view := actual_zero_view (U:=U) s h act e.left ar zr val
  rw [rank_index_read ar] at uv
  have sib : Siblings M.omega s.P.a s.L s.W (rank s.P.I r) b₀.v k.v := by
    rw [IU4103.emptyEq s.P.H zr s.zero]; exact zero_siblings s _ _
  exact splitFinish s h act e ki sh sv ar sib ready
    (fun _ _ _ pr => (zr _ (IU4103.succMem pr)).elim)
    view.1 view.2 uv (fun _ o => occurs_left s o) obs obs'

#print axioms splitGround
end IU4102Physical

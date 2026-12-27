import IU4101ChartRawCodes
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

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



def sourceCell (X E G : M.obj) (r : Real M) (j : N M) :=
  pick M.empty fun U => ∀ x, M.mem x U ↔ M.mem x X ∧ ReadSource E G r j x

theorem source_cells (X E G : M.obj) (r : Real M) :
    ∃ O, IU4102.graph O (IU4102.el M.omega) (fun U => IU4102.sub U X) ∧
      ∀ (j : N M) x, IU4102.row O j.v x ↔ M.mem x X ∧ ReadSource E G r j x := by
  have cell (j : N M) : ∀ x,
      M.mem x (sourceCell X E G r j) ↔ M.mem x X ∧ ReadSource E G r j x := by
    obtain ⟨U,hU⟩ := sep X (source_d E G r (Num.const j) (V.root M))
    have e : sourceCell X E G r j = U :=
      pick_spec hU (fun V hV => M.ext _ _ fun x => (hV x).trans (hU x).symm)
    exact e.symm ▸ hU
  have d : V (base M) (fun x => sourceCell X E G r (asN M x)) := by
    apply V.pick (r:=fun x U => ∀ z, M.mem z U ↔ M.mem z X ∧ ReadSource E G r (asN M x) z)
      (V.const M.empty)
    apply D.all
    let z := V.last (base M).up
    exact (z.mem (V.last (base M)).up).iff ((z.mem (V.const X)).and
      (source_d E G r (Num.norm (V.root M)).up.up z))
  obtain ⟨O,g,e⟩ := graph_exact M.omega (P:=fun U => IU4102.sub U X) d
    (fun _ _ z hz => ((cell _ z).mp hz).1)
  refine ⟨O,g,?_⟩
  intro j x
  have entry : IU4102.val O j.v (sourceCell X E G r j) :=
    (e _ _).mpr ⟨j.ok,by rw [asN_v]⟩
  constructor
  · rintro ⟨U,h,hx⟩
    exact (cell j x).mp (IU4103.unique g h entry ▸ hx)
  · exact fun h => ⟨_,entry,(cell j x).mpr h⟩

theorem pull_basis (p : Real M) {α E G : (inner p).obj} {q : Real M} {r : Real (inner p)}
    (bits : SourceBits s q) (e : (inclusion p).real r = q)
    (ea : (inclusion p).i α = s.P.a) (correct : NamesExact s p E G) :
    ∃ X B, (∀ x, (inner p).mem x X ↔ RawAddressData (inner p).omega α x) ∧
      IU4101.Basic (inner p).omega X B ∧
      (∀ x, (inner p).mem x X → M.mem ((inclusion p).i x) s.P.X) ∧
      ∀ x, (inner p).mem x X → ∀ j, (inner p).mem j (inner p).omega →
        (IU4102.row s.R ((inclusion p).i j) ((inclusion p).i x) ↔ IU4102.row B j x) := by
  let J := inclusion p
  let I := inner p
  obtain ⟨X,hX⟩ := rawAddressProduct (inner_zf p) (innerOmega p) (a:=α)
  have lift (x : I.obj) (hx : I.mem x X) : M.mem (J.i x) s.P.X :=
    (s.P.raw _).mpr (ea ▸ IU4101RawInitial.raw_address_up J ((hX x).mp hx))
  obtain ⟨O,g,h⟩ := source_cells X E G r
  have rows (x : I.obj) (hx : I.mem x X) (j : N I) :
      IU4102.row s.P.O (J.number j).v (J.i x) ↔ IU4102.row O j.v x :=
    (read_source s p bits e ea correct x (lift _ hx) j).trans
      ((and_iff_right hx).symm.trans (h j x).symm)
  have old : IU4101.Basic I.omega X O := by
    refine ⟨g,?_,?_⟩
    · intro x hx
      obtain ⟨j,hj,rj⟩ := s.P.old.2.1 _ (lift x hx)
      obtain ⟨n,en⟩ := J.number_surj ⟨j,hj⟩
      exact ⟨n.v,n.ok,(rows _ hx n).mp (by rw [en];exact rj)⟩
    · intro x y hx hy agree
      apply J.initial.one
      apply s.P.old.2.2 _ _ (lift _ hx) (lift _ hy)
      intro j hj
      obtain ⟨n,en⟩ := J.number_surj ⟨j,hj⟩
      have e' : (J.number n).v = j := congrArg N.v en
      rw [← e',rows _ hx,rows _ hy]
      exact agree _ n.ok
  obtain ⟨C,B,_,basic,signedRows,finiteRows,_,_⟩ := actual_signed_finite_basis old
  refine ⟨X,B,hX,basic,lift,?_⟩
  intro x hx j hj
  have signedOld (k : N I) : IU4102.row s.signed (J.number k).v (J.i x) ↔ IU4102.row C k.v x := by
    rw [s.basis.signed_rows,signedRows,and_iff_right (lift _ hx),and_iff_right hx]
    exact IU4101RawInitial.signed_abs J (rows _ hx) k
  let n : N I := ⟨j,hj⟩
  change IU4102.row s.R (J.number n).v (J.i x) ↔ IU4102.row B n.v x
  rw [s.basis.rows,finiteRows,and_iff_right (lift _ hx),and_iff_right hx]
  exact IU4101RawInitial.finite_rows_abs J signedOld n

end IU4101Chart

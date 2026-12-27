import IU4101ChartStepNames
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative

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



def slots (K : Model.{u}) (α : K.obj) := K.sUnion (K.pair K.omega α)
def NamedRow (E G : M.obj) (r : Real M) (x l : M.obj) :=
  (∃ z y, StepName E G r x z y) ∧
    ∀ t, M.mem t l ↔ ∃ z y, t = M.ordered z y ∧ StepName E G r x z y

theorem named_row_d (E G : M.obj) (r : Real M) : BinaryD M (NamedRow E G r) := by
  intro Γ A x l dx dl
  apply D.and
  · apply D.ex
    apply D.ex
    exact step_name_d _ _ _ dx.up.up (V.last A).up (V.last A.up)
  · apply D.all
    apply D.iff ((V.last A).mem dl.up)
    apply D.ex
    apply D.ex
    let z := (V.last A.up).up
    let y := V.last A.up.up
    exact ((V.last A).up.up.eq (z.ord y)).and (step_name_d _ _ _ dx.up.up.up z y)

theorem row_nonempty {l : M.obj} (e : IU4102.val s.L x l) :
    ∃ t, M.mem t l := by
  rcases s.trees.ladders.2 _ _ e with ⟨g,_⟩|⟨g,_⟩
  · have pos := (IU4103.typed s.trees.ladders.1 e).1.2.1
    obtain ⟨y,hy⟩ := Classical.not_forall.mp pos
    obtain ⟨_,t,h,_⟩ := IU4103.total g (x := y) (Classical.byContradiction hy)
    exact ⟨t,h⟩
  · obtain ⟨_,t,h,_⟩ := IU4103.total g (x := (0 : N M).v) (0 : N M).ok
    exact ⟨t,h⟩

variable (p : Real M) {α E G : (inner p).obj}
theorem old_row {l : M.obj} (eq : (inclusion p).i α = s.P.a)
    (e : IU4102.val s.L x l) :
    OldPairs (inclusion p) (slots (inner p) α) α l := by
  let J := inclusion p
  intro t ht
  have pair : ∃ z y, IU4102.pair t z y := by
    rcases s.trees.ladders.2 _ _ e with ⟨g,_⟩|⟨g,_⟩ <;>
      obtain ⟨z,y,_,_,pr⟩ := g.1 t ht <;> exact ⟨z,y,pr⟩
  obtain ⟨z,y,pr⟩ := pair
  obtain ⟨_,hz,hy⟩ := ladder_types s ⟨l,e,t,ht,pr⟩
  obtain ⟨v,hv,ev⟩ := (J.initial.down α y).mp (eq.symm ▸ hy)
  have slot : ∃ u, (inner p).mem u (slots (inner p) α) ∧ J.i u = z := by
    rcases hz with hw|ha
    · obtain ⟨u,hu,eu⟩ := (J.initial.down (inner p).omega z).mp (J.omega.symm ▸ hw)
      exact ⟨u,((inner p).union_spec _ _).mpr
        ⟨_,((inner p).pair_spec _ _ _).mpr (.inl rfl),hu⟩,eu⟩
    · obtain ⟨u,hu,eu⟩ := (J.initial.down α z).mp (eq.symm ▸ ha)
      exact ⟨u,((inner p).union_spec _ _).mpr
        ⟨_,((inner p).pair_spec _ _ _).mpr (.inr rfl),hu⟩,eu⟩
  obtain ⟨u,hu,eu⟩ := slot
  exact ⟨u,v,hu,hv,by rw [eu,ev]; exact (pair_iff _ _ _).mp pr⟩

theorem old_ladder {q : Real M} {r : Real (inner p)}
    (tracks : Tracks s q) (image : (inclusion p).real r = q)
    (eq : (inclusion p).i α = s.P.a) (correct : NamesExact s p E G) :
    ∃ L, (inclusion p).i L = s.L := by
  let J := inclusion p
  let I := inner p
  have steps := step_name_exact s p tracks image correct
  have iff (u : I.obj) (l : M.obj) (e : IU4102.val s.L (J.i u) l) (z y : I.obj) :
      M.atPair l (J.i z) (J.i y) ↔ StepName E G r u z y := by
    refine (val_iff _ _ _).symm.trans (Iff.trans ?_ (steps u z y))
    exact ⟨fun h => ⟨l,e,h⟩,fun ⟨_,m,h⟩ => IU4103.unique s.trees.ladders.1 m e ▸ h⟩
  have bound : OldPairs J (I.succ α) (I.power (box I (slots I α) α)) s.L := by
    intro t ht
    obtain ⟨x,l,⟨xa,_⟩,_,pr⟩ := s.trees.ladders.1.1 _ ht
    have slot : ∃ u, I.mem u (I.succ α) ∧ J.i u = x := by
      have suc := ((original p).inside.succ_iff α)
      rcases xa with h|h
      · obtain ⟨u,hu,eu⟩ := (J.initial.down α x).mp (eq.symm ▸ h)
        exact ⟨u,(suc u).mpr (.inr hu),eu⟩
      exact ⟨α,(suc α).mpr (.inl rfl),eq.trans h.symm⟩
    obtain ⟨u,hu,rfl⟩ := slot
    have e : IU4102.val s.L (J.i u) l := ⟨t,ht,pr⟩
    obtain ⟨v,hv,ev⟩ := old_pairs J (old_row s p eq e)
      (R:=StepName E G r u) (fun a b => step_name_d _ _ _ (V.const _) a b) (iff u l e)
    exact ⟨u,v,hu,hv,by rw [ev];exact (pair_iff _ _ _).mp pr⟩
  suffices spec : ∀ x l, M.atPair s.L (J.i x) (J.i l) ↔ NamedRow E G r x l by
    obtain ⟨L,_,e⟩ := old_pairs J bound (named_row_d E G r) spec
    exact ⟨L,e⟩
  intro u l
  constructor
  · intro h
    have e := (val_iff _ _ _).mpr h
    obtain ⟨t,ht⟩ := row_nonempty s e
    obtain ⟨z,y,_,_,pr⟩ := old_row s p eq e t ht
    refine ⟨⟨z,y,(iff u _ e _ _).mp (by unfold Sets.atPair; rw [← pr];exact ht)⟩,?_⟩
    intro v
    exact ((old_iff J (old_row s p eq e) l).mp rfl v).trans
      (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => iff u _ e a b)
  · rintro ⟨⟨z,y,h⟩,spec⟩
    obtain ⟨W,e,_⟩ := (steps u z y).mpr h
    have old : J.i l = W := (old_iff J (old_row s p eq e) l).mpr (fun v =>
      (spec v).trans (exists_congr fun a => exists_congr fun b =>
        and_congr_right fun _ => (iff u _ e a b).symm))
    rw [old]
    exact (val_iff _ _ _).mp e

end IU4101Chart

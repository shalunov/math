import IU4102SplitLimit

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

open IU4101PhysicalMainWindow

theorem splitTemplate (e : Earlier s h d₀ d₁ k) (pk : IU4102.succ p k)
    (on : Over s (shared (bookOf s h) d₀ d₁ k) d₀ k template)
    (anchor : N M) :
    ∃ q : N M, Siblings M.omega s.P.a s.L s.W k anchor.v q.v ∧
      Over s (shared (bookOf s h) d₀ d₁ k) d₀ k (physicalWord s.P (full s d₀ k q)) ∧
      ∀ x, Occurs s d₀ (rankIndex s.P k) template x →
        Occurs s d₀ (rankIndex s.P k) (main (full s d₀ k q)) x := by
  let u := rankIndex s.P p
  let z := rankIndex s.P k
  obtain ⟨q,sib,eq⟩ := put_code s e.here pk anchor 0 template _ (empty_rows s d₀ _)
  have valid : AvailableRecord s d₀ d₁ k q := by
    unfold AvailableRecord
    rw [eq,recordAt,lo_cp,hi_cp,lo_cp,hi_cp]
    have word := supported_word s (d:=d₀) (t:=d₁) (r:=z) (a:=template) (fun l hl =>
      ((shared_iff _ _ _ _ _).mp (on l hl)).2)
    have triple := triple_table_valid (r:=z) (empty_rows s d₀ u)
    refine ⟨_,_,_,_,_,word,⟨triple.1,?_,triple.2.2⟩,rfl⟩
    intro b hb
    rw [lo_cp] at hb
    exact (M.empty_spec b hb).elim
  have both := (successor_shared s h e.here pk e.below q).mp
    (successor_match s h e.here pk e.below valid)
  have nz : ¬ IU4102.void k := fun g => g _ (IU4103.succMem pk)
  have nl : ¬ IU4102.lim k := fun li => li.2 ⟨_,pk⟩
  have term' : term (bookOf s h) d₀ k q =
      cp (physicalLabel (full s d₀ k q)) (physicalWord s.P (full s d₀ k q)) := by
    dsimp only [term,bookOf,lowerView]
    rw [ite_eq_right nz,ite_eq_right nl]
  have over : Over s (shared (bookOf s h) d₀ d₁ k) d₀ k (hi (term (bookOf s h) d₀ k q)) := both
  rw [term',hi_cp] at over
  exact ⟨q,sib,over,fun _ o =>
    occurs_semantic s (realize_code_fields s (full_ranks s e.here pk d₀ q) eq).2.1 o⟩

theorem mainContained {q : N M} (x : M.obj) (o : Occurs s d₀ r (main q) x) :
    Occurs s d₀ r (physicalWord s.P q) x := by
  obtain ⟨l,hl,le⟩ := o
  obtain ⟨shift,rd⟩ := main_as_actual_block s.P q
  exact ⟨_,(rd l hl).1,by rw [(rd l hl).2]; exact le⟩

abbrev splitRequests {i : M.obj} (d p : M.obj) (w down : N M) :=
  requests (classLow s h d p (slots w (rankIndex s.P p))) (classHigh s d i 0) down 0

theorem splitLowerTests (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ k) (pk : IU4102.succ p k) (ki : IU4102.succ k i) (w : N M) :
    ∃ L, Over s (shared (bookOf s h) d₀ d₁ k) d₀ k L ∧ ∀ q : N M,
      (∀ x, Occurs s d₀ (rankIndex s.P k) L x →
        Occurs s d₀ (rankIndex s.P k) (main (full s d₀ k q)) x) →
      ∀ down, Separated (physicalDemands s.P s.T s.B s.C s.E d₀ (full s d₀ k q)
        (splitRequests s h (i:=i) d₀ p w down)) := by
  have target : ClassTargets s h (alphabet (bookOf s h) d₀ p) (shared (bookOf s h) d₀ d₁ k)
      d₀ p k i (slots w (rankIndex s.P p)) 0 :=
    ⟨fun _ _ => over_alphabet s h _ _ _,fun _ _ => slots_distinct,
      fun x hx => (lt0 x (lo_zero ▸ hx)).elim,fun x _ hx => (lt0 x (lo_zero ▸ hx)).elim⟩
  have markers (a : N M) (ha : M.mem (symbolAt s.P s.B s.C s.E d₀ (rankIndex s.P p) a)
      (alphabet (bookOf s h) d₀ p)) :
      M.mem (markAt s.P s.B s.C s.E d₀ (rankIndex s.P p) (rankIndex s.P k) a)
        (shared (bookOf s h) d₀ d₁ k) := by
    rw [e.below p (IU4103.succMem pk)] at ha
    obtain ⟨b,ab⟩ := (alphabet_members _ _ _ _ _ _ _).mp ha
    have pa := s.trees.height.1 _ e.here _ (IU4103.succMem pk)
    have move : MarkStep s.P (rankIndex s.P p) (rankIndex s.P k) := by
      rw [MarkStep,(rank_index_actual pa).1,(rank_index_actual e.here).1]; exact .inl pk
    exact (shared_iff _ _ _ _ _).mpr ⟨(alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩,
      (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,(marked_eq s (rank_index_actual pa).2
        (rank_index_actual e.here).2 move d₀ d₁ a b).mpr ab⟩⟩
  obtain ⟨L,good,run⟩ := class_tests s h act e.left e.here pk ki target markers
  exact ⟨L,good,fun q keep down => run _ (full_ranks s e.here pk _ q).1
    (full_ranks s e.here pk _ q).2 keep down 0⟩

#print axioms splitTemplate
#print axioms splitLowerTests
end IU4102Physical

import IU4102PlacementInFixedBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The data kept fixed even while changing the logical input plan. -/
structure FixedHardware (w a L C E W P A G K M : V) : Prop where
  spaced : SpacedLadders w a L
  words : PhysicalWordBijections w a L W
  layout : RawAddressLayout w a L W P
  parents : ∀ i Z k r m, val P i Z → (ParentCoord Z k r m ↔ PhysicalParent w a L W i k r m)
  defaults : fam A (fun i => le i a)
  codes : ∀ i x, val A i x → row C i x
  first : fam G (fun i => le i a)
  second : fam K (fun i => le i a)
  tags : ∀ i g h, val G i g → val K i h → BinaryRankTags C E i g h
  lifts : fam M (LiftRecord C a)
  reads : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z

structure FixedBank (w a L C E W P A G K M X B : V) : Prop
    extends FixedHardware w a L C E W P A G K M where
  raw : ∀ D, D ∈ X ↔ RawAddressData w a D
  family : fam B (el X)
  eval : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J

/-- Build the evaluator for designated banks. Uniqueness follows by applying
prefix locality at the entire height, including the empty height. -/
theorem designatedEvaluator (H : ZF V) {w a L C E Q W P A G K M X : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (h : FixedHardware w a L C E W P A G K M) (raw : ∀ D, D ∈ X ↔ RawAddressData w a D) :
    ∃ B, FixedBank w a L C E W P A G K M X B := by
  have exactRead (D : V) (dx : D ∈ X) :
      ∃ J, ∀ Z, RawEvaluation w C a L W A G K M P D Z ↔ Z = J := by
    have rd := (raw D).mp dx
    obtain ⟨J,run,_⟩ := typedRosterRecursion H ha addressProgram
      (addressEnvironment w C a L W A G K M P D) (by
        intro i R ia family good
        obtain ⟨f,rf,ef⟩ := addressStepTotal H hw ha lad tw h.layout rd h.defaults h.codes
          h.first h.second h.tags h.lifts h.reads i R ia family good
        exact ⟨f,rf,fun z => (addressProgramRead w C a L W A G K M P D i R z).trans (ef z)⟩)
    have ej := (rawEvaluationRec w C a L W A G K M P D J).mpr run
    refine ⟨J,fun Z => ⟨?_,fun e => e.symm ▸ ej⟩⟩
    intro ez
    have loc := actualRawPrefixLocality H hw ha lad tw h.layout rd (.inr rfl)
      h.defaults h.codes h.first h.second h.tags h.lifts h.reads ez ej (fun _ _ _ => Iff.rfl)
    exact graphValUnique H ez.1 ej.1 fun i f =>
      ⟨fun v => (loc i (typed ez.1 v).1 f).mp v,fun v => (loc i (typed ej.1 v).1 f).mpr v⟩
  obtain ⟨B,g,e⟩ := makeGraph (A := el X) (B := fun _ => True) H ⟨X,fun _ => Iff.rfl⟩
    (RawEvaluation w C a L W A G K M P)
    (ex (both (pairF 1 2 0) (rawEvaluationF 3 4 5 6 7 8 9 10 11 12 2 0)))
    (push w (push C (push a (push L (push W (push A (push G (push K (push M fun _ => P)))))))))
    (by intros; simp only [exS,andS,pairS,rawEvaluationS,push])
    (fun _ _ _ _ => trivial) exactRead
  exact ⟨B,h,raw,g,e⟩

structure FixedDiagram (w a L C E Q W P A G K M X B F' R Y q O : V) : Prop
    extends FixedBank w a L C E W P A G K M X B where
  basis : Basic w X O
  labels : RankLabels X a F'
  comparison : ∀ i D U, i ∈ a → (LabelAgree F' i D U ↔ EvaluatedMatch B E i D U)
  relations : fam R (el a)
  atRank : ∀ i D U, i ∈ a → (rel R i D U ↔ D ∈ X ∧ U ∈ X ∧ EvaluatedMatch B E i D U)
  quotient : LabelQuotient X Y a F' q
  classes : ∀ z, z ∈ Y ↔ cls (el X) (meet R a) z
  upper : ∀ u, le u a → ∃ T, PrefixUpperCode X C E B u T
  descends : ¬ void a → emb (el Y) (row Q a)

/-- One internally constructed carrier with all the witnesses needed by
placement, comparisons at every prefix, and the actual topology code. -/
theorem fixedDiagramExists (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O z,
      ladder w a L ∧ tower w a L C E Q ∧ z ∈ w ∧ void z ∧
      (∀ i n r, rel L i n r → TripleRank w a z r) ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O := by
  obtain ⟨L,lad,sp,z,zw,zz,tr⟩ := actualSpacedLadders H hw ha cnt
  obtain ⟨C,E,Q,tw⟩ := towerExists H hw ha lad
  obtain ⟨W,ww⟩ := actualPhysicalWordBank H hw ad ha lad sp
  obtain ⟨P,layout,pr⟩ := actualLayoutFromSpacedWords H hw ha lad sp ww
  obtain ⟨A,gA,tA⟩ := occupiedBank H hw ha lad tw
  obtain ⟨G,K,gG,gK,tags⟩ := actualBinaryTagBanks H hw ha tw lad
  obtain ⟨M,gM,eM⟩ := uniformCodeLiftBank (C := C) H hw ha lad gA
  obtain ⟨X,hX⟩ := rawAddressProduct H hw (a := a)
  have h : FixedHardware w a L C E W P A G K M := ⟨sp,ww,layout,pr,gA,tA,gG,gK,tags,gM,eM⟩
  obtain ⟨B,b⟩ := designatedEvaluator H hw ha lad tw h hX
  obtain ⟨O,_,_,_,_,_,_,topo,_,_⟩ := actualRawBasic H hw ad cnt hX
  obtain ⟨F',labs,eLabels⟩ := actualRankLabels H tw b.family b.eval
  obtain ⟨R,Y,q,gR,hq,er,ey,_⟩ := rawQuotient H labs
  have agree (i D U : V) (ia : i ∈ a) :=
    computedAgreement H ha lad tw b.eval labs eLabels (D := D) (U := U) ia
  have upper := actualAllPrefixUpperMaps H hw ha lad tw (allTripleOmegaSlots H hw ha lad zz tr)
    cnt b.family (by
      intro D J dj
      have ev := ((b.eval D J).mp dj).2
      exact ⟨ev.1,fun i f v => (ev.2 i f (typed ev.1 v).1 v).choose_spec.2.1⟩)
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,lad,tw,zw,zz,tr,b,topo,labs,agree,gR,
    ?_,hq,ey,upper,?_⟩
  · intro i D U ia
    exact (er i D U ia).trans (and_congr_right fun _ => and_congr_right fun _ => agree i D U ia)
  · intro pa
    obtain ⟨f,hf⟩ := upper a (.inr rfl)
    exact descendRawUpper H ha pa lad tw hq hf fun D U =>
      forall_congr' fun i => imp_congr_right fun ia => agree i D U ia

end IU4102.Native

import IUPrintedLegalFiniteStageInfrastructureStock

universe u v

namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

/-- Explicit permutation readings on the common-prefix/two-suffix pair.
    No common-at-k roster, common class, or PairWindowSpec is present. -/
abbrev PairCode (a : Ordinal.{u}) := Bool→Rank a→(ℕ→ℕ)×(ℕ→ℕ)

def Legal {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) (c : PairCode a) : Prop :=
  (∀ s r i, (c s r).2 ((c s r).1 i) = i) ∧
  (∀ s r j, (c s r).1 ((c s r).2 j) = j) ∧
  (∀ s r t i j, ∃ F : RawReindexing D, F.perm r i=(c s r).1 i ∧ F.perm t j=(c s t).1 j) ∧
  (∀ r : Rank a, r.1<k → ∀ i, (c false r).1 i=(c true r).1 i)

abbrev Space {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :=
  ↥{c : PairCode a | Legal D k c}

private theorem forward_continuous {a : Ordinal.{u}} (s : Bool) (r : Rank a) (i : ℕ) :
    Continuous (fun c : PairCode a => (c s r).1 i) :=
  (continuous_apply i).comp (continuous_fst.comp ((continuous_apply r).comp (continuous_apply s)))

private theorem backward_continuous {a : Ordinal.{u}} (s : Bool) (r : Rank a) (j : ℕ) :
    Continuous (fun c : PairCode a => (c s r).2 j) :=
  (continuous_apply j).comp (continuous_snd.comp ((continuous_apply r).comp (continuous_apply s)))

theorem legal_isClosed {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :
    IsClosed {c : PairCode a | Legal D k c} := by
  let A (s : Bool) (r : Rank a) (i : ℕ) := {c : PairCode a | (c s r).2 ((c s r).1 i)=i}
  let B (s : Bool) (r : Rank a) (j : ℕ) := {c : PairCode a | (c s r).1 ((c s r).2 j)=j}
  let C (s : Bool) (r t : Rank a) (i j : ℕ) :=
    {c : PairCode a | ∃ F : RawReindexing D, F.perm r i=(c s r).1 i ∧ F.perm t j=(c s t).1 j}
  let E (r : {r : Rank a // r.1<k}) (i : ℕ) :=
    {c : PairCode a | (c false r.val).1 i=(c true r.val).1 i}
  have he : {c : PairCode a | Legal D k c} =
      (⋂ s,⋂ r,⋂ i,A s r i) ∩ (⋂ s,⋂ r,⋂ i,B s r i) ∩
        (⋂ s,⋂ r,⋂ t,⋂ i,⋂ j,C s r t i j) ∩ (⋂ r,⋂ i,E r i) := by
    ext c
    simp only [Legal,mem_ofPred_eq,mem_inter_iff,mem_iInter,A,B,C,E,Subtype.forall]
    tauto
  rw [he]
  refine (((isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun i => ?_).inter
    (isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun j => ?_)).inter
    (isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun t =>
      isClosed_iInter fun i => isClosed_iInter fun j => ?_)).inter
    (isClosed_iInter fun r => isClosed_iInter fun i => ?_)
  · exact isClosed_eq (continuous_natSwitch (forward_continuous s r i) (backward_continuous s r))
      continuous_const
  · exact isClosed_eq (continuous_natSwitch (backward_continuous s r j) (forward_continuous s r))
      continuous_const
  · let T := {u : ℕ×ℕ | ∃ F : RawReindexing D,F.perm r i=u.1 ∧ F.perm t j=u.2}
    exact (isClosed_discrete T).preimage
      ((forward_continuous s r i).prodMk (forward_continuous s t j))
  · exact isClosed_eq (forward_continuous false r.val i) (forward_continuous true r.val i)

theorem space_polish {a : Ordinal.{u}} [Countable (Rank a)] (D : DiagramSpec a) (k : Ordinal.{u}) :
    PolishSpace (Space D k) := by
  let _ : PolishSpace Bool := by
    let f : Bool→ℕ := fun x => if x then 1 else 0
    have cf : Continuous f := continuous_of_discreteTopology
    have hf : Injective f := by intro x y h; cases x <;> cases y <;> simp_all [f]
    exact (cf.isClosedEmbedding hf).polishSpace
  have hp : PolishSpace (∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := by
    let _ (_ : Rank a) : PolishSpace ((ℕ→ℕ)×(ℕ→ℕ)) := inferInstance
    have h₁ : SecondCountableTopology (∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := inferInstance
    have h₂ : IsCompletelyMetrizableSpace (∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := inferInstance
    constructor
  have : PolishSpace (PairCode a) := by
    let _ (_ : Bool) : PolishSpace (∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := hp
    have h₁ : SecondCountableTopology (∀ _ : Bool,∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := inferInstance
    have h₂ : IsCompletelyMetrizableSpace (∀ _ : Bool,∀ _ : Rank a,(ℕ→ℕ)×(ℕ→ℕ)) := inferInstance
    constructor
  exact (legal_isClosed D k).polishSpace

def read {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (c : Space D k) (s : Bool) : RawReindexing D :=
  RawReindexing.ofTwoPointCompletions
    (fun r => ⟨(c.val s r).1,(c.val s r).2,c.property.1 s r,c.property.2.1 s r⟩)
    (c.property.2.2.1 s)

def write {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (F : Bool→RawReindexing D)
    (hF : ∀ r : Rank a,r.1<k → (F false).perm r=(F true).perm r) : Space D k :=
  ⟨fun s r => ((F s).perm r,((F s).perm r).symm),
    fun s r i => ((F s).perm r).symm_apply_apply i,
    fun s r i => ((F s).perm r).apply_symm_apply i,
    fun s _ _ _ _ => ⟨F s,rfl,rfl⟩,
    fun r hr i => congrArg (fun p : ℕ≃ℕ => p i) (hF r hr)⟩

theorem read_agreesBelow {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (c : Space D k) (r : Rank a) (hr : r.1<k) :
    (read c false).perm r=(read c true).perm r :=
  Equiv.ext (c.property.2.2.2 r hr)

private theorem entry_agreesBelow {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (F G : RawReindexing D) (h : ∀ r : Rank a, r.1<k → F.perm r=G.perm r)
    (r : Rank a) (hr : r.1<k) (s : Shape r) (e : D.shape r=s) (x : s.Entry) :
    F.entry r s e x=G.entry r s e x := by
  cases s with
  | base => rfl
  | successor p hp q =>
    simp only [RawReindexing.entry,h p.1 (p.2.trans hr)]
  | limit hl ladder code =>
    change F.paths r hl ladder code e x=G.paths r hl ladder code e x
    rw [F.path_eq_rankPermutationPath,G.path_eq_rankPermutationPath]
    funext n
    simp only [rankPermutationPath,h (ladder n).1 ((ladder n).2.trans hr)]

theorem mapped_raw_prefix_same {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (F G : RawReindexing D)
    (h : ∀ r : Rank a,r.1<k → F.perm r=G.perm r) (r : Rank a) (hr : r.1<k) :
    F.map p.left r=G.map p.right r := by
  funext i
  change F.entry r _ rfl (p.left r ((F.perm r).symm i)) =
    G.entry r _ rfl (p.right r ((G.perm r).symm i))
  rw [p.prefix_same r hr,h r hr,entry_agreesBelow F G h r hr]

def pairOfDiagrams {a : Ordinal.{u}} {D : DiagramSpec a} (k : Ordinal.{u})
    (x y : Diagram D) : IndependentPairData D k :=
  ((rawPrefixSuffix D k x).1,(rawPrefixSuffix D k x).2,(rawPrefixSuffix D k y).2)

theorem pairOfDiagrams_left {a : Ordinal.{u}} {D : DiagramSpec a} (k : Ordinal.{u})
    (x y : Diagram D) : (pairOfDiagrams k x y).left=x :=
  (rawPrefixSuffix D k).symm_apply_apply x

theorem pairOfDiagrams_right {a : Ordinal.{u}} {D : DiagramSpec a} (k : Ordinal.{u})
    (x y : Diagram D) (h : ∀ r : Rank a,r.1<k → x r=y r) : (pairOfDiagrams k x y).right=y := by
  have e : (rawPrefixSuffix D k x).1=(rawPrefixSuffix D k y).1 :=
    funext (fun r => h r.val r.property)
  change (rawPrefixSuffix D k).symm ((rawPrefixSuffix D k x).1,(rawPrefixSuffix D k y).2)=y
  rw [e]
  exact (rawPrefixSuffix D k).symm_apply_apply y

def act {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}} (p : IndependentPairData D k)
    (c : Space D k) : IndependentPairData D k :=
  pairOfDiagrams k ((read c false).map p.left) ((read c true).map p.right)

theorem act_left {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}} (p : IndependentPairData D k)
    (c : Space D k) : (act p c).left=(read c false).map p.left :=
  pairOfDiagrams_left k _ _

theorem act_right {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}} (p : IndependentPairData D k)
    (c : Space D k) : (act p c).right=(read c true).map p.right :=
  pairOfDiagrams_right k _ _ (mapped_raw_prefix_same p _ _ (read_agreesBelow c))

theorem act_continuous {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) : Continuous (act p) := by
  have hC (s : Bool) (x : Diagram D) : Continuous (fun c : Space D k => (read c s).map x) :=
    RawReindexing.variable_map_continuous (fun c => read c s)
      (fun r i => (forward_continuous s r i).comp continuous_subtype_val)
      (fun r i => (backward_continuous s r i).comp continuous_subtype_val) _ continuous_const
  let P := (rawPrefixSuffix D k).continuous
  exact (continuous_fst.comp (P.comp (hC false p.left))).prodMk
    ((continuous_snd.comp (P.comp (hC false p.left))).prodMk
      (continuous_snd.comp (P.comp (hC true p.right))))

#print axioms legal_isClosed
#print axioms act_right
#print axioms act_continuous

abbrev DirectionSlot (a : Ordinal.{u}) := Bool×Rank a×Bool×ℕ
abbrev FiniteAssignment (a : Ordinal.{u}) := Bool×Rank a×ℕ×ℕ

/-- All discrete forward and inverse readings form one literal product. -/
def flatten {a : Ordinal.{u}} : PairCode a ≃ₜ (DirectionSlot a→ℕ) where
  toFun c z := if z.2.2.1 then (c z.1 z.2.1).2 z.2.2.2 else (c z.1 z.2.1).1 z.2.2.2
  invFun f s r := (fun i => f (s,r,false,i),fun j => f (s,r,true,j))
  left_inv c := by funext s r; exact Prod.ext rfl rfl
  right_inv c := by
    funext z
    rcases z with ⟨s,r,b,i⟩
    cases b <;> rfl
  continuous_toFun := by
    apply continuous_pi
    rintro ⟨s,r,b,i⟩
    cases b
    · exact forward_continuous s r i
    · exact backward_continuous s r i
  continuous_invFun := by
    apply continuous_pi
    intro s
    apply continuous_pi
    intro r
    exact (continuous_pi (fun i => continuous_apply (s,r,false,i))).prodMk
      (continuous_pi (fun j => continuous_apply (s,r,true,j)))

def assignmentOfRead {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (c : Space D k) (z : DirectionSlot a) : FiniteAssignment a :=
  if z.2.2.1 then (z.1,z.2.1,flatten c.val z,z.2.2.2)
  else (z.1,z.2.1,z.2.2.2,flatten c.val z)

def realizes {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}} (c : Space D k)
    (e : FiniteAssignment a) : Prop := (c.val e.1 e.2.1).1 e.2.2.1 = e.2.2.2

def Cylinder {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (F : Finset (FiniteAssignment a)) : Set (Space D k) :=
  {c | ∀ e∈F,realizes c e}

theorem cylinder_isOpen {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (F : Finset (FiniteAssignment a)) : IsOpen (Cylinder (D:=D) (k:=k) F) := by
  classical
  have e : Cylinder (D:=D) (k:=k) F = ⋂ e : F, {c | realizes c e.val} := by
    ext c
    simp [Cylinder]
  rw [e]
  exact isOpen_iInter_of_finite (fun e => (isOpen_discrete ({e.val.2.2.2} : Set ℕ)).preimage
    ((forward_continuous e.val.1 e.val.2.1 e.val.2.2.1).comp continuous_subtype_val))

theorem realizes_assignmentOfRead {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (c d : Space D k) (z : DirectionSlot a) :
    realizes d (assignmentOfRead c z) ↔ flatten d.val z=flatten c.val z := by
  rcases z with ⟨s,r,b,i⟩
  cases b
  · rfl
  · change (d.val s r).1 ((c.val s r).2 i)=i ↔ (d.val s r).2 i=(c.val s r).2 i
    constructor
    · intro h
      exact (congrArg ((d.val s r).2) h).symm.trans (d.property.1 s r _)
    · intro h
      rw [←h,d.property.2.1 s r i]

theorem exists_cylinder_subset_of_mem_open {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    {U : Set (Space D k)} (oU : IsOpen U) {c : Space D k} (hC : c∈U) :
    ∃ F : Finset (FiniteAssignment a), c∈Cylinder F ∧ Cylinder F⊆U := by
  classical
  obtain ⟨A,oA,eA⟩ := isOpen_induced_iff.mp oU
  have oc : IsOpen (flatten.symm ⁻¹' A) := oA.preimage flatten.symm.continuous
  have cA : c.val∈A := show c∈(Subtype.val : Space D k→PairCode a) ⁻¹' A by
    rwa [eA]
  have hf : flatten c.val∈flatten.symm ⁻¹' A := by
    change flatten.symm (flatten c.val)∈A
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨I,V,hV,sub⟩ := isOpen_pi_iff.mp oc (flatten c.val) hf
  let F := I.image (assignmentOfRead c)
  refine ⟨F,?_,?_⟩
  · intro e he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
    exact (realizes_assignmentOfRead c c z).mpr rfl
  · intro d hd
    have hd' : flatten d.val∈flatten.symm ⁻¹' A := by
      apply sub
      intro z hz
      have e := (realizes_assignmentOfRead c d z).mp (hd _ (Finset.mem_image_of_mem _ hz))
      exact e.symm ▸ (hV z hz).2
    have hdA : d.val∈A := by
      change flatten.symm (flatten d.val)∈A at hd'
      rwa [Homeomorph.symm_apply_apply] at hd'
    exact eA ▸ (show d∈(Subtype.val : Space D k→PairCode a) ⁻¹' A from hdA)

/-- The precise remaining extension demand: in every finite forward
    cylinder about every legal matching, meet each open dense target.
    The target really is the independent physical pair space. -/
def FiniteExtensionDensity {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) : Prop :=
  ∀ (U : Set (IndependentPairData D k)), IsOpen U → Dense U →
    ∀ (F : Finset (FiniteAssignment a)), (Cylinder (D:=D) (k:=k) F).Nonempty →
      ∃ c∈Cylinder F, act p c∈U

theorem reindexings_meeting_residual_of_finiteExtensionDensity
    {a : Ordinal.{u}} [Countable (Rank a)] {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (hExt : FiniteExtensionDensity p)
    {V : Set (IndependentPairData D k)} (hV : V∈residual _) :
    ∃ C : Set (Space D k), IsGδ C ∧ Dense C ∧ C⊆(act p) ⁻¹' V := by
  let _ := space_polish D k
  suffices h : (act p) ⁻¹' V∈residual (Space D k) by
    obtain ⟨C,hSub,gC,dC⟩ := mem_residual.mp h
    exact ⟨C,gC,dC,hSub⟩
  obtain ⟨A,oA,dA,cA,sub⟩ := mem_residual_iff.mp hV
  let _ : Countable A := cA.to_subtype
  have hRet (U : A) : (act p) ⁻¹' U.val∈residual (Space D k) := by
    apply residual_of_dense_open ((oA U.val U.property).preimage (act_continuous p))
    rw [dense_iff_inter_open]
    intro O oO nO
    obtain ⟨f,hf⟩ := nO
    obtain ⟨F,hF,subF⟩ := exists_cylinder_subset_of_mem_open oO hf
    obtain ⟨c,hc,hu⟩ := hExt U.val (oA U.val U.property) (dA U.val U.property) F ⟨f,hF⟩
    exact ⟨c,subF hc,hu⟩
  exact mem_of_superset (countable_iInter_mem.mpr hRet)
    (fun c hc => sub (mem_sInter.mpr (fun U hU => mem_iInter.mp hc ⟨U,hU⟩)))

#print axioms exists_cylinder_subset_of_mem_open
#print axioms reindexings_meeting_residual_of_finiteExtensionDensity

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching



namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

/-- Exactly splice the two inherited ordinary graphs along the raw prefix.
    No pair-window conventions are used in the finite compatibility test. -/
structure FinitePairGraph {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) where
  side : Bool→PrintedFiniteSingleGraph S
  shared : ∀ r : Rank a,r.1<k.1 → ∀ i j, (side false).graph r i j ↔ (side true).graph r i j

private theorem matching_graph_injective : Injective FiniteIndexMatching.graph := by
  intro C D e
  cases C
  cases D
  cases e
  rfl

private theorem localMatching_eq_of_agree {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (G H : PrintedFiniteSingleGraph S)
    (r : Rank a) (p : ℕ) (h : ∀ i j,G.graph r i j ↔ H.graph r i j) :
    G.localMatching r p=H.localMatching r p := by
  apply matching_graph_injective
  have e : (G.finite r).toFinset=(H.finite r).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset,mem_ofPred_eq]
    exact h x.1 x.2
  unfold PrintedFiniteSingleGraph.localMatching
  dsimp only
  rw [e]

theorem FinitePairGraph.complete_agreesBelow {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {k : Rank a} (G : FinitePairGraph S k)
    (r : Rank a) (hr : r.1<k.1) : (G.side false).complete.perm r=(G.side true).complete.perm r := by
  apply parentwisePrintedReindex_agrees_below S k _ r hr
  intro t ht
  funext j
  rw [localMatching_eq_of_agree _ _ t j (G.shared t ht)]

def FinitePairGraph.complete {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {k : Rank a} (G : FinitePairGraph S k) :
    Space (printedDiagramSpec S) k.1 :=
  write (fun s => (G.side s).complete) G.complete_agreesBelow

private def prefixSiblingClosure {a : Ordinal.{u}} (k : Rank a) : PrintedFiniteSiblingClosure a where
  links d e := d.rank=e.rank ∧ d.index=e.index ∧ (d.side=e.side ∨ d.rank.1<k.1)
  refl d := ⟨rfl,rfl,Or.inl rfl⟩
  trans := by
    intro d e f hd he
    exact ⟨hd.1.trans he.1,hd.2.1.trans he.2.1,by
      rcases hd.2.2 with h | h
      · rcases he.2.2 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (hd.1.symm ▸ h')
      · exact Or.inr h⟩
  sameRank h := h.1
  finite d := by
    have hf : (range (fun b : Bool => (⟨b,d.rank,d.index⟩ : PrintedRawPairSource (a:=a)))).Finite :=
      finite_range _
    refine hf.subset ?_
    intro x hx
    exact ⟨x.side,by cases x; simp_all⟩

/-- Any prescribed finite cylinder of a genuine independent pair motion
    has an ancestor-closed, prefix-glued finite graph inside it. -/
theorem finitePairGraph_from_cylinder {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (c : Space (printedDiagramSpec S) k.1)
    (T : Finset (FiniteAssignment a)) (hc : c∈Cylinder T) :
    ∃ G : FinitePairGraph S k,
      (∀ e∈T, (G.side e.1).graph e.2.1 e.2.2.1 e.2.2.2) ∧
      (∀ b r i j,(G.side b).graph r i j → (read c b).perm r i=j) := by
  let source (e : FiniteAssignment a) : PrintedRawPairSource (a:=a) := ⟨e.1,e.2.1,e.2.2.1⟩
  let K := prefixSiblingClosure k
  obtain ⟨A,hA,hOwn,hAnc⟩ := K.closeFinite S (T.toList.map source)
  let M (s : Bool) (r : Rank a) (i j : ℕ) := (⟨s,r,i⟩ : PrintedRawPairSource (a:=a))∈A ∧
    (read c s).perm r i=j
  have hS : ∀ r : Rank a,r.1<k.1 → ∀ i j,M false r i j ↔ M true r i j := by
    intro r hr i j
    have hEq := read_agreesBelow c r hr
    exact ⟨fun h => ⟨hOwn _ h.1 _ ⟨rfl,rfl,Or.inr hr⟩,hEq ▸ h.2⟩,
      fun h => ⟨hOwn _ h.1 _ ⟨rfl,rfl,Or.inr hr⟩,hEq.symm ▸ h.2⟩⟩
  have hFin (s : Bool) (r : Rank a) : {v : ℕ×ℕ | M s r v.1 v.2}.Finite := by
    let f (z : PrintedRawPairSource (a:=a)) :=
      (z.index,(read c z.side).perm z.rank z.index)
    refine (A.finite_toSet.image f).subset ?_
    rintro ⟨i,j⟩ ⟨hI,hj⟩
    exact ⟨⟨s,r,i⟩,hI,Prod.ext rfl hj⟩
  have hChildren (s : Bool) (r : Rank a) (i j : ℕ) (h : M s r i j)
      (p : ParentSpec r) (hp : (scheduleNode S r).parent=some p) :
      M s p.rank.1 (p.parent i) (p.parent j) := by
    refine ⟨hAnc _ h.1 p hp,?_⟩
    have hh : parentSpec ((printedDiagramSpec S).shape r)=some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    have he := (read c s).parent r p hh i
    rw [h.2] at he
    exact he.symm
  let G : FinitePairGraph S k :=
    ⟨fun s => ⟨M s,hFin s,fun _ _ _ _ h h' => h.2.symm.trans h'.2,
      fun r i j _ h h' => ((read c s).perm r).injective (h.2.trans h'.2.symm),hChildren s⟩,hS⟩
  refine ⟨G,fun e he => ⟨hA _ (List.mem_map.mpr ⟨e,Finset.mem_toList.mpr he,rfl⟩),hc e he⟩,
    fun _ _ _ _ h => h.2⟩

/-- Exact finite target tests for an arbitrary open subset of the literal
    independent pair chart, inherited separately from both endpoint reads. -/
theorem independent_finite_target_tests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1)) (oU : IsOpen U) (hp : p∈U) :
    ∃ W : Bool→List (PrintedRawFiniteRead L S),
      (∀ q∈W false,q.targetHolds p.left) ∧ (∀ q∈W true,q.targetHolds p.right) ∧
      ∀ x : IndependentPairData (printedDiagramSpec S) k.1,
        (∀ q∈W false,q.targetHolds x.left) → (∀ q∈W true,q.targetHolds x.right) → x∈U := by
  let D := printedDiagramSpec S
  let f : (Bool→Diagram D)→IndependentPairData D k.1 :=
    fun z => pairOfDiagrams k.1 (z false) (z true)
  have cf : Continuous f := by
    let P := (rawPrefixSuffix D k.1).continuous
    exact (continuous_fst.comp (P.comp (continuous_apply false))).prodMk
      ((continuous_snd.comp (P.comp (continuous_apply false))).prodMk
        (continuous_snd.comp (P.comp (continuous_apply true))))
  have hBack (x : IndependentPairData D k.1) :
      f (fun b => if b then x.right else x.left)=x := by
    change pairOfDiagrams k.1 x.left x.right=x
    have hL := (rawPrefixSuffix D k.1).apply_symm_apply (x.1,x.2.1)
    have hR := (rawPrefixSuffix D k.1).apply_symm_apply (x.1,x.2.2)
    change rawPrefixSuffix D k.1 x.left=(x.1,x.2.1) at hL
    change rawPrefixSuffix D k.1 x.right=(x.1,x.2.2) at hR
    rw [pairOfDiagrams,hL,hR]
  have hPre : (fun b => if b then p.right else p.left) ∈ f ⁻¹' U := by
    change f (fun b : Bool => if b then p.right else p.left)∈U
    rwa [hBack]
  obtain ⟨B,hB,hSub⟩ := printedRawPairFiniteCylinder_refine _ (oU.preimage cf) hPre
  refine ⟨fun s => (B s).targetTests S,?_,?_,?_⟩
  · simpa [hB] using (B false).targetTests_at_center S
  · simpa [hB] using (B true).targetTests_at_center S
  · intro x hx hy
    have h := hSub (show (fun b => if b then x.right else x.left)∈_ from by
      intro b
      cases b
      · exact (B false).targetTests_into_read S _ hx
      · exact (B true).targetTests_into_read S _ hy)
    change f (fun b : Bool => if b then x.right else x.left)∈U at h
    rwa [hBack] at h

#print axioms FinitePairGraph.complete_agreesBelow
#print axioms finitePairGraph_from_cylinder
#print axioms independent_finite_target_tests

def oldOrNewGraph {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a}
    (G : PrintedFiniteSingleGraph S) (r : Rank a) (i j : ℕ) (b : Prop) :
    Rank a→ℕ→ℕ→Prop :=
  fun r' i' j' => G.graph r' i' j' ∨ b ∧ r'=r ∧ i'=i ∧ j'=j

/-- Insert a genuine fresh pair once its actual physical parent is already
    matched. The Boolean branch marks where the vertex exists physically. -/
def insertOneSide {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a}
    (G : PrintedFiniteSingleGraph S) (r : Rank a) (i j : ℕ) (b : Prop)
    (hI : b → ∀ q,¬G.graph r i q) (hJ : b → ∀ q,¬G.graph r q j)
    (hP : b → ∀ par : ParentSpec r,(scheduleNode S r).parent=some par →
      G.graph par.rank.1 (par.parent i) (par.parent j)) : PrintedFiniteSingleGraph S where
  graph := oldOrNewGraph G r i j b
  finite r' := by
    refine ((G.finite r').union (finite_singleton (i,j))).subset ?_
    rintro ⟨i',j'⟩ (h|⟨_,_,rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl
  leftUnique := by
    intro r' i' j' z H Q
    rcases H with H|⟨h,rfl,rfl,rfl⟩
    · rcases Q with Q|⟨h',rfl,rfl,rfl⟩
      · exact G.leftUnique _ _ _ _ H Q
      · exact False.elim (hI h' _ H)
    · rcases Q with Q|⟨_,_,_,he⟩
      · exact False.elim (hI h _ Q)
      · exact he.symm
  rightUnique := by
    intro r' i' z j' H Q
    rcases H with H|⟨h,rfl,rfl,rfl⟩
    · rcases Q with Q|⟨h',rfl,rfl,rfl⟩
      · exact G.rightUnique _ _ _ _ H Q
      · exact False.elim (hJ h' _ H)
    · rcases Q with Q|⟨_,_,he,_⟩
      · exact False.elim (hJ h _ Q)
      · exact he.symm
  ancestor := by
    intro r' i' j' H par hh
    rcases H with H|⟨h,rfl,rfl,rfl⟩
    · exact Or.inl (G.ancestor _ _ _ H par hh)
    · exact Or.inl (hP h par hh)

def activeAt {a : Ordinal.{u}} (k r : Rank a) (b s : Bool) : Prop :=
  s=b ∨ r.1<k.1

/-- Shared-rank insertion adds the same pair on both physical copies.
    At and above k it adds only to the chosen side. -/
def FinitePairGraph.insertFresh {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a}
    {k : Rank a} (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ)
    (hI : ∀ s,activeAt k r b s → ∀ q,¬(G.side s).graph r i q)
    (hJ : ∀ s,activeAt k r b s → ∀ q,¬(G.side s).graph r q j)
    (hP : ∀ s,activeAt k r b s → ∀ par : ParentSpec r,(scheduleNode S r).parent=some par →
      (G.side s).graph par.rank.1 (par.parent i) (par.parent j)) : FinitePairGraph S k :=
  ⟨fun s => insertOneSide (G.side s) r i j (activeAt k r b s) (hI s) (hJ s) (hP s),
    fun t ht x y => by
      change ((G.side false).graph t x y ∨ activeAt k r b false ∧ t=r ∧ x=i ∧ y=j) ↔
        ((G.side true).graph t x y ∨ activeAt k r b true ∧ t=r ∧ x=i ∧ y=j)
      rw [G.shared t ht x y]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨_,he,hi,hj⟩
        have hr : r.1<k.1 := by rw [←he]; exact ht
        exact ⟨Or.inr hr,he,hi,hj⟩
      · rintro ⟨_,he,hi,hj⟩
        have hr : r.1<k.1 := by rw [←he]; exact ht
        exact ⟨Or.inr hr,he,hi,hj⟩⟩

/-- Force the finite continuations of all already matched paths in each
    actual side view. Common lower pairs are forced identically; crossing
    ladders whose continuations are past the split are independent. -/
def FinitePairGraph.forceOldPaths {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a}
    {k : Rank a} (G : FinitePairGraph S k) (B : Bool→PrintedOldPathBank.{u,u} S)
    (lo : ℕ) (top : ∀ s,(B s).index→ℕ)
    (hlo : ∀ s,(B s).separatedAt≤lo)
    (hSep : ∀ s (i : (B s).index) n,lo≤n→n≤top s i→∀ j v,¬(G.side s).graph ((B s).rung i n) j v)
    (hOld : ∀ s (i : (B s).index) n, lo=n+1 →
      (G.side s).graph ((B s).rung i n) ((B s).src i n) ((B s).tgt i n))
    (hShare : ∀ r : Rank a, r.1<k.1 → ∀ i j,
      (B false).forced lo (top false) r i j ↔ (B true).forced lo (top true) r i j) :
    FinitePairGraph S k where
  side s := (G.side s).extendForced (B s) lo (top s) (hlo s) (hSep s) (hOld s)
  shared r hr i j := or_congr (G.shared r hr i j) (hShare r hr i j)

/-- Attaching exact physical finite read certificates to the ordinary
    prefix-glued completion, separate from the preceding donor search. -/
theorem FinitePairGraph.certified_target_tests
    {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a}
    {k : Rank a} (G : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S)) (pick : Bool→Rank a→ℕ→ℕ)
    (hRead : ∀ s q, q∈W s →
      (q.reassignSource (pick s)).sourceHolds (if s then p.right else p.left))
    (hMatches : ∀ s q, q∈W s → (q.reassignSource (pick s)).respectsMatch (G.side s).graph) :
    (∀ q∈W false,q.targetHolds (act p G.complete).left) ∧
    (∀ q∈W true,q.targetHolds (act p G.complete).right) := by
  have h (s : Bool) (q : PrintedRawFiniteRead L S) (hq : q∈W s) :
      q.targetHolds ((read G.complete s).map (if s then p.right else p.left)) := by
    rw [←PrintedRawFiniteRead.reassignSource_targetHolds q (pick s)]
    refine (q.reassignSource (pick s)).forces_target _ _ (hMatches s q hq) (hRead s q hq) _ ?_
    exact (G.side s).complete_matches
  constructor
  · rw [act_left]
    simpa using h false
  · rw [act_right]
    simpa using h true

#print axioms FinitePairGraph.insertFresh
#print axioms FinitePairGraph.forceOldPaths
#print axioms FinitePairGraph.certified_target_tests

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def FinitePairGraph.Covers (G : FinitePairGraph S k) (s : Bool) (t : Rank a×ℕ) : Prop :=
  ∃ i,(G.side s).graph t.1 i t.2

def FinitePairGraph.pick (G : FinitePairGraph S k) (s : Bool) (r : Rank a) (j : ℕ) : ℕ :=
  ((G.side s).complete.perm r).symm j

def FinitePairGraph.Includes (B G : FinitePairGraph S k) : Prop :=
  ∀ s r i j,(G.side s).graph r i j → (B.side s).graph r i j

theorem FinitePairGraph.pick_eq_of_graph (G : FinitePairGraph S k) (s : Bool)
    (r : Rank a) (i j : ℕ) (h : (G.side s).graph r i j) : G.pick s r j=i :=
  (Equiv.symm_apply_eq _).mpr ((G.side s).complete_matches r i j h).symm

theorem FinitePairGraph.pick_eq_of_Includes (G B : FinitePairGraph S k) (hSub : B.Includes G)
    (s : Bool) (t : Rank a×ℕ) (h : G.Covers s t) : B.pick s t.1 t.2=G.pick s t.1 t.2 := by
  obtain ⟨i,hi⟩ := h
  exact (B.pick_eq_of_graph s _ _ _ (hSub _ _ _ _ hi)).trans
    (G.pick_eq_of_graph s _ _ _ hi).symm

def readSide (p : IndependentPairData (printedDiagramSpec S) k.1) (s : Bool) :=
  if s then p.right else p.left

/-- The state invariant: every read whose entire finite support is
    currently matched already has the desired source value. -/
def FinitePairGraph.Scored (G : FinitePairGraph S k)
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S)) : Prop :=
  ∀ s q,q∈W s → (∀ t∈q.targetSlots,G.Covers s t) →
    (q.reassignSource (G.pick s)).sourceHolds (readSide p s)

/-- Seed exact old reads on any chart refinement consistent with the
    temporary reindexing on those tests. -/
theorem FinitePairGraph.scored_of_temporary
    (G : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (h : ∀ s q,q∈W s → (∀ t∈q.targetSlots,G.Covers s t) →
      q.targetHolds ((G.side s).complete.map (readSide p s))) : G.Scored p W := by
  intro s q hq hSlots
  let F := (G.side s).complete
  refine ((q.reassignSource (G.pick s)).target_after_iff _ F ?_).mp
    ((q.reassignSource_targetHolds _ _).mpr (h s q hq hSlots))
  apply (q.reassignSource_respectsMatch _ _).mpr
  intro t _
  exact (F.perm t.1).apply_symm_apply t.2

theorem FinitePairGraph.scored_extendFromNew
    (G B : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S)) (hOld : G.Scored p W) (hSub : B.Includes G)
    (hNew : ∀ s q,q∈W s → (∀ t∈q.targetSlots,B.Covers s t) →
      ¬ (∀ t∈q.targetSlots,G.Covers s t) →
        (q.reassignSource (B.pick s)).sourceHolds (readSide p s)) : B.Scored p W := by
  intro s q hq hCover
  by_cases h : ∀ t∈q.targetSlots,G.Covers s t
  · rw [q.reassignSource_congr_onSlots _ _ (fun t ht => G.pick_eq_of_Includes B hSub s t (h t ht))]
    exact hOld s q hq h
  · exact hNew s q hq hCover h

theorem FinitePairGraph.scored_certifies
    (G : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S)) (hScore : G.Scored p W)
    (hCover : ∀ s q,q∈W s → ∀ t∈q.targetSlots,G.Covers s t) :
    (∀ q∈W false,q.targetHolds (act p G.complete).left) ∧
    (∀ q∈W true,q.targetHolds (act p G.complete).right) := by
  refine G.certified_target_tests p W G.pick (fun s q hq => hScore s q hq (hCover s q hq)) (fun s q hq => ?_)
  apply (q.reassignSource_respectsMatch _ _).mpr
  intro t ht
  obtain ⟨i,hi⟩ := hCover s q hq t ht
  exact (G.pick_eq_of_graph s _ _ _ hi).symm ▸ hi

theorem FinitePairGraph.insertFresh_includes
    (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP) :
    (G.insertFresh r b i j hI hJ hP).Includes G := by
  intro _ _ _ _ h
  exact Or.inl h

theorem FinitePairGraph.insertFresh_covers_iff
    (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (s : Bool) (t : Rank a×ℕ) :
    (G.insertFresh r b i j hI hJ hP).Covers s t ↔
      G.Covers s t ∨ activeAt k r b s ∧ t=(r,j) := by
  rcases t with ⟨d,e⟩
  constructor
  · rintro ⟨n,h|⟨h,hd,_,he⟩⟩
    · exact Or.inl ⟨n,h⟩
    · exact Or.inr ⟨h,Prod.ext hd he⟩
  · rintro (⟨n,h⟩|⟨h,he⟩)
    · exact ⟨n,Or.inl h⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨i,Or.inr ⟨h,rfl,rfl,rfl⟩⟩

/-- When one vertex is chosen, all newly enabled tests mention that
    vertex and that physical side. This is the actual local donor contract,
    not global solvability of the finite packet. -/
theorem FinitePairGraph.newRead_mentions_inserted
    (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (s : Bool) (q : PrintedRawFiniteRead L S)
    (hNow : ∀ t∈q.targetSlots,(G.insertFresh r b i j hI hJ hP).Covers s t)
    (hOld : ¬ ∀ t∈q.targetSlots,G.Covers s t) :
    activeAt k r b s ∧ (r,j)∈q.targetSlots := by
  push Not at hOld
  obtain ⟨t,ht,hUn⟩ := hOld
  obtain ⟨ha,he⟩ := ((G.insertFresh_covers_iff r b i j hI hJ hP s t).mp (hNow t ht)).resolve_left hUn
  exact ⟨ha,he ▸ ht⟩

#print axioms FinitePairGraph.scored_of_temporary
#print axioms FinitePairGraph.scored_certifies
#print axioms FinitePairGraph.newRead_mentions_inserted

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

abbrev RequestedSlot (a : Ordinal.{u}) := Bool × (Rank a × ℕ)

def slotFor (k : Rank a) (s : Bool) (t : Rank a×ℕ) : RequestedSlot a :=
  (if t.1.1<k.1 then false else s,t)

theorem FinitePairGraph.covers_shared (G : FinitePairGraph S k)
    (s : Bool) (t : Rank a×ℕ) (h : t.1.1<k.1) :
    G.Covers s t ↔ G.Covers false t := by
  cases s
  · rfl
  · unfold Covers
    exact exists_congr (fun i => (G.shared _ h i t.2).symm)

theorem FinitePairGraph.covers_slotFor (G : FinitePairGraph S k)
    (s : Bool) (t : Rank a×ℕ) :
    G.Covers (slotFor k s t).1 (slotFor k s t).2 ↔ G.Covers s t := by
  unfold slotFor
  split
  · exact (G.covers_shared s t ‹_›).symm
  · rfl

def requestedParent (S : PrintedSchedule L a) (k : Rank a) (x : RequestedSlot a) :
    Option (RequestedSlot a) :=
  ((scheduleNode S x.2.1).parent).map (fun p => slotFor k x.1 (p.rank.1,p.parent x.2.2))

theorem requestedParent_rank_lt (x y : RequestedSlot a)
    (h : requestedParent S k x=some y) : y.2.1.1<x.2.1.1 := by
  unfold requestedParent at h
  obtain ⟨t,_ht,he⟩ := Option.map_eq_some_iff.mp h
  rw [←he]
  exact t.rank.2

def RequestedParentClosed (S : PrintedSchedule L a) (k : Rank a)
    (F : Finset (RequestedSlot a)) : Prop :=
  ∀ x∈F, ∀ y, requestedParent S k x=some y → y∈F

def FinitePairGraph.ParentReady (G : FinitePairGraph S k) (x : RequestedSlot a) : Prop :=
  ∀ y, requestedParent S k x=some y → G.Covers y.1 y.2

def FinitePairGraph.missing (G : FinitePairGraph S k) (F : Finset (RequestedSlot a)) :
    Finset (RequestedSlot a) := F.filter (fun x => ¬ G.Covers x.1 x.2)

theorem FinitePairGraph.exists_ready_missing (G : FinitePairGraph S k)
    (F : Finset (RequestedSlot a)) (hF : RequestedParentClosed S k F)
    (h : (G.missing F).Nonempty) :
    ∃ x∈G.missing F, G.ParentReady x := by
  obtain ⟨x,hx,hleast⟩ := Finset.exists_min_image (G.missing F) (fun y=>y.2.1.1) h
  refine ⟨x,hx,fun y hy => ?_⟩
  have hLess := requestedParent_rank_lt x y hy
  have hY := hF x (Finset.mem_filter.mp hx).1 y hy
  by_contra hMiss
  exact (not_le_of_gt hLess) (hleast y (Finset.mem_filter.mpr ⟨hY,hMiss⟩))

theorem FinitePairGraph.missing_ssubset
    (G B : FinitePairGraph S k) (F : Finset (RequestedSlot a))
    (hSub : B.Includes G) {x : RequestedSlot a} (hx : x∈G.missing F)
    (hxB : B.Covers x.1 x.2) : B.missing F ⊂ G.missing F := by
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    obtain ⟨hF,hn⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hF, fun hOld=>hn ?_⟩
    obtain ⟨i,hi⟩ := hOld
    exact ⟨i,hSub _ _ _ _ hi⟩
  · intro e
    exact (Finset.mem_filter.mp (e.symm ▸ hx : x∈B.missing F)).2 hxB

/-- The exact finite scheduling part. The finite list is physical,
closed under real parents; no ordering on the full populations
or extra agreement between the endpoints is assumed. -/
theorem FinitePairGraph.place_finite
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (F : Finset (RequestedSlot a)) (hF : RequestedParentClosed S k F)
    (hDonor : ∀ (G : FinitePairGraph S k), G.Scored p W →
      ∀ x∈G.missing F, G.ParentReady x →
      ∃ B : FinitePairGraph S k, B.Includes G ∧ B.Scored p W ∧ B.Covers x.1 x.2)
    (G : FinitePairGraph S k) (hG : G.Scored p W) :
    ∃ B : FinitePairGraph S k, B.Includes G ∧ B.Scored p W ∧ ∀ x∈F,B.Covers x.1 x.2 := by
  classical
  generalize hn : (G.missing F).card=n
  induction n using Nat.strong_induction_on generalizing G with
  | h n IH =>
    by_cases hNone : G.missing F=∅
    · refine ⟨G,fun _ _ _ _ e=>e,hG,fun x hx=>?_⟩
      by_contra hUn
      have he : x∈G.missing F := Finset.mem_filter.mpr ⟨hx,hUn⟩
      rw [hNone] at he
      exact Finset.notMem_empty _ he
    · obtain ⟨x,hx,hReady⟩ := G.exists_ready_missing F hF (Finset.nonempty_iff_ne_empty.mpr hNone)
      obtain ⟨B,hSub,hScore,hCover⟩ := hDonor G hG x hx hReady
      have hLt : (B.missing F).card<n := hn ▸ Finset.card_lt_card (G.missing_ssubset B F hSub hx hCover)
      obtain ⟨C,hCB,hC,hAll⟩ := IH _ hLt B hScore rfl
      exact ⟨C,fun s r i j h=>hCB s r i j (hSub s r i j h),hC,hAll⟩

#print axioms FinitePairGraph.place_finite

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem slotFor_slotFor_parent (s : Bool) (r t : Rank a) (j m : ℕ)
    (h : t.1<r.1) :
    slotFor k (slotFor k s (r,j)).1 (t,m)=slotFor k s (t,m) := by
  by_cases ht : t.1<k.1
  · simp [slotFor,ht]
  · have hr : ¬ r.1<k.1 := fun e=>ht (h.trans e)
    simp [slotFor,ht,hr]

theorem exists_requestedParentClosed
    (W : Bool→List (PrintedRawFiniteRead L S)) :
    ∃ F : Finset (RequestedSlot a), RequestedParentClosed S k F ∧
      ∀ s q,q∈W s → ∀ t∈q.targetSlots,slotFor k s t∈F := by
  let Q : List (PrintedRawPairSource (a:=a)) :=
    [false,true].flatMap (fun s => (W s).flatMap (fun q =>
      q.targetSlots.map (fun t => ⟨s,t.1,t.2⟩)))
  let K : PrintedFiniteSiblingClosure a :=
    ⟨Eq,fun _=>rfl,Eq.trans,congrArg PrintedRawPairSource.rank,fun x=>by simp⟩
  obtain ⟨R,hR,_,hAnc⟩ := K.closeFinite S Q
  let conv (x : PrintedRawPairSource (a:=a)) : RequestedSlot a := slotFor k x.side (x.rank,x.index)
  refine ⟨R.image conv, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    unfold requestedParent at hy
    obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp hy
    have hp' : (scheduleNode S z.rank).parent=some p := hp
    apply Finset.mem_image.mpr
    refine ⟨⟨z.side,p.rank.1,p.parent z.index⟩,hAnc _ hz p hp',?_⟩
    rw [←he]
    exact (slotFor_slotFor_parent z.side z.rank p.rank.1 z.index (p.parent z.index) p.rank.2).symm
  · intro s q hq t ht
    refine Finset.mem_image.mpr ⟨⟨s,t.1,t.2⟩,hR _ ?_,by cases t; rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨s,by cases s <;> simp,?_⟩
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

/-- Every old path endpoint has its requested actual rung match already.
Frozen continuations establish this before other ordinary donors. -/
def FinitePairGraph.PathReady (G : FinitePairGraph S k)
    (W : Bool→List (PrintedRawFiniteRead L S)) : Prop :=
  ∀ s r hr i j n l m, PrintedRawFiniteRead.path r hr i j n l m∈W s →
    G.Covers s (r,j) → G.Covers s ((scheduleLadder L r hr n).1,m)

theorem FinitePairGraph.next_is_pathEndpoint
    (G : FinitePairGraph S k) (W : Bool→List (PrintedRawFiniteRead L S))
    (hReady : G.PathReady W)
    (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (s : Bool) (t : Rank a) (ht : IsSuccLimit t.1) (i' j' n l m : ℕ)
    (hW : PrintedRawFiniteRead.path t ht i' j' n l m ∈ W s)
    (hNow : ∀ v∈(PrintedRawFiniteRead.path t ht i' j' n l m : PrintedRawFiniteRead L S).targetSlots,
      (G.insertFresh r b i j hI hJ hP).Covers s v)
    (hOld : ¬ ∀ v∈(PrintedRawFiniteRead.path t ht i' j' n l m : PrintedRawFiniteRead L S).targetSlots,
      G.Covers s v) :
    (r,j)=(t,j') ∧ G.Covers s ((scheduleLadder L t ht n).1,m) := by
  by_cases h : G.Covers s (t,j')
  · exact False.elim (hOld (by
      intro v hv
      change v∈[(t,j'),((scheduleLadder L t ht n).1,m)] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact h
      · exact hReady s t ht i' j' n l m hW h))
  have N := (G.insertFresh_covers_iff r b i j hI hJ hP s (t,j')).mp (hNow _ (by
    simp [PrintedRawFiniteRead.targetSlots]))
  have eq := (N.resolve_left h).2.symm
  refine ⟨eq,?_⟩
  have H := (G.insertFresh_covers_iff r b i j hI hJ hP s ((scheduleLadder L t ht n).1,m)).mp
    (hNow _ (by simp [PrintedRawFiniteRead.targetSlots]))
  refine H.resolve_right (fun hR=>?_ )
  have E : (((scheduleLadder L t ht n).1 : Rank a).1)=t.1 :=
    congrArg (fun v : Rank a×ℕ => v.1.1) (hR.2.trans eq)
  exact (ne_of_lt (scheduleLadder L t ht n).2) E

theorem FinitePairGraph.insertFresh_preserves_pathReady
    (G : FinitePairGraph S k) (W : Bool→List (PrintedRawFiniteRead L S))
    (hReady : G.PathReady W) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (hBelow : ∀ s q,q∈W s → ∀ t∈q.targetSlots,t.1.1<r.1 → G.Covers s t) :
    (G.insertFresh r b i j hI hJ hP).PathReady W := by
  intro s t ht i' j' n l m hW hCov
  apply (G.insertFresh_covers_iff r b i j hI hJ hP s _).mpr
  left
  rcases (G.insertFresh_covers_iff r b i j hI hJ hP s _).mp hCov with h|⟨_,e⟩
  · exact hReady s t ht i' j' n l m hW h
  · apply hBelow s _ hW _ (by simp [PrintedRawFiniteRead.targetSlots])
    rw [congrArg (fun v : Rank a×ℕ=>v.1.1) e |>.symm]
    exact (scheduleLadder L t ht n).2

#print axioms exists_requestedParentClosed
#print axioms FinitePairGraph.next_is_pathEndpoint
#print axioms FinitePairGraph.insertFresh_preserves_pathReady

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a) (k : Rank a)

/-- A request on the other endpoint of an incident bit. The side is
part of the key unless that endpoint is in the shared raw pref. -/
abbrev LowerPort (r : Rank a) := {q : Rank a // q.1+1=r.1} × Bool × ℕ × Bool
abbrev UpperPort (r : Rank a) := {q : Rank a // r.1+1=q.1} × Bool × ℕ × Bool

def LowerPort.key {r : Rank a} (v : LowerPort r) : RequestedSlot a :=
  slotFor k v.2.1 (v.1.1,v.2.2.1)

def UpperPort.key {r : Rank a} (v : UpperPort r) : RequestedSlot a :=
  slotFor k v.2.1 (v.1.1,v.2.2.1)

def allRead (p : IndependentPairData (printedDiagramSpec S) k.1) :
    Bool→Diagram (printedDiagramSpec S) := fun s => readSide p s

/-- Generic source trial property, in actual raw readers. It is a local
extension hypothesis, not an assumed matcher, chart, or selector. -/
def OrdinaryTrials
    (p : IndependentPairData (printedDiagramSpec S) k.1) : Prop :=
  ∀ (r : Rank a) (b : Bool), (r.1<k.1 → b=false) →
    ∀ (parent : ℕ) (avoid : Finset ℕ)
      (lo : List (LowerPort r)) (hi : List (UpperPort r))
      (payload : List (ℕ×Bool)) (pref : List ℕ),
      (∀ q∈lo,activeAt k r b q.2.1) →
      (∀ q∈hi,activeAt k r b q.2.1) →
      (∀ q∈lo,∀ q'∈lo, q.key k=q'.key k → q.2.2.2=q'.2.2.2) →
      (∀ q∈hi,∀ q'∈hi, q.key k=q'.key k → q.2.2.2=q'.2.2.2) →
      (∀ q∈payload,∀ q'∈payload,q.1=q'.1→q.2=q'.2) →
      ∃ i∉avoid,
        (∀ par : ParentSpec r,(scheduleNode S r).parent=some par→par.parent i=parent) ∧
        (∀ q∈lo, occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.bit q.2.1 q.1.1 r q.1.2 i q.2.2.1)=q.2.2.2) ∧
        (∀ q∈hi, occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.bit q.2.1 r q.1.1 q.1.2 q.2.2.1 i)=q.2.2.2) ∧
        (∀ (hr : r.1=0) q, q∈payload →
          (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.base b r hr i)) q.1=q.2) ∧
        (∀ (hr : IsSuccLimit r.1) n (hn : n<pref.length),
          (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.path b r hr i)) n=pref[n]'hn)

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching

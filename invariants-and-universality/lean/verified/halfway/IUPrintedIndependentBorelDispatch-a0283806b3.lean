import IUPrintedIndependentEndpointDispatch

universe u v

namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}

theorem act_joint_continuous :
    Continuous (fun z : IndependentPairData D k × Space D k => act z.1 z.2) := by
  have H (s : Bool) (p : IndependentPairData D k→Diagram D) (hp : Continuous p) :
      Continuous (fun z : IndependentPairData D k × Space D k => (read z.2 s).map (p z.1)) := by
    refine RawReindexing.variable_map_continuous (fun z : IndependentPairData D k × Space D k => read z.2 s) ?_ ?_
      (fun z=>p z.1) (hp.comp continuous_fst)
    · intro r i
      exact (continuous_apply i).comp (continuous_fst.comp ((continuous_apply r).comp
        ((continuous_apply s).comp (continuous_subtype_val.comp continuous_snd))))
    · intro r i
      exact (continuous_apply i).comp (continuous_snd.comp ((continuous_apply r).comp
        ((continuous_apply s).comp (continuous_subtype_val.comp continuous_snd))))
  let F := (rawPrefixSuffix D k).continuous
  let A := F.comp (H false IndependentPairData.left (IndependentPairData.left_continuous D k))
  let B := F.comp (H true IndependentPairData.right (IndependentPairData.right_continuous D k))
  exact (continuous_fst.comp A).prodMk ((continuous_snd.comp A).prodMk (continuous_snd.comp B))

def readPairAssignment (c : Space D k) (z : DirectionSlot a) : FiniteAssignment a :=
  assignmentOfRead c z

def DirectionSlot.covered (z : DirectionSlot a) (F : Finset (FiniteAssignment a)) : Prop :=
  if z.2.2.1 then ∃ i,(z.1,z.2.1,i,z.2.2.2)∈F
  else ∃ j,(z.1,z.2.1,z.2.2.2,j)∈F

theorem DirectionSlot.covered_by_assignment (c : Space D k) (z : DirectionSlot a) :
    z.covered ({readPairAssignment c z} : Finset (FiniteAssignment a)) := by
  rcases z with ⟨s,r,b,i⟩
  cases b <;> simp [DirectionSlot.covered,readPairAssignment,assignmentOfRead]

theorem DirectionSlot.covered_mono (z : DirectionSlot a) {F G : Finset (FiniteAssignment a)}
    (h : F⊆G) (hF : z.covered F) : z.covered G := by
  unfold DirectionSlot.covered at *
  by_cases hb : z.2.2.1
  · rw [ite_eq_left hb] at hF ⊢
    exact hF.imp (fun _ hMem=>h hMem)
  · rw [ite_eq_right hb] at hF ⊢
    exact hF.imp (fun _ hMem=>h hMem)

theorem subset_cylinder_of_finset_subset {F G : Finset (FiniteAssignment a)} (h : F⊆G) :
    Cylinder (D:=D) (k:=k) G⊆Cylinder F := fun _ hc _ he=>hc _ (h he)

theorem exists_refining_cylinder [SecondCountableTopology (IndependentPairData D k)]
    (p : IndependentPairData D k) (U : Set (IndependentPairData D k)) (hU : IsOpen U)
    (hDense : FiniteExtensionDensityFor p U)
    (F : Finset (FiniteAssignment a)) (hF : (Cylinder (D:=D) (k:=k) F).Nonempty)
    (z : DirectionSlot a) :
    ∃ (O : Set (IndependentPairData D k)) (G : Finset (FiniteAssignment a)),
      O∈countableBasis (IndependentPairData D k) ∧ p∈O ∧
      F⊆G ∧ z.covered G ∧ (Cylinder (D:=D) (k:=k) G).Nonempty ∧
      ∀ q∈O, ∀ c∈Cylinder G,act q c∈U := by
  obtain ⟨c,hc,hd⟩ := hDense F hF
  let V := (fun z : IndependentPairData D k × Space D k=>act z.1 z.2) ⁻¹' U
  have hV := hU.preimage (act_joint_continuous (D:=D) (k:=k))
  obtain ⟨O,R,op,hp,oR,hR,hOR⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds (show (p,c)∈V from hd))
  obtain ⟨O',hO',hp',hOO⟩ := (isBasis_countableBasis (IndependentPairData D k)).exists_subset_of_mem_open hp op
  obtain ⟨H,hC,hHR⟩ := exists_cylinder_subset_of_mem_open oR hR
  refine ⟨O',((F∪H)∪{readPairAssignment c z}),hO',hp',?_ ,?_ ,⟨c,?_⟩,?_⟩
  · exact fun e h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · exact z.covered_mono (fun e h=>Finset.mem_union_right _ h) (z.covered_by_assignment c)
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact (Finset.mem_union.mp h).elim (hc e) (hC e)
    · obtain rfl := Finset.mem_singleton.mp h
      exact (realizes_assignmentOfRead c c z).mpr rfl
  · intro q hq b hb
    have hbH : b∈Cylinder H := subset_cylinder_of_finset_subset
      (F:=H) (G:=F∪H∪{readPairAssignment c z}) (fun e h=>
      Finset.mem_union_left _ (Finset.mem_union_right _ h)) hb
    exact hOR (show (q,b)∈O ×ˢ R from ⟨hOO hq,hHR hbH⟩)

#print axioms act_joint_continuous
#print axioms exists_refining_cylinder

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}

def idReindex (D : DiagramSpec a) : RawReindexing D where
  perm _ := Equiv.refl ℕ
  paths _ _ _ _ _ := Homeomorph.refl _
  parent _ _ _ _ := rfl
  path _ _ _ _ _ _ _ := rfl

structure BorelCertificateChain (p : IndependentPairData D k)
    (U : ℕ→Set (IndependentPairData D k)) where
  assignments : ℕ→Finset (FiniteAssignment a)
  valid : ∀ n,(Cylinder (D:=D) (k:=k) (assignments n)).Nonempty
  monoStep : ∀ n,assignments n⊆assignments (n+1)
  cover : ∀ z : DirectionSlot a,∃ n,z.covered (assignments n)
  score : ∀ n,∀ c∈Cylinder (assignments (n+1)),act p c∈U n

/-- Borel least-search for actual finite certificates. Fixed open
rectangles, rather than a projection over arbitrary residual
points, provide the countable Borel certificate. -/
theorem measurable_independent_certificate_chain
    {X : Type v} [MeasurableSpace X] [Countable (Rank a)] [Nonempty (Rank a)]
    [MeasurableSpace (IndependentPairData D k)] [OpensMeasurableSpace (IndependentPairData D k)]
    [SecondCountableTopology (IndependentPairData D k)]
    (p : X→IndependentPairData D k) (hp : Measurable p)
    (U : ℕ→Set (IndependentPairData D k)) (oU : ∀ n,IsOpen (U n))
    (hExt : ∀ x n,FiniteExtensionDensityFor (p x) (U n)) :
    ∃ A : ∀ x,BorelCertificateChain (p x) U,
      ∀ n e,MeasurableSet {x | e∈(A x).assignments n} := by
  let G := IndependentPairData D k
  let basis : Set (Set G) := insert univ (countableBasis G)
  let _ : Countable basis := ((countable_countableBasis G).insert _).to_subtype
  let Good := {F : Finset (FiniteAssignment a) // (Cylinder (D:=D) (k:=k) F).Nonempty}
  let _ : Countable Good := inferInstanceAs (Countable {F : Finset (FiniteAssignment a) // _})
  have hEmpty : (Cylinder (D:=D) (k:=k) ∅).Nonempty :=
    ⟨write (fun _=>idReindex D) (by intro r _h; rfl),by simp [Cylinder]⟩
  let _ : Nonempty (basis×Good) := ⟨⟨⟨univ,mem_insert _ _⟩,⟨∅,hEmpty⟩⟩⟩
  obtain ⟨code,hCode⟩ := exists_surjective_nat (basis×Good)
  obtain ⟨dire,hDire⟩ := exists_surjective_nat (DirectionSlot a)
  let O (i : ℕ) : Set G := (code i).1.val
  let F (i : ℕ) := (code i).2.val
  have oO (i : ℕ) : IsOpen (O i) := by
    rcases mem_insert_iff.mp (code i).1.property with h|h
    · change O i=univ at h
      rw [h]
      exact isOpen_univ
    · exact isOpen_of_mem_countableBasis h
  let test (n prev : ℕ) (x : X) (i : ℕ) : Prop :=
    p x∈O i ∧ F prev⊆F i ∧ (dire n).covered (F i) ∧
      ∀ y∈O i,∀ c∈Cylinder (F i),act y c∈U n
  have hTest (n prev : ℕ) (x : X) : ∃ i,test n prev x i := by
    obtain ⟨O',F',hb,hm,hF,hD,hN,hT⟩ :=
      exists_refining_cylinder (p x) (U n) (oU n) (hExt x n) (F prev) (code prev).2.property (dire n)
    obtain ⟨j,hj⟩ := hCode (⟨⟨O',mem_insert_of_mem _ hb⟩,⟨F',hN⟩⟩ : basis×Good)
    refine ⟨j,?_⟩
    simpa only [test,O,F,hj] using And.intro hm (And.intro hF (And.intro hD hT))
  have hM (n prev i : ℕ) : MeasurableSet {x | test n prev x i} := by
    let E : Prop := F prev⊆F i ∧ (dire n).covered (F i) ∧
      ∀ y∈O i,∀ c∈Cylinder (F i),act y c∈U n
    change MeasurableSet (p ⁻¹' O i ∩ {x : X | E})
    exact ((oO i).measurableSet.preimage hp).inter (MeasurableSet.const _)
  let decP (n prev : ℕ) (x : X) : DecidablePred (test n prev x) := Classical.decPred _
  let next (n : ℕ) (x : X) (prev : ℕ) := @Nat.find _ (decP n prev x) (hTest n prev x)
  have nextM (n prev : ℕ) : Measurable (fun x => next n x prev) :=
    @measurable_find X _ (test n prev) (decP n prev) (hTest n prev) (hM n prev)
  let idx (x : X) : ℕ→ℕ := Nat.rec 0 (fun n prev=>next n x prev)
  have hIdx (n : ℕ) : Measurable (fun x=>idx x n) := by
    induction n with
    | zero => exact measurable_const
    | succ n IH =>
      change Measurable (fun x=>next n x (idx x n))
      exact measurable_natSwitch IH (nextM n)
  have hStep (x : X) (n : ℕ) : test n (idx x n) x (idx x (n+1)) := @Nat.find_spec _ (decP n (idx x n) x) (hTest n (idx x n) x)
  let cert (x : X) : BorelCertificateChain (p x) U :=
    { assignments := fun n=>F (idx x n)
      valid := fun n=>(code (idx x n)).2.property
      monoStep := fun n=>(hStep x n).2.1
      cover := fun z=>by
        obtain ⟨n,hn⟩ := hDire z
        exact ⟨n+1,hn ▸ (hStep x n).2.2.1⟩
      score := fun n=>(hStep x n).2.2.2 _ (hStep x n).1 }
  refine ⟨cert,fun n e=>?_⟩
  change MeasurableSet ((fun x=>idx x n) ⁻¹' {i : ℕ | e∈F i})
  exact (Set.to_countable _).measurableSet.preimage (hIdx n)

#print axioms measurable_independent_certificate_chain

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
variable {p : IndependentPairData D k} {U : ℕ→Set (IndependentPairData D k)}

def BorelCertificateChain.rawChain (A : BorelCertificateChain p U) (s : Bool) :
    RawMatchingChain D where
  matched n r i j := (s,r,i,j)∈A.assignments n
  mono := fun {n m} h {r i j} hM => monotone_nat_of_le_succ A.monoStep h hM
  completion n := ⟨read (A.valid n).choose s,fun r i j h=>(A.valid n).choose_spec _ h⟩
  sourceCovered r i := by
    obtain ⟨n,hn⟩ := A.cover (s,r,false,i)
    exact ⟨n,hn⟩
  targetCovered r j := by
    obtain ⟨n,hn⟩ := A.cover (s,r,true,j)
    exact ⟨n,hn⟩

theorem BorelCertificateChain.finish_agreesBelow (A : BorelCertificateChain p U)
    (r : Rank a) (hr : r.1<k) :
    ((A.rawChain false).finish).perm r = ((A.rawChain true).finish).perm r := by
  apply Equiv.ext
  intro i
  obtain ⟨n,j,hj⟩ := (A.rawChain false).sourceCovered r i
  obtain ⟨m,l,hl⟩ := (A.rawChain true).sourceCovered r i
  have hj' := (A.rawChain false).finish_matches hj
  have hl' := (A.rawChain true).finish_matches hl
  let c := (A.valid (max n m)).choose
  have hJ : (read c false).perm r i=j := (A.valid (max n m)).choose_spec _
    ((A.rawChain false).mono (le_max_left _ _) hj)
  have hL : (read c true).perm r i=l := (A.valid (max n m)).choose_spec _
    ((A.rawChain true).mono (le_max_right _ _) hl)
  rw [hj',hl',←hJ,←hL,read_agreesBelow c r hr]

def BorelCertificateChain.motion (A : BorelCertificateChain p U) : Space D k :=
  write (fun s=>(A.rawChain s).finish) A.finish_agreesBelow

theorem BorelCertificateChain.motion_mem (A : BorelCertificateChain p U) (n : ℕ) :
    A.motion∈Cylinder (A.assignments n) := by
  intro e he
  exact (A.rawChain e.1).finish_matches (n:=n) he

theorem BorelCertificateChain.motion_hits (A : BorelCertificateChain p U) (n : ℕ) :
    act p A.motion ∈ U n := A.score n _ (A.motion_mem (n+1))

theorem BorelCertificateChain.family_motion_measurable
    {X : Type v} [MeasurableSpace X] [Countable (Rank a)]
    (p : X→IndependentPairData D k) (U : ℕ→Set (IndependentPairData D k))
    (A : ∀ x,BorelCertificateChain (p x) U)
    (hM : ∀ n e,MeasurableSet {x | e∈(A x).assignments n}) :
    Measurable (fun x=>(A x).motion) := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr (fun s=>measurable_pi_iff.mpr (fun r=>?_) )
  apply Measurable.prodMk
  · refine measurable_pi_iff.mpr (fun i=>measurable_to_countable' (fun j=>?_))
    have e : {x | ((A x).rawChain s).finish.perm r i=j} =
        ⋃ n, {x | (s,r,i,j)∈(A x).assignments n} := by
      ext x
      exact (((A x).rawChain s).finish_perm_iff r i j).trans (by simp [BorelCertificateChain.rawChain])
    change MeasurableSet {x | ((A x).rawChain s).finish.perm r i=j}
    rw [e]
    exact MeasurableSet.iUnion (fun n=>hM n (s,r,i,j))
  · refine measurable_pi_iff.mpr (fun j=>measurable_to_countable' (fun i=>?_))
    have e : {x | (((A x).rawChain s).finish.perm r).symm j=i} =
        ⋃ n, {x | (s,r,i,j)∈(A x).assignments n} := by
      ext x
      exact (((A x).rawChain s).finish_symm_iff r i j).trans (by simp [BorelCertificateChain.rawChain])
    change MeasurableSet {x | (((A x).rawChain s).finish.perm r).symm j=i}
    rw [e]
    exact MeasurableSet.iUnion (fun n=>hM n (s,r,i,j))

/-- Borel family clause for literal independent matching: one joint
map to the actual closed space of index bijections, not just
separately measurable maximizing labels. -/
theorem independent_reindex_Borel_family
    {X : Type v} [MeasurableSpace X] [Countable (Rank a)] [Nonempty (Rank a)]
    [MeasurableSpace (IndependentPairData D k)] [OpensMeasurableSpace (IndependentPairData D k)]
    [SecondCountableTopology (IndependentPairData D k)]
    (p : X→IndependentPairData D k) (hp : Measurable p)
    (U : ℕ→Set (IndependentPairData D k)) (oU : ∀ n,IsOpen (U n))
    (hExt : ∀ x n,FiniteExtensionDensityFor (p x) (U n))
    (V : Set (IndependentPairData D k)) (hV : (⋂n,U n)⊆V) :
    ∃ M : X→Space D k,Measurable M ∧ ∀ x,act (p x) (M x)∈V := by
  obtain ⟨A,hA⟩ := measurable_independent_certificate_chain p hp U oU hExt
  exact ⟨fun x=>(A x).motion,BorelCertificateChain.family_motion_measurable p U A hA,
    fun x=>hV (mem_iInter.mpr ((A x).motion_hits))⟩

/-- Literal Borel-family specialization on the printed independent
tower, with the original named local extension and path conditions. -/
theorem printed_independent_reindex_Borel_family
    {X : Type v} [MeasurableSpace X] [Countable (Rank a)]
    {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    (p : X→IndependentPairData (printedDiagramSpec S) k.1) (hp : Measurable p)
    (gap : PrintedWidthTwo (L:=L) a)
    (hDistinct : ∀ x,WholeTreePathsDistinct (p x)) (hTrial : ∀ x,OrdinaryTrials S k (p x))
    (U : ℕ→Set (IndependentPairData (printedDiagramSpec S) k.1)) (oU : ∀ n,IsOpen (U n))
    (hBottom : ∀ x n,FiniteBottomSectionsFor (p x) (U n))
    (V : Set (IndependentPairData (printedDiagramSpec S) k.1)) (hV : (⋂ n,U n)⊆V) :
    ∃ M : X→Space (printedDiagramSpec S) k.1, Measurable M ∧ ∀ x,act (p x) (M x)∈V := by
  let _ : Nonempty (Rank a) := ⟨k⟩
  let _ := rawPrefixPolish (printedDiagramSpec S) k.1
  let _ := rawSuffixPolish (printedDiagramSpec S) k.1
  let _ (r : Rank a) : PolishSpace ((printedDiagramSpec S).shape r).Entry := shapeEntryPolish _
  let _ (r : Rank a) : BorelSpace ((printedDiagramSpec S).shape r).Entry := by
    cases (printedDiagramSpec S).shape r <;> infer_instance
  let _ : BorelSpace (RawPrefix (printedDiagramSpec S) k.1) := inferInstanceAs
    (BorelSpace (∀ r : {r : Rank a // r.1<k.1}, ℕ→((printedDiagramSpec S).shape r.1).Entry))
  let _ : BorelSpace (RawSuffix (printedDiagramSpec S) k.1) := inferInstanceAs
    (BorelSpace (∀ r : {r : Rank a // ¬ r.1<k.1}, ℕ→((printedDiagramSpec S).shape r.1).Entry))
  let _ : BorelSpace (IndependentPairData (printedDiagramSpec S) k.1) :=
    inferInstanceAs (BorelSpace (RawPrefix _ _ × RawSuffix _ _ × RawSuffix _ _))
  exact independent_reindex_Borel_family p hp U oU (fun x n=>
    independent_finiteExtensionDensityFor (p x) gap (hDistinct x) (hTrial x) (U n) (oU n) (hBottom x n)) V hV

#print axioms printed_independent_reindex_Borel_family

#print axioms independent_reindex_Borel_family

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching

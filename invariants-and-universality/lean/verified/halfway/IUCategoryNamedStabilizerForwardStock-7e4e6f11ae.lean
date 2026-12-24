import IUAnalyticBairePullback
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import IUOrdinalConditionalSpine
import Mathlib.Topology.Baire.Lemmas

namespace InvariantsUniversality.Chapter4.CategoryAlgebra
open Set Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

def RegularOpen (X : Type*) [TopologicalSpace X] :=
  {U : Set X // interior (closure U)=U}

instance {X : Type*} [TopologicalSpace X] : PartialOrder (RegularOpen X) :=
  inferInstanceAs (PartialOrder {U : Set X // interior (closure U)=U})

variable {X : Type*} [TopologicalSpace X]

theorem RegularOpen.isOpen (U : RegularOpen X) : IsOpen U.val :=
  U.2 ▸ isOpen_interior

def regularize (U : Set X) : RegularOpen X :=
  ⟨interior (closure (interior U)),interior_closure_idem⟩

def regularizeOpen (U : Set X) : RegularOpen X :=
  ⟨interior (closure U),interior_closure_idem⟩

theorem regularizeOpen_eventuallyEq {U : Set X} (hU : IsOpen U) :
    (regularizeOpen U).val =ᵇ U := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [Filter.eventuallyEqSet_iff.mp (closure_residualEq hU.isLocallyClosed)] with x hx
  exact ⟨fun h=>hx.mp (interior_subset h),
    fun h=>hU.subset_interior_iff.mpr subset_closure h⟩

theorem RegularOpen.subset_iff_residualSub [BaireSpace X] (U V : RegularOpen X) :
    U ≤ V ↔ ∀ᵇ x,x∈U.val → x∈V.val := by
  refine ⟨fun h=>Eventually.of_forall (fun _ hx=>h hx),?_⟩
  intro h
  have hm : IsMeagre (U.val \ closure V.val) := by
    apply Filter.mem_of_superset h
    intro x hx hbad
    exact hbad.2 (subset_closure (hx hbad.1))
  have ho : IsOpen (U.val \ closure V.val) := U.isOpen.sdiff isClosed_closure
  have hu : U.val ⊆ closure V.val := by
    intro x hx
    by_contra hn
    exact not_isMeagre_of_isOpen ho ⟨x,hx,hn⟩ hm
  exact (V.2 ▸ U.isOpen.subset_interior_iff.mpr hu : U.val ⊆ V.val)

theorem RegularOpen.eq_iff_residualEq [BaireSpace X] (U V : RegularOpen X) :
    U=V ↔ U.val =ᵇ V.val := by
  refine ⟨fun e=>by rw [e],?_⟩
  intro h
  have he := Filter.eventuallyEqSet_iff.mp h
  exact le_antisymm ((U.subset_iff_residualSub V).mpr (he.mono fun _ h=>h.mp))
    ((V.subset_iff_residualSub U).mpr (he.mono fun _ h=>h.mpr))

/-- Literal regular open representatives of Baire sets: existence
uses the category hull, uniqueness is inclusion in both directions. -/
theorem existsUnique_regularOpen [BaireSpace X] {A : Set X} (hA : BaireMeasurableSet A) :
    ∃! U : RegularOpen X,U.val =ᵇ A := by
  obtain ⟨V,hV,heq⟩ := hA.residualEq_isOpen
  let U := regularizeOpen V
  have hu : U.val =ᵇ A := (regularizeOpen_eventuallyEq hV).trans heq.symm
  exact ⟨U,hu,fun W hw=>(W.eq_iff_residualEq U).mpr (hw.trans hu.symm)⟩

/-- The usual complete lattice supremum in the literal inclusion
order, valid for any family of regular open subsets. -/
def regularSup (S : Set (RegularOpen X)) : RegularOpen X :=
  regularizeOpen (⋃ U : S,U.val.val)

theorem regularSup_isLUB (S : Set (RegularOpen X)) : IsLUB S (regularSup S) := by
  let A := ⋃ U : S,U.val.val
  have oA : IsOpen A := isOpen_iUnion (fun U=>U.val.isOpen)
  constructor
  · intro U hU
    exact (subset_iUnion (fun U : S=>U.val.val) ⟨U,hU⟩).trans
      (oA.subset_interior_iff.mpr subset_closure)
  · intro V hV
    show interior (closure A) ⊆ V.val
    rw [←V.2]
    apply interior_mono
    apply closure_mono
    exact iUnion_subset (fun U : S=>hV U.2)

def regularInf (S : Set (RegularOpen X)) : RegularOpen X :=
  ⟨interior (⋂ U : S,U.val.val),by
    let A := ⋂ U : S,U.val.val
    have hi : interior (closure (interior A)) ⊆ A := by
      apply subset_iInter
      intro U
      have h := interior_mono (closure_mono
        (interior_subset.trans (iInter_subset (fun U : S=>U.val.val) U)))
      exact U.val.2 ▸ h
    exact subset_antisymm (isOpen_interior.subset_interior_iff.mpr hi)
      (isOpen_interior.subset_interior_iff.mpr subset_closure)⟩

theorem regularInf_isGLB (S : Set (RegularOpen X)) : IsGLB S (regularInf S) := by
  constructor
  · intro U hU
    exact interior_subset.trans (iInter_subset (fun U : S=>U.val.val) ⟨U,hU⟩)
  · intro V hV
    exact V.isOpen.subset_interior_iff.mpr (subset_iInter fun U : S=>hV U.2)

#print axioms existsUnique_regularOpen
#print axioms regularSup_isLUB
#print axioms regularInf_isGLB
end
end InvariantsUniversality.Chapter4.CategoryAlgebra

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.AnalyticBaire
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- For any analytic relation, one actual Borel witness on its domain
outside a single meager set. The source is the original Polish topology. -/
theorem analytic_category_borel_selection {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {E : Set (X × Y)} (hE : AnalyticSet E) :
    ∃ f : X → Y, Measurable f ∧ ∀ᵇ x, (∃ y, (x,y) ∈ E) → (x,f x) ∈ E := by
  classical
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨g,hg,rfl⟩
  · exact ⟨fun _ => Classical.choice ‹Nonempty Y›,measurable_const,Eventually.of_forall (by simp)⟩
  let cylinder (n : ℕ) (p : Fin n → ℕ) := {u : ℕ → ℕ | ∀ i : Fin n, u i = p i}
  let C (n : ℕ) (p : Fin n → ℕ) := (Prod.fst ∘ g) '' cylinder n p
  have ha (n : ℕ) (p : Fin n → ℕ) : AnalyticSet (C n p) := by
    have hC : IsClosed (cylinder n p) := by
      rw [show cylinder n p = ⋂ i : Fin n, {u : ℕ → ℕ | u i = p i} by ext u; simp [cylinder]]
      exact isClosed_iInter fun i => isClosed_eq (continuous_apply (i : ℕ)) continuous_const
    exact hC.measurableSet.analyticSet.image_of_continuous (continuous_fst.comp hg)
  have hb (n : ℕ) (p : Fin n → ℕ) :
      ∃ B, MeasurableSet B ∧ ∀ᵇ x, x ∈ B ↔ x ∈ C n p := by
    obtain ⟨B,hB,hEq⟩ := (analytic_baire (ha n p)).residualEq_isOpen
    exact ⟨B,hB.measurableSet,Filter.eventuallyEqSet_iff.mp hEq.symm⟩
  choose B mB hB using hb
  have hFull : ∀ᵇ x, ∀ n p, x ∈ B n p ↔ x ∈ C n p :=
    eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr (hB n)
  let R (n : ℕ) (p : Fin n → ℕ) (x : X) (i : ℕ) :=
    x ∈ B (n+1) (Fin.snoc p i) ∨
      (i = 0 ∧ x ∉ ⋃ j : ℕ, B (n+1) (Fin.snoc p j))
  have hR (n : ℕ) (p : Fin n → ℕ) (x : X) : ∃ i, R n p x i := by
    by_cases h : x ∈ ⋃ j : ℕ, B (n+1) (Fin.snoc p j)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let next (n : ℕ) (q : X × (Fin n → ℕ)) := Nat.find (hR n q.2 q.1)
  have mNext (n : ℕ) : Measurable (next n) := by
    apply measurable_find
    intro j
    have hset : {q : X × (Fin n → ℕ) | R n q.2 q.1 j} =
        ⋃ p : Fin n → ℕ, {x : X | R n p x j} ×ˢ {p} := by
      ext q
      constructor
      · intro h
        exact mem_iUnion.2 ⟨q.2,h,rfl⟩
      · rintro h
        obtain ⟨p,hx,hp⟩ := mem_iUnion.1 h
        have hp' : q.2 = p := hp
        change R n q.2 q.1 j
        rwa [hp']
    rw [hset]
    apply MeasurableSet.iUnion
    intro p
    refine MeasurableSet.prod ?_ (measurableSet_singleton p)
    by_cases h : j = 0
    · rw [show {x : X | R n p x j} = B (n+1) (Fin.snoc p j) ∪
          (⋃ i : ℕ, B (n+1) (Fin.snoc p i))ᶜ by ext x; simp [R,h]]
      exact (mB (n+1) (Fin.snoc p j)).union
        (MeasurableSet.iUnion fun i : ℕ => mB (n+1) (Fin.snoc p i)).compl
    · rw [show {x : X | R n p x j} = B (n+1) (Fin.snoc p j) by ext x; simp [R,h]]
      exact mB (n+1) (Fin.snoc p j)
  let P : ∀ n : ℕ, X → Fin n → ℕ := fun n =>
    Nat.rec (motive := fun n => X → Fin n → ℕ) (fun _ _ => 0)
      (fun n f x => Fin.snoc (f x) (next n (x,f x))) n
  have mP (n : ℕ) : Measurable (P n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      apply measurable_pi_iff.2
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change Measurable (fun x => Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) (Fin.last n))
        simp only [Fin.snoc_last]
        exact (mNext n).comp (measurable_id.prodMk ih)
      · change Measurable (fun x => Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) i.castSucc)
        simp only [Fin.snoc_castSucc]
        exact measurable_pi_iff.1 ih i
  let f (x : X) (n : ℕ) := P (n+1) x (Fin.last n)
  have mf : Measurable f := measurable_pi_iff.2 fun n => measurable_pi_iff.1 (mP (n+1)) _
  have heq (x : X) (n : ℕ) : ∀ i : Fin n, P n x i = f x i := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases rfl (fun j => ?_) i
      change Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) j.castSucc = f x j.castSucc
      simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using ih j
  refine ⟨fun x => (g (f x)).2, (continuous_snd.comp hg).measurable.comp mf,?_⟩
  filter_upwards [hFull] with x hGood hx
  obtain ⟨y,u,hu⟩ := hx
  have hP (n : ℕ) : x ∈ C n (P n x) := by
    induction n with
    | zero =>
      exact ⟨u,fun i => Fin.elim0 i,congrArg Prod.fst hu⟩
    | succ n ih =>
      obtain ⟨a,ha,hxₐ⟩ := ih
      have hm : x ∈ ⋃ j : ℕ, B (n+1) (Fin.snoc (α := fun _ => ℕ) (P n x) j) := by
        refine mem_iUnion.2 ⟨a n,(hGood _ _).2 ⟨a,?_,hxₐ⟩⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.val_last,Fin.snoc_last]
        · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using ha j
      have hs : R n (P n x) x (next n (x,P n x)) := Nat.find_spec (hR n (P n x) x)
      change x ∈ C (n+1) (Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)))
      exact (hGood _ _).1 (hs.elim id (fun hj => (hj.2 hm).elim))
  have hExists (n : ℕ) : ∃ a : ℕ → ℕ, a ∈ cylinder n (P n x) ∧ (g a).1 = x := hP n
  choose a ha hxₐ using hExists
  have hLim : Tendsto a atTop (𝓝 (f x)) := by
    apply tendsto_pi_nhds.2
    intro j
    apply Tendsto.congr' _ (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x j) atTop (𝓝 (f x j)))
    filter_upwards [eventually_gt_atTop j] with n hn
    exact ((ha n ⟨j,hn⟩).trans (heq x n ⟨j,hn⟩)).symm
  have hg₁ := (continuous_fst.comp hg).tendsto (f x)
  have ha₀ : Tendsto (fun n => (g (a n)).1) atTop (𝓝 x) := by
    simpa only [hxₐ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  exact ⟨f x,Prod.ext (tendsto_nhds_unique (hg₁.comp hLim) ha₀) rfl⟩

#print axioms analytic_category_borel_selection

end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Canonical Boolean truth value of an actual Baire predicate. -/
def categoryTruth [BaireSpace X] (A : Set X) (hA : BaireMeasurableSet A) : RegularOpen X :=
  (existsUnique_regularOpen hA).exists.choose

theorem categoryTruth_reads [BaireSpace X] (A : Set X) (hA : BaireMeasurableSet A) :
    (categoryTruth A hA).val =ᵇ A :=
  (existsUnique_regularOpen hA).exists.choose_spec

theorem categoryTruth_le_iff [BaireSpace X] {A D : Set X}
    (hA : BaireMeasurableSet A) (hD : BaireMeasurableSet D) :
    categoryTruth A hA ≤ categoryTruth D hD ↔ ∀ᵇ x, x∈A → x∈D := by
  rw [RegularOpen.subset_iff_residualSub]
  have ha := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads A hA)
  have hd := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads D hD)
  constructor
  · intro h
    filter_upwards [h,ha,hd] with x hx ha' hd'
    exact fun hAx => hd'.1 (hx (ha'.2 hAx))
  · intro h
    filter_upwards [h,ha,hd] with x hx ha' hd'
    exact fun hAx => hd'.2 (hx (ha'.1 hAx))

def categoryTop : RegularOpen X := ⟨univ,by simp⟩

theorem categoryTruth_eq_top_iff [BaireSpace X] {A : Set X}
    (hA : BaireMeasurableSet A) :
    categoryTruth A hA=categoryTop ↔ A∈residual X := by
  have h := categoryTruth_reads A hA
  rw [RegularOpen.eq_iff_residualEq]
  change (categoryTruth A hA).val =ᵇ univ ↔ _
  rw [show ((categoryTruth A hA).val =ᵇ univ) ↔ (A =ᵇ univ) from
    ⟨fun e=>h.symm.trans e,fun e=>h.trans e⟩]
  simp only [Filter.eventuallyEqSet_iff,mem_univ,iff_true]
  rfl

/-- A literal sequence of Boolean values for the bits of a real. -/
abbrev NiceRealName (X : Type*) [TopologicalSpace X] := ℕ→RegularOpen X

def readNiceReal (r : NiceRealName X) (x : X) (j : ℕ) : Bool :=
  decide (x∈(r j).val)

theorem readNiceReal_measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    (r : NiceRealName X) : Measurable (readNiceReal r) := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_to_countable'
  intro b
  cases b
  · rw [show (fun x=>readNiceReal r x n) ⁻¹' {false} = (r n).valᶜ by
        ext x
        simp [readNiceReal]]
    exact (r n).isOpen.measurableSet.compl
  · rw [show (fun x=>readNiceReal r x n) ⁻¹' {true} = (r n).val by
        ext x
        simp [readNiceReal]]
    exact (r n).isOpen.measurableSet

def toNiceReal [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X→ℕ→Bool) (hf : Measurable f) : NiceRealName X :=
  fun n => categoryTruth {x | f x n = true}
    (((measurable_pi_iff.mp hf n) (measurableSet_singleton true)).baireMeasurableSet)

theorem read_toNiceReal [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X→ℕ→Bool) (hf : Measurable f) :
    readNiceReal (toNiceReal f hf) =ᵇ f := by
  have h (n : ℕ) : ∀ᵇ x, x∈(toNiceReal f hf n).val ↔ f x n=true :=
    Filter.eventuallyEqSet_iff.mp (categoryTruth_reads _ _)
  filter_upwards [eventually_countable_forall.mpr h] with x hx
  funext n
  change decide (x∈(toNiceReal f hf n).val)=f x n
  cases e : f x n
  · exact decide_eq_false_iff_not.mpr (fun hn=>Bool.false_ne_true (e.symm.trans ((hx n).mp hn)))
  · exact decide_eq_true_eq.mpr ((hx n).mpr e)

variable {Y : Type*} [MeasurableSpace Y]

/-- The Boolean values code a point of the fixed standard Borel target
at truth value one. The range validity is attached to this nice name,
not to the analytic predicate being tested. -/
def NicePointName (j : Y→ℕ→Bool) :=
  {r : NiceRealName X // ∀ᵇ x, readNiceReal r x∈range j}

def readNicePoint [Nonempty Y] {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (r : NicePointName (X:=X) j) : X→Y :=
  hj.invFun ∘ readNiceReal r.val

theorem readNicePoint_measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    [Nonempty Y] {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (r : NicePointName (X:=X) j) :
    Measurable (readNicePoint hj r) := hj.measurable_invFun.comp (readNiceReal_measurable _)

def toNicePoint [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (f : X→Y) (hf : Measurable f) : NicePointName (X:=X) j :=
  ⟨toNiceReal (j ∘ f) (hj.measurable.comp hf),
    (read_toNiceReal _ _).mono fun x eq => eq.symm ▸ mem_range_self (f x)⟩

theorem read_toNicePoint [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty Y] {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (f : X→Y) (hf : Measurable f) :
    readNicePoint hj (toNicePoint hj f hf) =ᵇ f := by
  filter_upwards [read_toNiceReal (j ∘ f) (hj.measurable.comp hf)] with x eq
  change hj.invFun (readNiceReal (toNiceReal (j ∘ f) (hj.measurable.comp hf)) x)=f x
  rw [eq]
  exact hj.leftInverse_invFun _

theorem exists_nicePoint_code (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ j : Y→ℕ→Bool, MeasurableEmbedding j := by
  obtain ⟨j,hj,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have : StandardBorelSpace (ℕ→Bool) := by
    let _ : PolishSpace Bool := by
      let f : Bool→ℕ := fun b=>if b then 1 else 0
      have c : Continuous f := continuous_of_discreteTopology
      have i : Injective f := by intro x y;cases x <;> cases y <;> simp_all [f]
      exact (c.isClosedEmbedding i).polishSpace
    infer_instance
  exact ⟨j,hj.measurableEmbedding hi⟩

#print axioms categoryTruth_eq_top_iff
#print axioms read_toNicePoint
#print axioms exists_nicePoint_code

end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.AnalyticBaire
open scoped Classical Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def namedAnalyticTruth {A : Set Y} (hA : AnalyticSet A)
    {f : X→Y} (hf : Measurable f) : RegularOpen X :=
  categoryTruth (f ⁻¹' A) (analytic_baire (Chapter1.analytic_preimage_measurable hA hf))

def namedWitnessTruth (γ : (ℕ→ℕ)→Y) (hγ : Continuous γ)
    {f : X→Y} (hf : Measurable f) {j : (ℕ→ℕ)→ℕ→Bool} (hj : MeasurableEmbedding j)
    (w : NicePointName (X:=X) j) : RegularOpen X :=
  categoryTruth {x | γ (readNicePoint hj w x)=f x}
    ((measurableSet_eq_fun (hγ.measurable.comp (readNicePoint_measurable hj w)) hf).baireMeasurableSet)

/-- A realizer of an analytic assertion gives its exact Boolean value by
ranging over all Boolean nice names for the real witness, not by ranging
over constant ground witnesses. The supremum is attained (Cohen maximum
principle for this analytic fragment). -/
theorem analyticTruth_isGreatest_niceWitnesses
    (γ : (ℕ→ℕ)→Y) (hγ : Continuous γ)
    {f : X→Y} (hf : Measurable f) {j : (ℕ→ℕ)→ℕ→Bool} (hj : MeasurableEmbedding j) :
    IsGreatest (range (namedWitnessTruth γ hγ hf hj))
      (namedAnalyticTruth (analyticSet_range_of_polishSpace hγ) hf) := by
  let E : Set (X×(ℕ→ℕ)) := {p | γ p.2=f p.1}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (hγ.measurable.comp measurable_snd) (hf.comp measurable_fst)
  obtain ⟨g,mg,hg⟩ := analytic_category_borel_selection hE.analyticSet
  let w := toNicePoint hj g mg
  have hUp (v : NicePointName (X:=X) j) :
      namedWitnessTruth γ hγ hf hj v ≤
        namedAnalyticTruth (analyticSet_range_of_polishSpace hγ) hf := by
    apply (categoryTruth_le_iff _ _).mpr
    exact Eventually.of_forall (fun x hx=>⟨readNicePoint hj v x,hx⟩)
  have hDown :
      namedAnalyticTruth (analyticSet_range_of_polishSpace hγ) hf ≤
        namedWitnessTruth γ hγ hf hj w := by
    apply (categoryTruth_le_iff _ _).mpr
    filter_upwards [hg, read_toNicePoint hj g mg] with x h eq
    rintro ⟨u,hu⟩
    have hh : γ (g x)=f x := h ⟨u,hu⟩
    show γ (readNicePoint hj w x)=f x
    rw [eq]
    exact hh
  refine ⟨⟨w,le_antisymm (hUp w) hDown⟩,?_⟩
  intro b hb
  obtain ⟨v,e⟩ := hb
  rw [←e]
  exact hUp v

/-- No new disagreement in Cohen names on a Borel good domain:
a ground Borel test and a ground analytic test agreeing pointwise
there have identical literal Boolean truth values on all nice
point names carried by that domain. -/
theorem ground_back_and_forth_on_nice_names
    {A B D : Set Y} (hA : AnalyticSet A) (mB : MeasurableSet B)
    (hAgreement : ∀ x∈D, x∈A↔x∈B)
    [Nonempty Y] {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (r : NicePointName (X:=X) j) (hD : ∀ᵇ x, readNicePoint hj r x∈D) :
    namedAnalyticTruth hA (readNicePoint_measurable hj r) =
      categoryTruth (readNicePoint hj r ⁻¹' B)
        ((readNicePoint_measurable hj r mB).baireMeasurableSet) := by
  apply le_antisymm <;> apply (categoryTruth_le_iff _ _).mpr
  · exact hD.mono fun x hx => (hAgreement _ hx).mp
  · exact hD.mono fun x hx => (hAgreement _ hx).mpr

#print axioms analyticTruth_isGreatest_niceWitnesses
#print axioms ground_back_and_forth_on_nice_names
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace W] [BaireSpace W]

def categoryBot : RegularOpen X := ⟨∅,by simp⟩

omit [BaireSpace X] in
theorem categoryBot_le (b : RegularOpen X) : categoryBot≤b := empty_subset _

theorem categoryTruth_regular (b : RegularOpen X) :
    categoryTruth b.val b.isOpen.baireMeasurableSet=b :=
  (RegularOpen.eq_iff_residualEq _ _).mpr (categoryTruth_reads _ _)

theorem categoryTruth_compl_isGreatest {A : Set X} (hA : BaireMeasurableSet A) :
    IsGreatest {b : RegularOpen X | ∀ d≤b, d≤categoryTruth A hA→d≤categoryBot}
      (categoryTruth Aᶜ hA.compl) := by
  let a := categoryTruth A hA
  let c := categoryTruth Aᶜ hA.compl
  have ha := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads A hA)
  have hc := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads Aᶜ hA.compl)
  refine ⟨?_,?_⟩
  · intro d hd1 hd2
    have h1 := (d.subset_iff_residualSub c).mp hd1
    have h2 := (d.subset_iff_residualSub a).mp hd2
    apply (d.subset_iff_residualSub categoryBot).mpr
    filter_upwards [h1,h2,hc,ha] with x h1 h2 hc' ha'
    intro hx
    exact ((hc'.mp (h1 hx)) (ha'.mp (h2 hx))).elim
  · intro b hb
    let F := b.val∩A
    have hF : BaireMeasurableSet F := b.isOpen.baireMeasurableSet.inter hA
    let d := categoryTruth F hF
    have hd := Filter.eventuallyEqSet_iff.mp (categoryTruth_reads F hF)
    have hdb : d≤b := (d.subset_iff_residualSub b).mpr
      (hd.mono fun _ h hx=>(h.mp hx).1)
    have hda : d≤a := (d.subset_iff_residualSub a).mpr (by
      filter_upwards [hd,ha] with x hd ha
      exact fun h=>ha.mpr (hd.mp h).2)
    have he := (d.subset_iff_residualSub categoryBot).mp (hb d hdb hda)
    apply (b.subset_iff_residualSub c).mpr
    filter_upwards [hd,hc,he] with x hd hc he
    exact fun hbx=>hc.mpr (fun hax=>he (hd.mpr ⟨hbx,hax⟩))

theorem categoryTruth_iUnion_isLUB (A : ℕ→Set X) (hA : ∀ n,BaireMeasurableSet (A n)) :
    IsLUB (range (fun n=>categoryTruth (A n) (hA n)))
      (categoryTruth (⋃ n,A n) (BaireMeasurableSet.iUnion hA)) := by
  constructor
  · intro c hc
    obtain ⟨n,rfl⟩ := hc
    exact (categoryTruth_le_iff _ _).mpr (Eventually.of_forall fun _ hx=>mem_iUnion.mpr ⟨n,hx⟩)
  · intro d hd
    have h (n : ℕ) : ∀ᵇ x, x∈A n→x∈d.val := (categoryTruth_le_iff (hA n) d.isOpen.baireMeasurableSet).mp
      ((categoryTruth_regular d).symm ▸ (hd (mem_range_self n)))
    rw [←categoryTruth_regular d]
    apply (categoryTruth_le_iff _ _).mpr
    filter_upwards [eventually_countable_forall.mpr h] with x hx
    intro hU
    obtain ⟨n,hn⟩ := mem_iUnion.mp hU
    exact hx n hn

omit [BaireSpace X] [BaireSpace W] in
theorem orderIso_categoryBot (e : RegularOpen X ≃o RegularOpen W) :
    e categoryBot=categoryBot := by
  apply le_antisymm _ (categoryBot_le _)
  apply e.symm.le_iff_le.mp
  simpa only [OrderIso.symm_apply_apply] using categoryBot_le (e.symm categoryBot)

theorem orderIso_truth_compl (e : RegularOpen X ≃o RegularOpen W)
    {A : Set X} {B : Set W} (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B)
    (h : e (categoryTruth A hA)=categoryTruth B hB) :
    e (categoryTruth Aᶜ hA.compl)=categoryTruth Bᶜ hB.compl := by
  let b := categoryTruth B hB
  let c := categoryTruth Aᶜ hA.compl
  have eBot := orderIso_categoryBot e
  have hh : e.symm b=categoryTruth A hA := by
    change e.symm (categoryTruth B hB)=categoryTruth A hA
    rw [←h,OrderIso.symm_apply_apply]
  have H : IsGreatest {u : RegularOpen W | ∀ d≤u, d≤b→d≤categoryBot} (e c) := by
    refine ⟨?_,?_⟩
    · intro d hd1 hd2
      have q1 : e.symm d ≤ c := (e.symm.monotone hd1).trans_eq (e.symm_apply_apply c)
      have q2 : e.symm d ≤ categoryTruth A hA := (e.symm.monotone hd2).trans_eq hh
      have q := (categoryTruth_compl_isGreatest hA).1 _ q1 q2
      have q' := e.monotone q
      rwa [OrderIso.apply_symm_apply,eBot] at q'
    · intro u hu
      have hh' : ∀ d≤e.symm u,d≤categoryTruth A hA→d≤categoryBot := by
        intro d h1 h2
        have e1 : e d≤u := (e.monotone h1).trans_eq (e.apply_symm_apply u)
        have e2 : e d≤b := (e.monotone h2).trans_eq h
        exact e.le_iff_le.mp (eBot.symm ▸ hu _ e1 e2)
      have q : e.symm u≤c := (categoryTruth_compl_isGreatest hA).2 hh'
      have qe := e.monotone q
      rwa [OrderIso.apply_symm_apply] at qe
  exact H.unique (categoryTruth_compl_isGreatest hB)

theorem orderIso_truth_iUnion (e : RegularOpen X ≃o RegularOpen W)
    (A : ℕ→Set X) (B : ℕ→Set W) (hA : ∀ n,BaireMeasurableSet (A n))
    (hB : ∀ n,BaireMeasurableSet (B n))
    (h : ∀ n,e (categoryTruth (A n) (hA n))=categoryTruth (B n) (hB n)) :
    e (categoryTruth (⋃ n,A n) (BaireMeasurableSet.iUnion hA)) =
      categoryTruth (⋃ n,B n) (BaireMeasurableSet.iUnion hB) := by
  let U := categoryTruth (⋃ n,A n) (BaireMeasurableSet.iUnion hA)
  have H : IsLUB (range (fun n=>categoryTruth (B n) (hB n))) (e U) := by
    constructor
    · intro b hb
      obtain ⟨n,rfl⟩ := hb
      change categoryTruth (B n) (hB n)≤e U
      rw [←h n]
      exact e.monotone ((categoryTruth_iUnion_isLUB A hA).1 (mem_range_self n))
    · intro b hb
      have hU : U≤e.symm b := by
        apply (categoryTruth_iUnion_isLUB A hA).2
        intro c hc
        obtain ⟨n,rfl⟩ := hc
        apply e.le_iff_le.mp
        rw [h n,e.apply_symm_apply]
        exact hb (mem_range_self n)
      exact (e.monotone hU).trans_eq (e.apply_symm_apply b)
  exact H.unique (categoryTruth_iUnion_isLUB B hB)

#print axioms orderIso_truth_compl
#print axioms orderIso_truth_iUnion
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]

def namedRealBorelTruth
    (r : NiceRealName X) (A : Set (ℕ→Bool)) (hA : MeasurableSet A) :
    RegularOpen X :=
  categoryTruth (readNiceReal r ⁻¹' A) ((readNiceReal_measurable r hA).baireMeasurableSet)

omit [MeasurableSpace X] [BorelSpace X] in
theorem categoryTruth_congr_set {A B : Set X}
    (e : A=B) (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B) :
    categoryTruth A hA=categoryTruth B hB := by cases e; rfl

theorem namedRealBorelTruth_true (r : NiceRealName X) (n : ℕ) :
    namedRealBorelTruth r ((Function.eval n) ⁻¹' {true})
      ((measurable_pi_apply n) (measurableSet_singleton true))=r n := by
  unfold namedRealBorelTruth
  have he : readNiceReal r ⁻¹' (Function.eval n ⁻¹' {true})=(r n).val := by
    ext x
    simp [readNiceReal]
  exact (categoryTruth_congr_set he _ _).trans (categoryTruth_regular (r n))

omit [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [BaireSpace W] [MeasurableSpace W] [BorelSpace W] in
theorem orderIso_categoryTop (e : RegularOpen X ≃o RegularOpen W) :
    e categoryTop=categoryTop := by
  apply le_antisymm (show e categoryTop ≤ categoryTop from subset_univ _) _
  apply e.symm.le_iff_le.mp
  simpa only [OrderIso.symm_apply_apply] using
    (show e.symm categoryTop ≤ categoryTop from subset_univ _)

private theorem boolSetCases (S : Set Bool) :
    S=∅∨S={false}∨S={true}∨S=univ := by
  by_cases h : true∈S <;> by_cases k : false∈S
  · right;right;right
    ext b; cases b <;> simp [h,k]
  · right;right;left
    ext b; cases b <;> simp [h,k]
  · right;left
    ext b; cases b <;> simp [h,k]
  · left
    ext b; cases b <;> simp [h,k]

theorem orderIso_namedRealBorelTruth (e : RegularOpen X ≃o RegularOpen W)
    (r : NiceRealName X) (A : Set (ℕ→Bool)) (mA : MeasurableSet A) :
    e (namedRealBorelTruth r A mA) = namedRealBorelTruth (e ∘ r) A mA := by
  let I : Set (Set (ℕ→Bool)) :=
    {B | ∃ (n : ℕ) (S : Set Bool), MeasurableSet S ∧ Function.eval n ⁻¹' S=B}
  have hI : MeasurableSpace.generateFrom I=(inferInstance : MeasurableSpace (ℕ→Bool)) :=
    (@MeasurableSpace.pi_eq_generateFrom_projections ℕ (fun _=>Bool) _).symm
  have hMS (B : Set (ℕ→Bool)) :
      MeasurableSet[MeasurableSpace.generateFrom I] B ↔ MeasurableSet B := by rw [hI]
  let ms (B : Set (ℕ→Bool)) (hB : MeasurableSet[MeasurableSpace.generateFrom I] B) :
      MeasurableSet B := (hMS B).mp hB
  have empty (n : NiceRealName X) :
      namedRealBorelTruth n ∅ MeasurableSet.empty=categoryBot := by
    unfold namedRealBorelTruth
    exact (categoryTruth_congr_set preimage_empty _ _).trans (categoryTruth_regular categoryBot)
  have emptyW (n : NiceRealName W) :
      namedRealBorelTruth n ∅ MeasurableSet.empty=categoryBot := by
    unfold namedRealBorelTruth
    exact (categoryTruth_congr_set preimage_empty _ _).trans (categoryTruth_regular categoryBot)
  have univX (n : NiceRealName X) :
      namedRealBorelTruth n univ MeasurableSet.univ=categoryTop := by
    unfold namedRealBorelTruth
    exact (categoryTruth_congr_set preimage_univ _ _).trans (categoryTruth_regular categoryTop)
  have univW (n : NiceRealName W) :
      namedRealBorelTruth n univ MeasurableSet.univ=categoryTop := by
    unfold namedRealBorelTruth
    exact (categoryTruth_congr_set preimage_univ _ _).trans (categoryTruth_regular categoryTop)
  let Q (B : Set (ℕ→Bool)) (hB : MeasurableSet[MeasurableSpace.generateFrom I] B) : Prop :=
    e (namedRealBorelTruth r B (ms B hB))=namedRealBorelTruth (e ∘ r) B (ms B hB)
  apply MeasurableSpace.generateFrom_induction I Q _ _ _ _ A ((hMS A).mpr mA)
  · rintro B ⟨n,S,_,rfl⟩ hB
    have htrue : e (namedRealBorelTruth r ((Function.eval n) ⁻¹' {true})
        ((measurable_pi_apply n) (measurableSet_singleton true)))=
      namedRealBorelTruth (e ∘ r) ((Function.eval n) ⁻¹' {true})
        ((measurable_pi_apply n) (measurableSet_singleton true)) := by
      rw [namedRealBorelTruth_true,namedRealBorelTruth_true]
      rfl
    rcases boolSetCases S with rfl|rfl|rfl|rfl
    · simp only [Q,preimage_empty,empty,emptyW,orderIso_categoryBot]
    · have eF : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      have Hc := orderIso_truth_compl e _ _ htrue
      simp only [Q,eF,preimage_compl]
      exact Hc
    · exact htrue
    · simp only [Q,preimage_univ,univX,univW,orderIso_categoryTop]
  · simp only [Q,empty,emptyW,orderIso_categoryBot]
  · intro B hB ih
    exact orderIso_truth_compl e _ _ ih
  · intro S hS h
    simp only [Q,namedRealBorelTruth,preimage_iUnion] at h ⊢
    exact orderIso_truth_iUnion e _ _ _ _ h

#print axioms orderIso_namedRealBorelTruth
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y]

/-- Actual coefficient substitution by a complete order isomorphism of
regular-open Boolean algebras, with the target-code validity proved. -/
def substitutePoint (e : RegularOpen X≃o RegularOpen W)
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (r : NicePointName (X:=X) j) :
    NicePointName (X:=W) j := by
  refine ⟨e ∘ r.val,?_⟩
  have htop : namedRealBorelTruth r.val (range j) hj.measurableSet_range=categoryTop :=
    (categoryTruth_eq_top_iff _).mpr r.property
  have h := (orderIso_namedRealBorelTruth e r.val (range j) hj.measurableSet_range).symm
  rw [htop,orderIso_categoryTop] at h
  exact (categoryTruth_eq_top_iff _).mp h

theorem read_substitutePoint_truth (e : RegularOpen X≃o RegularOpen W)
    [Nonempty Y] {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    (r : NicePointName (X:=X) j) {A : Set Y} (mA : MeasurableSet A) :
    e (categoryTruth (readNicePoint hj r ⁻¹' A)
        ((readNicePoint_measurable hj r mA).baireMeasurableSet)) =
      categoryTruth (readNicePoint hj (substitutePoint e hj r) ⁻¹' A)
        ((readNicePoint_measurable hj (substitutePoint e hj r) mA).baireMeasurableSet) :=
  orderIso_namedRealBorelTruth e r.val (hj.invFun ⁻¹' A) (hj.measurable_invFun mA)

omit [MeasurableSpace X] [BorelSpace X] in
theorem niceRealName_ext_of_residual_read (r s : NiceRealName X)
    (h : readNiceReal r =ᵇ readNiceReal s) : r=s := by
  funext n
  apply (RegularOpen.eq_iff_residualEq _ _).mpr
  apply Filter.eventuallyEqSet_iff.mpr
  filter_upwards [h] with x hx
  have he := congrFun hx n
  change decide (x∈(r n).val)=decide (x∈(s n).val) at he
  exact decide_eq_decide.mp he

omit [BaireSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem encode_readNicePoint [Nonempty Y]
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (r : NicePointName (X:=X) j) :
    j ∘ readNicePoint hj r =ᵇ readNiceReal r.val := by
  filter_upwards [r.property] with x hx
  change j (hj.invFun (readNiceReal r.val x))=readNiceReal r.val x
  have h := hj.equivRange.apply_symm_apply ⟨readNiceReal r.val x,hx⟩
  simpa only [MeasurableEmbedding.invFun,dite_eq_left hx,MeasurableEmbedding.equivRange_apply]
    using congrArg Subtype.val h

theorem toNicePoint_readNicePoint [Nonempty Y] {j : Y→ℕ→Bool}
    (hj : MeasurableEmbedding j) (r : NicePointName (X:=X) j) :
    toNicePoint hj (readNicePoint hj r) (readNicePoint_measurable hj r)=r := by
  apply Subtype.ext
  exact niceRealName_ext_of_residual_read _ _
    ((read_toNiceReal (j ∘ readNicePoint hj r)
      (hj.measurable.comp (readNicePoint_measurable hj r))).trans (encode_readNicePoint hj r))

#print axioms substitutePoint
#print axioms read_substitutePoint_truth
#print axioms toNicePoint_readNicePoint
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.AnalyticBaire
open scoped Classical Topology
noncomputable section

variable {X W : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]

omit [MeasurableSpace X] [BorelSpace X] in
theorem categoryTruth_congr_residual
    {A B : Set X} (e : A=ᵇ B) (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B) :
    categoryTruth A hA=categoryTruth B hB :=
  (RegularOpen.eq_iff_residualEq _ _).mpr
    ((categoryTruth_reads _ _).trans (e.trans (categoryTruth_reads _ _).symm))

/-- Realize an arbitrary complete Boolean order isomorphism on
Borel ground predicates by an actual category-preserving map.
No spatiality premise on the order isomorphism is imposed. -/
theorem orderIso_exists_category_reader (e : RegularOpen X≃o RegularOpen W)
    [Nonempty X] [StandardBorelSpace X] :
    ∃ p : W→X, ∃ mp : Measurable p, Tendsto p (residual W) (residual X) ∧
      ∀ (A : Set X) (mA : MeasurableSet A),
        e (categoryTruth A mA.baireMeasurableSet) =
          categoryTruth (p ⁻¹' A) (mp mA).baireMeasurableSet := by
  obtain ⟨j,hj⟩ := exists_nicePoint_code X
  let n := toNicePoint hj id measurable_id
  let w := substitutePoint e hj n
  let p := readNicePoint hj w
  have mp : Measurable p := readNicePoint_measurable hj w
  have hcov (A : Set X) (mA : MeasurableSet A) :
      e (categoryTruth A mA.baireMeasurableSet)=
        categoryTruth (p ⁻¹' A) (mp mA).baireMeasurableSet := by
    have eq : readNicePoint hj n ⁻¹' A =ᵇ A := by
      apply Filter.eventuallyEqSet_iff.mpr
      filter_upwards [read_toNicePoint hj id measurable_id] with x hx
      change (readNicePoint hj n x∈A) ↔ x∈A
      rw [hx]
      rfl
    rw [←categoryTruth_congr_residual eq _ _]
    exact read_substitutePoint_truth e hj n mA
  refine ⟨p,mp,?_,hcov⟩
  intro A hA
  obtain ⟨C,hC,hG,hDense⟩ := mem_residual.mp hA
  have hCM := hG.measurableSet
  have hResC : C∈residual X := mem_residual.mpr ⟨C,Subset.rfl,hG,hDense⟩
  have hTop : categoryTruth C hCM.baireMeasurableSet=categoryTop :=
    (categoryTruth_eq_top_iff _).mpr hResC
  have hVal := hcov C hCM
  rw [hTop,orderIso_categoryTop] at hVal
  exact mem_of_superset ((categoryTruth_eq_top_iff _).mp hVal.symm) (preimage_mono hC)

/-- The same reader handles every Baire ground predicate, including the
analytic membership of actual nice-name coordinates. Pullback of the
meager error of a Borel approximation is justified, not assumed. -/
theorem category_reader_truth_Baire {e : RegularOpen X≃o RegularOpen W}
    {p : W→X} {mp : Measurable p} (hp : Tendsto p (residual W) (residual X))
    (hcov : ∀ (A : Set X) (mA : MeasurableSet A),
      e (categoryTruth A mA.baireMeasurableSet)=
        categoryTruth (p ⁻¹' A) (mp mA).baireMeasurableSet)
    {A : Set X} (hA : BaireMeasurableSet A) :
    ∃ hP : BaireMeasurableSet (p ⁻¹' A), e (categoryTruth A hA)=categoryTruth (p ⁻¹' A) hP := by
  obtain ⟨O,oO,he⟩ := hA.residualEq_isOpen
  have hEq : p ⁻¹' A =ᵇ p ⁻¹' O :=
    Filter.eventuallyEqSet_iff.mpr (hp.eventually (Filter.eventuallyEqSet_iff.mp he))
  have hB := (mp oO.measurableSet).baireMeasurableSet
  exact ⟨hB.congr hEq.symm,
    (congrArg e (categoryTruth_congr_residual he hA oO.baireMeasurableSet)).trans
      ((hcov O oO.measurableSet).trans (categoryTruth_congr_residual hEq.symm _ _))⟩

#print axioms orderIso_exists_category_reader
#print axioms category_reader_truth_Baire
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

variable {X W Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y] [Nonempty Y]

/-- The category reader acts on nice names by literal composition.
This checks the joint action on points, not only on single bit laws. -/
theorem read_substitutePoint_eq_comp_reader (e : RegularOpen X≃o RegularOpen W)
    {p : W→X} (mp : Measurable p)
    (hCov : ∀ A (mA : MeasurableSet A),
      e (categoryTruth A mA.baireMeasurableSet)=
        categoryTruth (p ⁻¹' A) (mp mA).baireMeasurableSet)
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (r : NicePointName (X:=X) j) :
    readNicePoint hj (substitutePoint e hj r) =ᵇ readNicePoint hj r ∘ p := by
  let f := readNicePoint hj r
  let g := readNicePoint hj (substitutePoint e hj r)
  have E (n : ℕ) : ∀ᵇ w, j (g w) n=true ↔ j (f (p w)) n=true := by
    let A : Set Y := j ⁻¹' (Function.eval n ⁻¹' {true})
    have mA : MeasurableSet A := hj.measurable ((measurable_pi_apply n) (measurableSet_singleton true))
    let B := f ⁻¹' A
    have mB : MeasurableSet B := readNicePoint_measurable hj r mA
    have h := (read_substitutePoint_truth e hj r mA).symm.trans (hCov B mB)
    have ev := (categoryTruth_reads (g ⁻¹' A) _).symm.trans
      (((RegularOpen.eq_iff_residualEq _ _).mp h).trans (categoryTruth_reads (p ⁻¹' B) _))
    exact Filter.eventuallyEqSet_iff.mp ev
  filter_upwards [eventually_countable_forall.mpr E] with w hw
  apply hj.injective
  funext n
  exact Bool.eq_iff_iff.mpr (hw n)

omit [MeasurableSpace X] [BorelSpace X] in
def namedRelated {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (R : Y→Y→Prop)
    (r s : NicePointName (X:=X) j) : Prop :=
  ∀ᵇ x, R (readNicePoint hj r x) (readNicePoint hj s x)

omit [BaireSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem namedRelated_iff_of_residualEq {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j)
    {R : Y→Y→Prop} {r s : NicePointName (X:=X) j}
    {f g : X→Y} (hr : readNicePoint hj r =ᵇ f) (hs : readNicePoint hj s =ᵇ g) :
    namedRelated hj R r s ↔ ∀ᵇ x, R (f x) (g x) := by
  constructor
  · intro h
    filter_upwards [h,hr,hs] with x h hx hy
    rwa [←hx,←hy]
  · intro h
    filter_upwards [h,hr,hs] with x h hx hy
    rwa [hx,hy]

theorem substitute_toNicePoint_read (e : RegularOpen X≃o RegularOpen W)
    {p : W→X} (mp : Measurable p) (hp : Tendsto p (residual W) (residual X))
    (hCov : ∀ A (mA : MeasurableSet A),
      e (categoryTruth A mA.baireMeasurableSet)=
        categoryTruth (p ⁻¹' A) (mp mA).baireMeasurableSet)
    {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) (f : X→Y) (mf : Measurable f) :
    readNicePoint hj (substitutePoint e hj (toNicePoint hj f mf)) =ᵇ f ∘ p :=
  (read_substitutePoint_eq_comp_reader e mp hCov hj _).trans
    (hp.eventually (read_toNicePoint hj f mf))

end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

/-- The forward stabilizer implication at the printed spare-coordinate
construction. The automorphisms are all complete Boolean order
automorphisms, not a preselected group of homeomorphisms. -/
theorem reduction_gives_exact_named_stabilizer
    {X S Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Nonempty X] [Nonempty S] [MeasurableSpace Y] [Nonempty Y]
    {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : X→X→Prop) (R : Y→Y→Prop) (V : Set X) (hV : V∈residual X)
    (f : X→Y) (mf : Measurable f)
    (hRed : ∀ x∈V,∀ y∈V,F x y↔R (f x) (f y)) :
    let x : NicePointName (X:=X×S) jX := toNicePoint hX Prod.fst measurable_fst
    ∃ z : NicePointName (X:=X×S) jY,
      ∀ e : RegularOpen (X×S)≃o RegularOpen (X×S),
        namedRelated hY R (substitutePoint e hY z) z ↔
          namedRelated hX F (substitutePoint e hX x) x := by
  intro x
  let f' : X×S→Y := f ∘ Prod.fst
  have mf' : Measurable f' := mf.comp measurable_fst
  let z : NicePointName (X:=X×S) jY := toNicePoint hY f' mf'
  refine ⟨z,fun e=>?_⟩
  obtain ⟨p,mp,hp,hCov⟩ := orderIso_exists_category_reader e
  have hV₁ : ∀ᵇ q : X×S, q.1∈V :=
    (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually hV
  have hV₂ : ∀ᵇ q : X×S, (p q).1∈V := hp.eventually hV₁
  have hx : readNicePoint hX x =ᵇ (Prod.fst : X×S→X) := read_toNicePoint hX _ _
  have hz : readNicePoint hY z =ᵇ f' := read_toNicePoint hY _ _
  have hxp : readNicePoint hX (substitutePoint e hX x) =ᵇ Prod.fst ∘ p :=
    substitute_toNicePoint_read e mp hp hCov hX Prod.fst measurable_fst
  have hzp : readNicePoint hY (substitutePoint e hY z) =ᵇ f' ∘ p :=
    substitute_toNicePoint_read e mp hp hCov hY f' mf'
  rw [namedRelated_iff_of_residualEq hY hzp hz,namedRelated_iff_of_residualEq hX hxp hx]
  constructor
  · intro h
    filter_upwards [hV₁,hV₂,h] with q h1 h2 h
    exact (hRed (p q).1 h2 q.1 h1).mpr h
  · intro h
    filter_upwards [hV₁,hV₂,h] with q h1 h2 h
    exact (hRed (p q).1 h2 q.1 h1).mp h

#print axioms read_substitutePoint_eq_comp_reader
#print axioms reduction_gives_exact_named_stabilizer
end
end InvariantsUniversality.Chapter4.CategoryNames

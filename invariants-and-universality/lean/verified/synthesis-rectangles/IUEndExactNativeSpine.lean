import IUEndMenuPrintedCorollary
import CommonSolutions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.CantorSet
import QuotaFeas
import AnalyticQuotaStandard

universe u v w z f m x p q t


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

/-- The passing arithmetic yields a single actual Borel reduction
into one joint class. Neither laws nor quota spaces are chosen yet. -/
theorem endExact_passing_cut_joint_copy
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hKc : ∀ j x y,F.r x y → (K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r)) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (x : X) (g : Diagram D→X),Measurable g ∧
      (∀ y z,Prefix D b y z ↔ F.r (g y) (g z)) ∧ ∀ j z,(K j).r x (g z) := by
  let := upgradeStandardBorel X
  let M := instantiatedPrintedIntervalTheorem a hc
  let hcB := countableOrdinalDown hc hb
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  have ha : 0<a := hb₀.trans_le hb
  have hK : Chapter1.AnalyticCoarsenings F.r (fun j=>(K j).r) :=
    ⟨hKa,fun j=>(K j).iseqv,hKc⟩
  obtain ⟨x,hx⟩ := actual_conditional_lower_of_canonization hc ha M F.r S T Q
    (actual_analytic_canonization_of_411 hc ha M) hfwd Set.univ (fun j=>(K j).r) hK hRule
  have hRest := (conditional_positive_target_arithmetic M.L hc (fsStrictBelow_of_countable hc M.L)
    S T Q hQ Set.univ b hb₀ hb).mpr hcut
  have hFS : Chapter1.Reduces (FS N.L b).rel (FS M.L b).rel := fsChangeLadders N.L M.L b hcB
  have hD : Chapter1.Reduces (Prefix D b) (FS N.L b).rel := (N.initial b hb₀ le_rfl).2
  obtain ⟨r,mr,hr⟩ := hD.trans (hFS.trans (hRest.trans hx))
  exact ⟨x,fun z=>(r z).val,measurable_subtype_coe.comp mr,hr,
    fun j z=>(r z).property j (mem_univ _)⟩

/-- Countably many native answer types on an already selected joint
class can be fixed by ONE explicit source self-reduction. This
keeps all physical data already valid on the original copy. -/
theorem endExact_mixed_native_simultaneous
    {Z : Type u} [MeasurableSpace Z] [Nonempty Z] (L : Setoid Z)
    (prime : PrimeToEquality L)
    {I : Type v} [Countable I] (A : I→Type w)
    [∀ i,MeasurableSpace (A i)] [∀ i,StandardBorelSpace (A i)]
    (Valid : ∀ i,Z→A i→Prop)
    (hLocal : ∀ i,∃ g : Z→A i,Measurable g ∧
      (∀ x y,L.r x y→g x=g y) ∧ ∀ z,Valid i z (g z)) :
    ∃ (e : BorelRelCopy L L) (a : ∀ i,A i),∀ i z,Valid i (e.run z) (a i) := by
  classical
  choose g mg ig vg using hLocal
  have hp : Chapter1.Common.PrimeToEquality L.r := by
    intro c mc hi
    obtain ⟨e,h⟩ := prime c mc hi
    exact ⟨e.run,⟨e.b,fun x y=>(e.rel x y).symm⟩,h⟩
  obtain ⟨e,he,h⟩ := Chapter1.Common.prime_countable_tuple hp A g mg ig
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  refine ⟨⟨e,he.1,fun x y=>(he.2 x y).symm⟩,fun i=>g i (e z₀),?_⟩
  intro i z
  change Valid i (e z) (g i (e z₀))
  exact (h i z₀ z).symm ▸ vg i (e z)

#print axioms endExact_passing_cut_joint_copy
#print axioms endExact_mixed_native_simultaneous

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory MeasurableSpace ProbabilityTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

/-- Fixed physical laws and arbitrary native Borel answers on a single
further self-copy, not on two independently selected copies. The
native tasks may include compact quota realizers and any task of 1.6.1.
The immutable marked presentation on the ambient joint class also
persists under this actual precomposition. -/
theorem endExact_mixed_native_and_laws_on_one_copy
    {Z X : Type u} [MeasurableSpace Z] [MeasurableSpace X] [Nonempty Z]
    {L : Setoid Z} {F : Setoid X} (prime : PrimeToEquality L) (r : BorelRelCopy L F)
    {I : Type v} [Countable I] (A : I→Type w)
    [∀ i,MeasurableSpace (A i)] [∀ i,StandardBorelSpace (A i)]
    (Valid : ∀ i,Z→A i→Prop)
    (hLocal : ∀ i,∃ g : Z→A i,Measurable g ∧
      (∀ x y,L.r x y→g x=g y) ∧ ∀ z,Valid i z (g z))
    {J : Type x} [Countable J] (tasks : J→LocalExperiment.{u,m} X F)
    (control : ∀ j,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ z,
        let R := JointSection (tasks j).S (r.run z)
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R)) :
    ∃ (e : BorelRelCopy L L) (a : ∀ i,A i) (p : ∀ j,Measure (tasks j).Space),
      (∀ i z,Valid i (e.run z) (a i)) ∧ (∀ j,p j∈(tasks j).Q) ∧
      ∀ j z,p j (JointSection (tasks j).S (r.run (e.run z))) =
        ⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (r.run (e.run z))) := by
  classical
  have hLaws (j : J) : ∃ k : Kernel Z (tasks j).Space,(∀ z,k z∈(tasks j).Q) ∧
      (∀ x y,L.r x y→k x=k y) ∧ ∀ z,k z (JointSection (tasks j).S (r.run z)) =
        ⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (r.run z)) := by
    obtain ⟨μ,fμ,hμ⟩ := control j
    let _ := fμ
    obtain ⟨k,hk,ik,hgood⟩ := (tasks j).localSolve Z L r μ
    refine ⟨k,hk,ik,fun z=>?_⟩
    let R := JointSection (tasks j).S (r.run z)
    change k z R = ⨆ q : (tasks j).Q,q.val R
    refine le_antisymm (le_iSup (fun q : (tasks j).Q=>q.val R) ⟨k z,hk z⟩) ?_
    rw [(hμ z).2]
    exact iSup_le fun q=>hgood z q.val.val q.val.property q.property
  choose k kQ kI kV using hLaws
  choose s ms hIs hVs using hLocal
  choose b mb bi using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α:=A i)
  let LawCode := Finset ℕ→ℝ≥0∞
  obtain ⟨c,mc,ic⟩ := measurable_injection_nat_bool_of_countablySeparated (α:=LawCode)
  let g (j : J) (z : Z) : LawCode := fun f=>k j z (finiteTrace f)
  let obs : I⊕J→Z→FairTape := Sum.elim (fun i z=>b i (s i z)) (fun j z=>c (g j z))
  have mo (p : I⊕J) : Measurable (obs p) := by
    cases p with
    | inl i => exact (mb i).comp (ms i)
    | inr j => exact mc.comp (measurable_pi_iff.2 fun f=>(k j).measurable_coe (finiteTrace_measurable f))
  have hi (p : I⊕J) (x y : Z) (h : L.r x y) : obs p x=obs p y := by
    cases p with
    | inl i => exact congrArg (b i) (hIs i x y h)
    | inr j =>
      apply congrArg c
      funext f
      change k j x (finiteTrace f)=k j y (finiteTrace f)
      rw [kI j x y h]
  let O (z : Z) : (I⊕J)→FairTape := fun p=>obs p z
  obtain ⟨d,md,id⟩ := measurable_injection_nat_bool_of_countablySeparated (α:=(I⊕J)→FairTape)
  obtain ⟨e,hE⟩ := prime (d∘O) (md.comp (measurable_pi_iff.2 mo))
    (fun x y h=>congrArg d (funext fun p=>hi p x y h))
  let z₀ := Classical.choice ‹Nonempty Z›
  have hConst (i : I⊕J) (z : Z) : obs i (e.run z₀)=obs i (e.run z) :=
    congrFun (id (hE z₀ z)) i
  let p (j : J) := k j (e.run z₀)
  refine ⟨e,fun i=>s i (e.run z₀),p,?_,fun j=>kQ j _,?_⟩
  · intro i z
    change Valid i (e.run z) (s i (e.run z₀))
    exact (bi i (hConst (.inl i) z)).symm ▸ hVs i (e.run z)
  · intro j z
    have e₁ : g j (e.run z₀)=g j (e.run z) := ic (hConst (.inr j) z)
    have : IsFiniteMeasure (p j) := ⟨((tasks j).prob (p j) (kQ j _)).trans_lt ENNReal.one_lt_top⟩
    have eq := finiteTrace_determines (p j) (k j (e.run z)) (fun f=>congrFun e₁ f)
    rw [eq]
    exact kV j (e.run z)

#print axioms endExact_mixed_native_and_laws_on_one_copy

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory Filter
open scoped ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.Transfer
noncomputable section

variable {Z : Type u} [MeasurableSpace Z] {W : Type v} [MeasurableSpace W]

def endExact_markGraph (g : Z×FairTape→W) (z : Z) : Measure (FairTape×W) :=
  (fair ℕ).map (fun s => (s,g (z,s)))

theorem endExact_markGraph_measurableEval (g : Z×FairTape→W) (mg : Measurable g)
    {B : Set (FairTape×W)} (mB : MeasurableSet B) :
    Measurable (fun z => endExact_markGraph g z B) := by
  let C := (fun q : Z×FairTape => (q.2,g q)) ⁻¹' B
  have mC : MeasurableSet C := (measurable_snd.prodMk mg) mB
  have mG (z : Z) : Measurable (fun s => (s,g (z,s))) :=
    measurable_id.prodMk (mg.comp (measurable_const.prodMk measurable_id))
  conv =>
    enter [1, z]
    rw [endExact_markGraph, Measure.map_apply (mG z) mB]
  exact measurable_measure_prodMk_left mC

theorem endExact_markGraph_probability (g : Z×FairTape→W) (mg : Measurable g) (z : Z) :
    IsProbabilityMeasure (endExact_markGraph g z) := by
  have mG : Measurable (fun s => (s,g (z,s))) :=
    measurable_id.prodMk (mg.comp (measurable_const.prodMk measurable_id))
  refine ⟨?_⟩
  rw [endExact_markGraph,Measure.map_apply mG MeasurableSet.univ,preimage_univ,measure_univ]

omit [MeasurableSpace Z] in
theorem endExact_markGraph_eq_of_ae (g : Z×FairTape→W) {x y : Z}
    (h : ∀ᵐ s ∂fair ℕ,g (x,s)=g (y,s)) : endExact_markGraph g x=endExact_markGraph g y :=
  Measure.map_congr (h.mono fun _ he=>Prod.ext rfl he)

theorem endExact_markGraph_ae_of_eq [MeasurableEq W]
    (g : Z×FairTape→W) (mg : Measurable g) {x y : Z}
    (h : endExact_markGraph g x=endExact_markGraph g y) :
    ∀ᵐ s ∂fair ℕ,g (x,s)=g (y,s) := by
  let e (z : Z) (s : FairTape) := (s,g (z,s))
  have me (z : Z) : Measurable (e z) :=
    measurable_id.prodMk (mg.comp (measurable_const.prodMk measurable_id))
  let A : Set (FairTape×W) := {p | g (x,p.1)≠p.2}
  have mA : MeasurableSet A :=
    (measurableSet_eq_fun (mg.comp (measurable_const.prodMk measurable_fst)) measurable_snd).compl
  have z : endExact_markGraph g x A=0 := by
    rw [endExact_markGraph,Measure.map_apply (me x) mA]
    have em : e x ⁻¹' A=∅ := by ext s; simp [e,A]
    rw [em,measure_empty]
  have z' : endExact_markGraph g y A=0 := h ▸ z
  rw [endExact_markGraph,Measure.map_apply (me y) mA] at z'
  exact ae_iff.2 z'

#print axioms endExact_markGraph_measurableEval
#print axioms endExact_markGraph_ae_of_eq

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory MeasurableSpace Filter
open scoped ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.Transfer
noncomputable section

theorem endExact_freeze_mark_profiles
    {Z : Type u} [MeasurableSpace Z] (L : Setoid Z) (prime : PrimeToEquality L)
    {I : Type v} [Countable I] {W : I→Type w}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (lab : ∀ i, Bool→Z×FairTape→W i) (ml : ∀ i d,Measurable (lab i d))
    (hI : ∀ i d x y,L.r x y → ∀ᵐ s ∂fair ℕ,lab i d (x,s)=lab i d (y,s)) :
    ∃ e : BorelRelCopy L L, ∀ i d x y,∀ᵐ s ∂fair ℕ,lab i d (e.run x,s)=lab i d (e.run y,s) := by
  let V := I×Bool×Finset ℕ→ℝ≥0∞
  let c (x : Z) : V := fun i=>endExact_markGraph (lab i.1 i.2.1) x (finiteTrace i.2.2)
  have mc : Measurable c := measurable_pi_iff.2 fun i =>
    endExact_markGraph_measurableEval _ (ml i.1 i.2.1) (finiteTrace_measurable i.2.2)
  obtain ⟨e,me,ie⟩ := measurable_injection_nat_bool_of_countablySeparated (α:=V)
  have hEq (x y : Z) (h : L.r x y) : c x=c y := by
    funext i
    exact congrArg (fun μ=>μ (finiteTrace i.2.2))
      (endExact_markGraph_eq_of_ae _ (hI i.1 i.2.1 x y h))
  obtain ⟨g,hg⟩ := prime (e∘c) (me.comp mc) (fun x y h=>congrArg e (hEq x y h))
  refine ⟨g,?_⟩
  intro i d x y
  have eg := ie (hg x y)
  have : IsProbabilityMeasure (endExact_markGraph (lab i d) (g.run x)) :=
    endExact_markGraph_probability _ (ml i d) _
  exact endExact_markGraph_ae_of_eq _ (ml i d) (finiteTrace_determines _ _
    (fun n=>congrFun eg (i,d,n)))

variable {Z : Type u} [MeasurableSpace Z] {W : Type v} [MeasurableSpace W]

def endExact_mark_error (A : Z→Set FairTape) (R : Set (W×W))
    (lab : Bool→Z×FairTape→W) (x : Z) : Set (FairTape×FairTape) :=
  {p | ¬(xorDifference p∈A x ↔ (lab false (x,p.1),lab true (x,p.2))∈R)}

theorem endExact_markError_measurable (A : Z→Set FairTape) (R : Set (W×W))
    (mR : MeasurableSet R) (lab : Bool→Z×FairTape→W) (ml : ∀ d,Measurable (lab d))
    (x : Z) (mA : MeasurableSet (A x)) :
    MeasurableSet (endExact_mark_error A R lab x) := by
  let B := xorDifference ⁻¹' A x
  let C := (fun p : FairTape×FairTape => (lab false (x,p.1),lab true (x,p.2))) ⁻¹' R
  have mB : MeasurableSet B := measurable_xorDifference mA
  have mC : MeasurableSet C :=
    (((ml false).comp (measurable_const.prodMk measurable_fst)).prodMk
      ((ml true).comp (measurable_const.prodMk measurable_snd))) mR
  have e : endExact_mark_error A R lab x=(B\C)∪(C\B) := by
    ext p
    simp only [endExact_mark_error,B,C,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_preimage]
    tauto
  exact e ▸ (mB.diff mC).union (mC.diff mB)

theorem endExact_translation_recovery (A : Z→Set FairTape) (mA : ∀ x,MeasurableSet (A x))
    (R : Set (W×W)) (mR : MeasurableSet R)
    (lab : Bool→Z×FairTape→W) (ml : ∀ d,Measurable (lab d))
    {x y : Z}
    (ha : ∀ d,∀ᵐ s ∂fair ℕ,lab d (x,s)=lab d (y,s))
    (hx : ∀ q : Measure (FairTape×FairTape),q.fst=fair ℕ → q.snd=fair ℕ →
      q (endExact_mark_error A R lab x)<1/2)
    (hy : ∀ q : Measure (FairTape×FairTape),q.fst=fair ℕ → q.snd=fair ℕ →
      q (endExact_mark_error A R lab y)<1/2) :
    A x=A y := by
  ext t
  by_contra hn
  let sh (s : FairTape) := (s,shift t s)
  have msh : Measurable sh := measurable_id.prodMk (measurable_shift t)
  let q := (fair ℕ).map sh
  have eF : q.fst=fair ℕ := by
    change ((fair ℕ).map sh).map Prod.fst=fair ℕ
    rw [Measure.map_map measurable_fst msh]
    exact Measure.map_id
  have eS : q.snd=fair ℕ := by
    change ((fair ℕ).map sh).map Prod.snd=fair ℕ
    rw [Measure.map_map measurable_snd msh]
    exact fair_map_shift t
  let Bx := sh ⁻¹' endExact_mark_error A R lab x
  let By := sh ⁻¹' endExact_mark_error A R lab y
  have mx : MeasurableSet (endExact_mark_error A R lab x) :=
    endExact_markError_measurable A R mR lab ml x (mA x)
  have my : MeasurableSet (endExact_mark_error A R lab y) :=
    endExact_markError_measurable A R mR lab ml y (mA y)
  have hX : fair ℕ Bx < 1/2 := by
    rw [← Measure.map_apply msh mx]
    exact hx q eF eS
  have hY : fair ℕ By < 1/2 := by
    rw [← Measure.map_apply msh my]
    exact hy q eF eS
  have he (s : FairTape) : xorDifference (sh s)=t := xorDifference_replayShift (t,s)
  have MP : MeasurePreserving (shift t) (fair ℕ) (fair ℕ) :=
    ⟨measurable_shift t,fair_map_shift t⟩
  have hEq : Bx =ᵐ[fair ℕ] Byᶜ := by
    filter_upwards [ha false,MP.quasiMeasurePreserving.ae (ha true)] with s h1 h2
    apply propext
    change (¬(xorDifference (sh s)∈A x ↔ (lab false (x,s),lab true (x,shift t s))∈R)) ↔
      ¬(¬(xorDifference (sh s)∈A y ↔ (lab false (y,s),lab true (y,shift t s))∈R))
    rw [he,h1,h2]
    tauto
  have hsum : fair ℕ By+fair ℕ Bx=1 := by
    rw [measure_congr hEq]
    exact prob_add_prob_compl (msh my)
  have hN : (1 : ℝ≥0∞)=1/2+1/2 := by
    rw [one_div,← two_mul,ENNReal.mul_inv_cancel] <;> norm_num
  have hl := ENNReal.add_lt_add hY hX
  rw [hsum,←hN] at hl
  exact lt_irrefl _ hl

#print axioms endExact_freeze_mark_profiles
#print axioms endExact_translation_recovery

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.Transfer
noncomputable section

theorem endExact_canonical_prefix_prime {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b) :
    let N := instantiatedPrintedIntervalTheorem b hc
    let D := printedDiagramSpec N.schedule
    PrimeToEquality (⟨Prefix D b,prefixEquivalence N.L hc D b⟩ : Setoid (Diagram D)) := by
  let N := instantiatedPrintedIntervalTheorem b hc
  let D := printedDiagramSpec N.schedule
  change PrimeToEquality (⟨Prefix D b,prefixEquivalence N.L hc D b⟩ : Setoid (Diagram D))
  intro c mc hi
  obtain ⟨p,g,mg,hC,hF⟩ := printed_profile_full_diagram_copy hc hb N c mc hi
  exact ⟨⟨g,mg,fun x y=>(hF x y).symm⟩,fun x y=>(hC x).trans (hC y).symm⟩

/-- The marked-test converse has a literal physical half-error proof:
every Haar translation is an allowed test. Freeze the graph laws of
the actual row and column marks, then opposite target bits would
make the two errors complementary along that very translation. -/
theorem endExact_robust_marks_force_joint_class
    {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b)
    {X : Type f} [MeasurableSpace X] (F : Setoid X)
    {I : Type v} [Countable I] (K : I→Setoid X)
    (mK : ∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2})
    (e : X→FairTape) (me : MeasurableEmbedding e)
    (φ : endMenuActualDiagram hc→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule) b x y ↔ F.r (φ x) (φ y))
    {W : I→Type w} [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (R : ∀ i,Set (W i×W i)) (mR : ∀ i,MeasurableSet (R i))
    (lab : ∀ i,Bool→endMenuActualDiagram hc×FairTape→W i)
    (ml : ∀ i d,Measurable (lab i d))
    (hI : ∀ i d x y,F.r (φ x) (φ y) → ∀ᵐ t ∂fair ℕ,lab i d (x,t)=lab i d (y,t))
    (hHalf : ∀ i x (q : Measure (FairTape×FairTape)),q.fst=fair ℕ → q.snd=fair ℕ →
      q (endExact_mark_error (fun z=>e '' {y | (K i).r (φ z) y}) (R i) (lab i) x)<1/2) :
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule
    ∃ Ψ : Diagram D→X,Measurable Ψ ∧ (∀ z, Ψ z∈range φ) ∧
      (∀ x y,Prefix D b x y ↔ F.r (Ψ x) (Ψ y)) ∧ ∀ i x y,(K i).r (Ψ x) (Ψ y) := by
  let N := instantiatedPrintedIntervalTheorem b hc
  let D := printedDiagramSpec N.schedule
  let L : Setoid (Diagram D) := ⟨Prefix D b,prefixEquivalence N.L hc D b⟩
  have hi (i : I) (d : Bool) (x y : Diagram D) (h : L.r x y) :
      ∀ᵐ t ∂fair ℕ,lab i d (x,t)=lab i d (y,t) := hI i d x y ((hφ x y).1 h)
  obtain ⟨g,hg⟩ := endExact_freeze_mark_profiles L (endExact_canonical_prefix_prime hc hb) lab ml hi
  refine ⟨φ∘g.run,mφ.comp g.b,fun z=>⟨g.run z,rfl⟩,fun x y=>(g.rel x y).symm.trans (hφ _ _),?_⟩
  intro i x y
  let A (z : Diagram D) := e '' {u | (K i).r (φ z) u}
  have mA (z : Diagram D) : MeasurableSet (A z) := me.measurableSet_image.2
    ((measurable_const.prodMk measurable_id) (mK i))
  have eq : A (g.run x)=A (g.run y) := endExact_translation_recovery A mA (R i) (mR i) (lab i) (ml i)
    (fun d=>hg i d x y) (hHalf i (g.run x)) (hHalf i (g.run y))
  have hmem : e (φ (g.run y))∈A (g.run x) := eq.symm ▸
    (show e (φ (g.run y))∈A (g.run y) from ⟨_,(K i).refl _,rfl⟩)
  obtain ⟨z,hz,eqz⟩ := hmem
  change (K i).r (φ (g.run x)) (φ (g.run y))
  exact (me.injective eqz) ▸ hz

#print axioms endExact_robust_marks_force_joint_class

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal MeasureTheory Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Quotas
noncomputable section

def endExactCantorToUnit (t : FairTape) : unitInterval :=
  ⟨(cantorSetEquivNatToBool.symm t).val,cantorSet_subset_unitInterval
    (cantorSetEquivNatToBool.symm t).property⟩

theorem endExactCantorToUnit_injective : Injective endExactCantorToUnit :=
  fun _ _ e ↦ cantorSetEquivNatToBool.symm.injective (Subtype.ext (congrArg (fun s : unitInterval=>s.val) e))

variable {X : Type v}

/-- The unique real answer may be chosen separately per quotient class;
no globally Borel representative selector is presumed. -/
def endExactAffineClassLabel (K : Setoid X) (e : X→FairTape) (x : X) : unitInterval :=
  endExactCantorToUnit (e (Quotient.out (Quotient.mk K x)))

theorem endExactAffineClassLabel_iff (K : Setoid X) (e : X→FairTape) (he : Injective e)
    (x y : X) : endExactAffineClassLabel K e x=endExactAffineClassLabel K e y ↔ K.r x y := by
  constructor
  · intro eq
    have eOut : Quotient.out (Quotient.mk K x)=Quotient.out (Quotient.mk K y) :=
      he (endExactCantorToUnit_injective eq)
    apply Quotient.exact
    simpa only [Quotient.out_eq] using congrArg (Quotient.mk K) eOut
  · intro h
    have eq : Quotient.mk K x=Quotient.mk K y := Quotient.sound h
    exact congrArg (fun q=>endExactCantorToUnit (e (Quotient.out q))) eq

def endExactAffineReading (i : Bool) (p : unitInterval) : ℝ :=
  if i then -p.val else p.val

theorem endExactAffineReading_continuous (i : Bool) : Continuous (endExactAffineReading i) := by
  cases i
  · exact continuous_subtype_val
  · exact continuous_subtype_val.neg

theorem endExactAffineReadings_eq (p c : unitInterval) :
    (∀ i,endExactAffineReading i c≤endExactAffineReading i p) ↔ p=c := by
  constructor
  · intro h
    have h₁ : c.val≤p.val := h false
    have h₂ : -c.val≤ -p.val := h true
    exact Subtype.ext (le_antisymm (neg_le_neg_iff.1 h₂) h₁)
  · rintro rfl i
    exact le_rfl

def endExactAffineCompact (c : unitInterval) (i : Bool) : Compacts unitInterval :=
  ⟨{p | endExactAffineReading i c≤endExactAffineReading i p},
    (endExactAffineReading_continuous i).upperSemicontinuous.isClosed_preimage _ |>.isCompact⟩

theorem endExact_affine_classwise_borel [MeasurableSpace X]
    (K : Setoid X) (mK : MeasurableSet {p : X×X | K.r p.1 p.2})
    (e : X→FairTape) (he : Injective e) (a : X) :
    let _ : MeasurableSpace (Compacts unitInterval) := borel _
    MeasurableSet {p : X×Compacts unitInterval | K.r a p.1 ∧
      ∃ i,endExactAffineCompact (endExactAffineClassLabel K e p.1) i=p.2} := by
  let _ : MeasurableSpace (Compacts unitInterval) := borel _
  let _ : BorelSpace (Compacts unitInterval) := ⟨rfl⟩
  let s : Set X := {y | K.r a y}
  let c := endExactAffineClassLabel K e a
  have ms : MeasurableSet s := (measurable_const.prodMk measurable_id) mK
  have mA : MeasurableSet {k : Compacts unitInterval | ∃ i,endExactAffineCompact c i=k} := by
    have e' : {k : Compacts unitInterval | ∃ i,endExactAffineCompact c i=k}=range (endExactAffineCompact c) := rfl
    rw [e']
    exact (Set.finite_range _).measurableSet
  convert ms.prod mA using 1
  ext ⟨x,p⟩
  by_cases h : K.r a x
  · have e' := (endExactAffineClassLabel_iff K e he a x).mpr h
    simp [h,s,c,e']
  · simp [h,s]

/-- On every input-equivalence class each of the two rational-price
tests is feasible, since the single prescribed physical scalar works. -/
theorem endExact_affine_finite_prices (F K : Setoid X)
    (hK : ∀ x y,F.r x y → K.r x y)
    (e : X→FairTape) (he : Injective e) (a : X)
    (q : ({p : X×Bool | F.r a p.1})→₀ℚ) (hq : ∀ p,0≤q p) :
    ∃ c : unitInterval,quotaWeight q (fun p=>endExactAffineReading p.1.2 (endExactAffineClassLabel K e p.1.1))
      ≤ quotaWeight q (fun p=>endExactAffineReading p.1.2 c) := by
  refine ⟨endExactAffineClassLabel K e a,quotaWeight_mono hq ?_⟩
  intro p
  have eq := (endExactAffineClassLabel_iff K e he a p.1.1).mpr (hK _ _ p.2)
  rw [eq]

theorem endExact_affine_two_quotas_force_joint_class {Z : Type u}
    (K : Setoid X) (e : X→FairTape) (he : Injective e)
    (r : Z→X) (u : unitInterval)
    (h : ∀ z i,endExactAffineReading i (endExactAffineClassLabel K e (r z))≤endExactAffineReading i u) :
    ∀ x y,K.r (r x) (r y) := by
  intro x y
  apply (endExactAffineClassLabel_iff K e he _ _).1
  exact ((endExactAffineReadings_eq _ _).1 (h x)).symm.trans ((endExactAffineReadings_eq _ _).1 (h y))

#print axioms endExact_affine_classwise_borel
#print axioms endExact_affine_two_quotas_force_joint_class

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section

/-- The same actual Borel kernels, fixed ambient real code and translated
Haar tests witness failure in the affine, positive-score and strict
half-error marked arms. The last arm accepts a comparator on any
standard Borel rendering of the actual term masks. -/
theorem endExact_ordinal_countertests
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)
    (hfail : ¬∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (K : J→Setoid X) (e : X→FairTape),
      MeasurableEmbedding e ∧
      (∀ j, MeasurableSet {p : X×X | (K j).r p.1 p.2}) ∧
      (∀ j x y,F.r x y → (K j).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r) ∧
      ∀ φ : Diagram D→X,Measurable φ → (∀ x y,Prefix D b x y ↔ F.r (φ x) (φ y)) →
        (¬∃ p : J→unitInterval, ∀ j x d,
          endExactAffineReading d (endExactAffineClassLabel (K j) e (φ x))≤endExactAffineReading d (p j)) ∧
        (¬∃ q : J→Measure (FairTape×FairTape), (∀ j,IsFiniteMeasure (q j)) ∧
          ∀ j x,0<q j (endMenuHaarEvent (K j) e (φ x))) ∧
        (∀ (W : J→Type m) [∀ j,MeasurableSpace (W j)] [∀ j,StandardBorelSpace (W j)]
          (R : ∀ j,Set (W j×W j)), (∀ j,MeasurableSet (R j)) →
          ¬∃ lab : ∀ j,Bool→Diagram D×FairTape→W j,
            (∀ j d,Measurable (lab j d)) ∧
            (∀ j d x y,F.r (φ x) (φ y) → ∀ᵐ t ∂fair ℕ,lab j d (x,t)=lab j d (y,t)) ∧
            ∀ j x (q : Measure (FairTape×FairTape)),q.fst=fair ℕ → q.snd=fair ℕ →
              q (endExact_mark_error (fun z=>e '' {y | (K j).r (φ z) y}) (R j) (lab j) x)<1/2) := by
  let := upgradeStandardBorel X
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  obtain ⟨r,_,_⟩ := hE.1
  let _ : Nonempty X := ⟨r (FS (instantiatedPrintedIntervalTheorem a hc).L a).point⟩
  obtain ⟨K,mK,hK,hRule,hNo⟩ := endMenu_ordinal_failure_kernels hc hb₀ hb S T Q hQ F hE.2 hfail
  obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
  refine ⟨K,e,he,mK,hK,hRule,?_⟩
  intro φ mφ hφ
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,hp⟩
    exact hNo ⟨φ,mφ,hφ,fun j x y=>endExact_affine_two_quotas_force_joint_class (K j) e he.injective
      φ (p j) (hp j) x y⟩
  · rintro ⟨q,fq,hq⟩
    have hTail : EndMenuFixedCopyTail.{u,v,f,0} hcB F (fun j=>endMenuHaarEvent (K j) e) φ :=
      endMenu_failure_every_copy hcB hb₀ F K (fun j=>(mK j).analyticSet) hK φ mφ hφ hNo
        (fun j=>endMenuHaarEvent (K j) e)
        (fun j=>endMenuHaarEvent_measurable (K j) e he (mK j))
        (fun j _ _ h=>endMenuHaarEvent_disjoint (K j) e he.injective h)
    have hsmall : Cardinal.mk Unit<Cardinal.continuum := by simpa [Cardinal.mk_unit] using Cardinal.nat_lt_continuum 1
    exact endMenu_below_continuum_impossible hcB F _ φ hTail Unit hsmall (fun j _=>q j)
      (fun j _=>fq j) (fun j x=>⟨(),hq j x⟩)
  · intro W _ _ R mR
    rintro ⟨lab,ml,hLab,sc⟩
    obtain ⟨Ψ,mΨ,_,hΨ,hC⟩ := endExact_robust_marks_force_joint_class hcB hb₀ F K mK e he φ mφ hφ
      R mR lab ml hLab sc
    exact hNo ⟨Ψ,mΨ,hΨ,hC⟩

#print axioms endExact_ordinal_countertests

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order MeasurableSpace MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The common-copy positive spine of 18.1.1. The native requirements
are literal `intro:solution` problems over the original quotients.
Compact price requirements supply such local solutions using
`endExact_compact_quotas_local_on_joint_copy`. The lawful optima
are simultaneously fixed along the same actual further map. -/
theorem endExact_passing_cut_mixed_solutions
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hKc : ∀ j x y,F.r x y → (K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {N : Type x} [Countable N] (obsNative : N→J)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local F.r (endMenuLiftedFS.{u,f}
      (instantiatedPrintedIntervalTheorem b (countableOrdinalDown hc hb)).L b).r)
    {P : Type m} [Countable P] (obsLaw : P→J)
    (tasks : P→LocalExperiment X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R)) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (center : X) (g : Diagram D→X) (answer : ∀ i,A.Answer i) (p : ∀ j,Measure (tasks j).Space),
      Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
      (∀ j z,(K j).r center (g z)) ∧
      (∀ i z,answer i∈A.good i (g z)) ∧ (∀ j,p j∈(tasks j).Q) ∧
      ∀ j z,p j (JointSection (tasks j).S (g z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g z)) := by
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec M.schedule
  let G := endMenuLiftedFS.{u,f} M.L b
  let Z := ULift.{f} (FS M.L b).carrier
  let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
  obtain ⟨center,g,mg,hg,hClass⟩ :=
    endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hfwd hcut K hKa hKc hRule
  obtain ⟨inD,minD,hinD⟩ := (M.initial b hb₀ le_rfl).1
  obtain ⟨outD,moutD,houtD⟩ := (M.initial b hb₀ le_rfl).2
  let R : BorelRelCopy G F :=
    ⟨g∘inD∘ULift.down,mg.comp (minD.comp measurable_down),fun x y=>
      ((hinD _ _).trans (hg _ _)).symm⟩
  have rK (j : J) (z : Z) : (K j).r center (R.run z) := hClass j (inD z.down)
  let C (i : N) := Chapter1.Common.classOf (K (obsNative i)).r center
  let B (i : N) : Type p := A.carrier i (C i)
  let _ : ∀ i,MeasurableSpace (B i) := fun i=>A.ms i (C i)
  let _ : ∀ i,StandardBorelSpace (B i) := fun i=>A.std i (C i)
  let Valid (i : N) (z : Z) (d : B i) := d.val∈A.good i (R.run z)
  have loc (i : N) : ∃ s : Z→B i,Measurable s ∧
      (∀ x y,G.r x y→s x=s y) ∧ ∀ z,Valid i z (s z) :=
    hLocal i R.run ⟨R.b,fun x y=>(R.rel x y).symm⟩ center
      (fun z=>(K (obsNative i)).symm (rK (obsNative i) z))
  have ctr (j : P) : ∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ z,
        let E := JointSection (tasks j).S (R.run z)
        let C := {q : (tasks j).Q // q.val.restrict E≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val E)=(⨆ q : C,q.val.val E) := by
    obtain ⟨μ,fμ,hμ⟩ := control j center
    exact ⟨μ,fμ,fun z=>hμ (R.run z) ((K (obsLaw j)).symm (rK (obsLaw j) z))⟩
  obtain ⟨e,ans,pl,ok,pQ,pOpt⟩ := endExact_mixed_native_and_laws_on_one_copy
    (endMenuLiftedFS_prime hcB hb₀ M) R B Valid loc tasks ctr
  let H := R.run∘e.run∘ULift.up∘outD
  refine ⟨center,H,fun i=>(ans i).val,pl,R.b.comp (e.b.comp (measurable_up.comp moutD)),?_,
    fun j z=>rK j (e.run (ULift.up (outD z))),fun i z=>ok i (ULift.up (outD z)),pQ,
    fun j z=>pOpt j (ULift.up (outD z))⟩
  intro x y
  exact (houtD x y).trans ((e.rel (ULift.up (outD x)) (ULift.up (outD y))).symm.trans
    ((R.rel _ _).symm))

#print axioms endExact_passing_cut_mixed_solutions

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.AnalyticQuota
noncomputable section

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Z : Type v} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {A : Type w} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]

def endExactClassQuotaIndex {U : X→Type z} (P K : Setoid X) (a x : X) :=
  {p : Σ y,U y | P.r x p.1 ∧ K.r a p.1}

def endExactQuotaLevel (g : A→ℝ) (c : ℝ) (h : UpperSemicontinuous g) : Compacts A :=
  ⟨{u | c≤g u},(h.isClosed_preimage c).isCompact⟩

/-- Analytic incidence is only required on the one selected control class.
The original normalized rational price tests give an invariant Borel local
answer taking values in the same, unmodified compact answer space. -/
theorem endExact_compact_quotas_local_on_joint_copy
    (P K : Setoid X) (a : X) (L : Setoid Z)
    (hL : AnalyticSet {p : Z×Z | L.r p.1 p.2})
    (r : Z→X) (mr : Measurable r) (hr : ∀ z z',L.r z z'→P.r (r z) (r z'))
    (hK : ∀ z,K.r a (r z))
    {U : X→Type z} (g : ∀ x,U x→A→ℝ) (c : ∀ x,U x→ℝ)
    (hg : ∀ x i,UpperSemicontinuous (g x i))
    (hA : AnalyticSet {p : X×Compacts A | K.r a p.1 ∧
      ∃ i : U p.1,p.2=endExactQuotaLevel (g p.1 i) (c p.1 i) (hg p.1 i)})
    (hMix : ∀ x, K.r a x → JointQuotaMix (fun i : endExactClassQuotaIndex (U:=U) P K a x => g i.1.1 i.1.2))
    (hTest : ∀ x,K.r a x →
      ∀ q : endExactClassQuotaIndex (U:=U) P K a x→₀ℚ,
        (∀ i,0≤q i) → quotaMass q=1 →
        quotaWeight q (fun i=>c i.1.1 i.1.2) ≤ quotaSupport (fun u=>quotaWeight q (fun i=>g i.1.1 i.1.2 u))) :
    ∃ k : Z→A,Measurable k ∧ (∀ x y,L.r x y→ k x=k y) ∧ ∀ z i,c (r z) i≤g (r z) i (k z) := by
  let G : Set (X×Compacts A) := {p | K.r a p.1 ∧
    ∃ i : U p.1,p.2=endExactQuotaLevel (g p.1 i) (c p.1 i) (hg p.1 i)}
  let H : Set (Z×Compacts A) := {p | (r p.1,p.2)∈G}
  have hH : AnalyticSet H := pullback_analytic_compact_constraints r mr G hA
  have finite (x : Z) (n : ℕ) (p : Fin n→Z×Compacts A)
      (hp : ∀ i,L.r x (p i).1 ∧ p i∈H) : (⋂ i,((p i).2 : Set A)).Nonempty := by
    let J := endExactClassQuotaIndex (U:=U) P K a (r x)
    obtain ⟨y,hy⟩ := (compact_quotas_iff_rational_support_tests
      (fun i : J => g i.1.1 i.1.2) (fun i : J => c i.1.1 i.1.2)
      (fun i=>hg i.1.1 i.1.2) (hMix _ (hK x))).mpr (hTest _ (hK x))
    refine ⟨y,mem_iInter.mpr ?_⟩
    intro i
    have hi : (r (p i).1,(p i).2)∈G := (hp i).2
    obtain ⟨hk,j,e⟩ := hi
    let j' : J := ⟨⟨r (p i).1,j⟩,hr _ _ (hp i).1,hk⟩
    rw [e]
    exact hy j'
  obtain ⟨k,mk,hI,hVal⟩ := invariant_borel_selector_of_analytic_constraints L hL H hH finite
  refine ⟨k,mk,hI,?_⟩
  intro z i
  exact hVal z z (endExactQuotaLevel (g (r z) i) (c (r z) i) (hg (r z) i)) (L.refl z)
    (show (z,endExactQuotaLevel (g (r z) i) (c (r z) i) (hg (r z) i))∈H from ⟨hK z,i,rfl⟩)

#print axioms endExact_compact_quotas_local_on_joint_copy

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.AnalyticQuota
noncomputable section

theorem endExact_mixing_of_literal_affinity
    {V : Type u} [AddCommMonoid V] [SMul ℝ V] (B : Set V) (hB : Convex ℝ B)
    {I : Type v} (g : I→B→ℝ)
    (affine : ∀ i (x y : B) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (h : p+q=1),
      g i ⟨p • x.val+q • y.val,hB x.property y.property hp hq h⟩=p*g i x+q*g i y) :
    JointQuotaMix g := by
  intro x y p q hp hq h
  exact ⟨⟨p • x.val+q • y.val,hB x.property y.property hp hq h⟩,
    fun i=>(affine i x y p q hp hq h).ge⟩

variable {X : Type v} [TopologicalSpace X]

/-- Every quotient class has its own native compact metric answer
space and independently indexed analytic quota relation. There is
no common topology or measurable variation across those classes. -/
structure EndExactCompactField (P K : Setoid X) where
  space : Quotient K→CompactAnswerSpace.{w}
  index : Quotient K→X→Type z
  g : ∀ q x,index q x→(space q).carrier→ℝ
  c : ∀ q x,index q x→ℝ
  usc : ∀ q x i,UpperSemicontinuous (g q x i)
  analytic : ∀ a, let q := Quotient.mk K a
    AnalyticSet {p : X×Compacts (space q).carrier | K.r a p.1 ∧
      ∃ i : index q p.1,p.2=endExactQuotaLevel (g q p.1 i) (c q p.1 i) (usc q p.1 i)}
  mix : ∀ a x,K.r a x →
    let q := Quotient.mk K a
    JointQuotaMix (fun i : endExactClassQuotaIndex (U:=index q) P K a x =>g q i.1.1 i.1.2)
  test : ∀ a x,K.r a x →
    let q := Quotient.mk K a
    ∀ p : endExactClassQuotaIndex (U:=index q) P K a x→₀ℚ,
      (∀ i,0≤p i) → quotaMass p=1 →
      quotaWeight p (fun i=>c q i.1.1 i.1.2) ≤ quotaSupport (fun d=>quotaWeight p (fun i=>g q i.1.1 i.1.2 d))

theorem EndExactCompactField.local_on_class
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {P K : Setoid X}
    (B : EndExactCompactField.{v,w,z} P K) (a : X)
    {Z : Type u} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (L : Setoid Z) (hL : AnalyticSet {p : Z×Z | L.r p.1 p.2})
    (r : Z→X) (mr : Measurable r) (hr : ∀ z z',L.r z z'→P.r (r z) (r z'))
    (hK : ∀ z,K.r a (r z)) :
    let q := Quotient.mk K a
    ∃ k : Z→(B.space q).carrier,Measurable k ∧ (∀ x y,L.r x y→k x=k y) ∧
      ∀ z i,B.c q (r z) i≤B.g q (r z) i (k z) := by
  let q := Quotient.mk K a
  exact endExact_compact_quotas_local_on_joint_copy P K a L hL r mr hr hK
    (B.g q) (B.c q) (B.usc q) (B.analytic a) (B.mix a) (B.test a)

#print axioms endExact_mixing_of_literal_affinity
#print axioms EndExactCompactField.local_on_class

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order MeasurableSpace MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Positive simultaneous test, retaining native local answers, exact
optimal physical laws, native compact quota answers from finite price
tests, and every controlled marked truth set on the very same copy. -/
theorem endExact_passing_cut_all_native_requirements
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hKc : ∀ j x y,F.r x y → (K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {N : Type x} [Countable N] (obsNative : N→J)
    (A : Chapter1.Common.Problem.{x,f,f,p}
      (fun _ : N=>X) (fun i=>(K (obsNative i)).r) (fun _=>id))
    (hLocal : A.Local F.r (endMenuLiftedFS.{u,f}
      (instantiatedPrintedIntervalTheorem b (countableOrdinalDown hc hb)).L b).r)
    {P : Type m} [Countable P] (obsLaw : P→J)
    (tasks : P→LocalExperiment X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C→J)
    (Compact : let := upgradeStandardBorel X
      ∀ i : C,EndExactCompactField.{f,p,q} F (K (obsCompact i)))
    {Marks : Type*} (obsMark : Marks→J)
    (Event : Marks→X→Set FairTape)
    (_mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈Event i p.1})
    (hEvent : ∀ i x y,(K (obsMark i)).r x y → Event i x=Event i y) :
    let := upgradeStandardBorel X
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (center : X) (g : Diagram D→X) (answer : ∀ i,A.Answer i)
      (p : ∀ j,Measure (tasks j).Space)
      (d : ∀ i,(Compact i).space (Quotient.mk (K (obsCompact i)) center) |>.carrier),
      Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
      (∀ j z,(K j).r center (g z)) ∧
      (∀ i z,answer i∈A.good i (g z)) ∧ (∀ j,p j∈(tasks j).Q) ∧
      (∀ j z,p j (JointSection (tasks j).S (g z))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g z))) ∧
      (∀ i z v,
        (Compact i).c (Quotient.mk _ center) (g z) v ≤ (Compact i).g (Quotient.mk _ center) (g z) v (d i)) ∧
      ∀ i z,Event i (g z)=Event i center := by
  let := upgradeStandardBorel X
  let hcB := countableOrdinalDown hc hb
  let M := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec M.schedule
  let G := endMenuLiftedFS.{u,f} M.L b
  let Z := ULift.{f} (FS M.L b).carrier
  let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
  let _ : StandardBorelSpace (FS M.L b).carrier := fsStandard M.L b
  let := upgradeStandardBorel (FS M.L b).carrier
  let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ (FS M.L b).carrier).isClosedEmbedding.polishSpace
  let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{f} (FS M.L b).carrier))
  have hGb : MeasurableSet {p : Z×Z | G.r p.1 p.2} :=
    ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
  obtain ⟨center,g,mg,hg,hClass⟩ :=
    endExact_passing_cut_joint_copy hc hb₀ hb S T Q hQ F hfwd hcut K hKa hKc hRule
  obtain ⟨inD,minD,hinD⟩ := (M.initial b hb₀ le_rfl).1
  obtain ⟨outD,moutD,houtD⟩ := (M.initial b hb₀ le_rfl).2
  let R : BorelRelCopy G F :=
    ⟨g∘inD∘ULift.down,mg.comp (minD.comp measurable_down),fun x y=>
      ((hinD _ _).trans (hg _ _)).symm⟩
  have rK (j : J) (z : Z) : (K j).r center (R.run z) := hClass j (inD z.down)
  let H (i : N) := Chapter1.Common.classOf (K (obsNative i)).r center
  let B (i : N) : Type p := A.carrier i (H i)
  let _ : ∀ i,MeasurableSpace (B i) := fun i=>A.ms i (H i)
  let _ : ∀ i,StandardBorelSpace (B i) := fun i=>A.std i (H i)
  have loc (i : N) : ∃ s : Z→B i,Measurable s ∧
      (∀ x y,G.r x y→s x=s y) ∧ ∀ z,(s z).val∈A.good i (R.run z) :=
    hLocal i R.run ⟨R.b,fun x y=>(R.rel x y).symm⟩ center
      (fun z=>(K (obsNative i)).symm (rK (obsNative i) z))
  choose s ms is vs using loc
  let Cq (i : C) := Quotient.mk (K (obsCompact i)) center
  have hC (i : C) := (Compact i).local_on_class center G hGb.analyticSet R.run R.b
    (fun x y h=>(R.rel x y).2 h) (rK (obsCompact i))
  choose k mk ik vk using hC
  choose e me ie using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α:=B i)
  choose eC meC ieC using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α:=( (Compact i).space (Cq i)).carrier)
  let Obs : N⊕C→Z→FairTape := Sum.elim (fun i z=>e i (s i z)) (fun i z=>eC i (k i z))
  have hObs (i : N⊕C) : ∃ s : Z→FairTape,
      Measurable s ∧ (∀ x y,G.r x y→s x=s y) ∧ ∀ z,s z=Obs i z := by
    cases i with
    | inl i => exact ⟨Obs (.inl i),(me i).comp (ms i),fun x y h=>congrArg (e i) (is i x y h),fun _=>rfl⟩
    | inr i => exact ⟨Obs (.inr i),(meC i).comp (mk i),fun x y h=>congrArg (eC i) (ik i x y h),fun _=>rfl⟩
  have ctr (j : P) : ∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ z,
        let E := JointSection (tasks j).S (R.run z)
        let C := {q : (tasks j).Q // q.val.restrict E≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val E)=(⨆ q : C,q.val.val E) := by
    obtain ⟨μ,fμ,hμ⟩ := control j center
    exact ⟨μ,fμ,fun z=>hμ (R.run z) ((K (obsLaw j)).symm (rK (obsLaw j) z))⟩
  obtain ⟨l,ans,pl,ok,pQ,pOpt⟩ := endExact_mixed_native_and_laws_on_one_copy
    (endMenuLiftedFS_prime hcB hb₀ M) R (fun _=>FairTape) (fun i z d=>d=Obs i z) hObs tasks ctr
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  let H := R.run∘l.run∘ULift.up∘outD
  have constant (i : N⊕C) (z : Z) : Obs i (l.run z₀)=Obs i (l.run z) :=
    (ok i z₀).symm.trans (ok i z)
  refine ⟨center,H,fun i=>(s i (l.run z₀)).val,pl,fun i=>k i (l.run z₀),
    R.b.comp (l.b.comp (measurable_up.comp moutD)),?_,fun j z=>rK j (l.run (ULift.up (outD z))),
    ?_,pQ,fun j z=>pOpt j (ULift.up (outD z)),?_,?_⟩
  · intro x y
    exact (houtD x y).trans ((l.rel (ULift.up (outD x)) (ULift.up (outD y))).symm.trans ((R.rel _ _).symm))
  · intro i z
    have eq := ie i (constant (.inl i) (ULift.up (outD z)))
    change (s i (l.run z₀)).val∈A.good i (R.run (l.run (ULift.up (outD z))))
    exact eq.symm ▸ vs i (l.run (ULift.up (outD z)))
  · intro i z v
    have eq := ieC i (constant (.inr i) (ULift.up (outD z)))
    change _ ≤ (Compact i).g (Cq i) (R.run (l.run (ULift.up (outD z)))) v (k i (l.run z₀))
    exact eq.symm ▸ vk i (l.run (ULift.up (outD z))) v
  · intro i z
    exact (hEvent i _ _ (rK (obsMark i) (l.run (ULift.up (outD z))))).symm

#print axioms endExact_passing_cut_all_native_requirements

end
end InvariantsUniversality.Chapter18

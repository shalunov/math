module
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Max
public import CountableRelativeMaharam
public import LocalMultiplicityIntegrated
@[expose] public section
open Set Function
open scoped Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u

/-- The actual earlier bit slots in a bank of successive finite fair
words. The outer axis is allowed to be singular. -/
def EarlierBits {I : Type u} [LinearOrder I] (i : I) (n : ℕ) :=
  {p : I×(ℕ×ℕ) // (p.1 < i ∨ (p.1=i ∧ p.2.1 < n)) ∧ p.2.2 < p.2.1+1}

theorem earlier_fair_bits_lt {I : Type u} [LinearOrder I] {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (i : I) (n : ℕ) (hi : #(Set.Iio i) < κ) :
    #(EarlierBits i n) < κ := by
  have hcut : #(Set.Iic i) < κ := by
    rw [← Set.Iio_insert,Cardinal.mk_insert Set.self_notMem_Iio]
    exact Cardinal.add_one_lt_of_lt hκ.le hi
  let f : EarlierBits i n → Set.Iic i × (ℕ×ℕ) :=
    fun q => (⟨q.1.1,q.2.1.elim le_of_lt (fun h => h.1.le)⟩,q.1.2)
  have hf : Injective f := by
    intro a b e
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : Set.Iic i × (ℕ×ℕ) => x.1.1) e) (congrArg (fun x : Set.Iic i × (ℕ×ℕ) => x.2) e)
  refine (Cardinal.mk_le_of_injective hf).trans_lt ?_
  simp only [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0,
    Cardinal.aleph0_mul_aleph0]
  exact Cardinal.mul_lt_of_lt hκ.le hcut hκ

theorem initial_ordinal_earlier_fair_bits_lt (κ : Cardinal.{u}) (hκ : ℵ₀ < κ)
    (i : κ.ord.ToType) (n : ℕ) :
    #(EarlierBits i n) < κ :=
  earlier_fair_bits_lt hκ i n (by simpa using (Cardinal.mk_Iio_lt i (by simp)))

/-- Every observed event bank from those earlier slots is below the type,
even if events repeat. No cofinality or regularity of the type is needed. -/
theorem earlier_fair_event_range_lt {I : Type u} [LinearOrder I] {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (i : I) (n : ℕ) (hi : #(Set.Iio i) < κ)
    {X : Type u} (events : EarlierBits i n→Set X) :
    #(Set.range events) < κ :=
  (Cardinal.mk_range_le).trans_lt (earlier_fair_bits_lt hκ i n hi)

#print axioms initial_ordinal_earlier_fair_bits_lt
#print axioms earlier_fair_event_range_lt

open MeasureTheory Filter
open scoped ENNReal symmDiff
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility

variable {X : Type u} [large : MeasurableSpace X]

@[instance_reducible] def BankField (small : MeasurableSpace X) (E : Set (Set X)) : MeasurableSpace X :=
  MeasurableSpace.generateFrom ({V : Set X | @MeasurableSet X small V} ∪ E)

theorem bankField_le (small : MeasurableSpace X) (h : small≤large)
    (E : Set (Set X)) (hE : ∀ A∈E, @MeasurableSet X large A) : BankField small E≤large := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  exact hA.elim (fun hA => h A hA) (hE A)

/-- Explicit measured-algebra lower bound on each positive restriction.
A bank of size below κ cannot generate a positive restriction over the base,
even allowing null modifications. -/
def RelativeLocalLower (μ : @Measure X large) (small : MeasurableSpace X) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set X), @MeasurableSet X large A → μ A≠0 →
    ∀ E : Set (Set X), #E < κ → (∀ V∈E, @MeasurableSet X large V) →
      ¬ (∀ B : Set X, @MeasurableSet X large B → B⊆A →
        ∃ V : Set X, @MeasurableSet X (BankField small E) V ∧
          (∀ᵐ x ∂μ, x∈B ↔ x∈A∩V))

theorem relativeAtomless_after_small_bank (μ : @Measure X large)
    (small : MeasurableSpace X) (_h : small≤large) {κ : Cardinal.{u}}
    (hlower : RelativeLocalLower (large := large) μ small κ)
    (E : Set (Set X)) (hCard : #E < κ) (hE : ∀ A∈E, @MeasurableSet X large A) :
    RelativeAtomless (large := large) μ (BankField small E) := by
  classical
  intro A hA hpos
  obtain ⟨B,hOb⟩ := not_forall.mp (hlower A hA hpos E hCard hE)
  have hb : @MeasurableSet X large B := by by_contra h; exact hOb (fun hh => (h hh).elim)
  have hba : B⊆A := by by_contra h; exact hOb (fun _ hh => (h hh).elim)
  refine ⟨B,hb,hba,?_⟩
  intro V hV hv
  exact hOb (fun _ _ => ⟨viewMap X (BankField small E) ⁻¹' V,
    viewMap_measurable (large := BankField small E) le_rfl hV,hv⟩)

def Before {I : Type u} [LT I] (x y : I×ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1=y.1 ∧ x.2<y.2)

theorem before_wellFounded {I : Type u} [LinearOrder I] [WellFoundedLT I] :
    WellFounded (Before (I := I)) := by
  have wf₁ : WellFounded ((·<·) : I→I→Prop) := wellFounded_lt
  have wf₂ : WellFounded ((·<·) : ℕ→ℕ→Prop) := wellFounded_lt
  refine (wf₁.prod_lex wf₂).mono fun a b h => ?_
  obtain ⟨i,n⟩ := a
  obtain ⟨j,m⟩ := b
  rcases h with h | ⟨rfl,h⟩
  · exact Prod.Lex.left n m h
  · exact Prod.Lex.right i h

/-- Raw stages retain only the physical measurable word and the actual
approximating event. No type correctness proof presupposes validity of
an earlier raw history. -/
structure RawFairStage (X : Type u) (m : MeasurableSpace X) (n : ℕ) where
  read : X→Fin n→Bool
  measurable : @Measurable X (Fin n→Bool) m _ read
  approximation : Set X

def previousBank {I : Type u} [LinearOrder I] (p : I×ℕ)
    (prev : (q : I×ℕ)→Before q p→RawFairStage X large (q.2+1)) :
    EarlierBits p.1 p.2→Set X :=
  fun s => {x | (prev (s.1.1,s.1.2.1) s.2.1).read x ⟨s.1.2.2,s.2.2⟩ = true}

theorem previousBank_measurable {I : Type u} [LinearOrder I] (p : I×ℕ)
    (prev : (q : I×ℕ)→Before q p→RawFairStage X large (q.2+1))
    (s : EarlierBits p.1 p.2) : @MeasurableSet X large (previousBank (large := large) p prev s) := by
  let r := prev (s.1.1,s.1.2.1) s.2.1
  have hb : @Measurable X Bool large _ (fun x => r.read x ⟨s.1.2.2,s.2.2⟩) :=
    (@measurable_pi_iff _ _ _ large _ r.read).mp r.measurable ⟨s.1.2.2,s.2.2⟩
  exact hb (measurableSet_singleton true)

def transfiniteCurrentStage (μ : @Measure X large) (small : MeasurableSpace X)
    (hsmall : small≤large) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hlower : RelativeLocalLower (large := large) μ small κ) (p : κ.ord.ToType×ℕ)
    (prev : (q : κ.ord.ToType×ℕ)→Before q p→RawFairStage X large (q.2+1)) :
    ObservableStage (large := large) μ := by
  let E := Set.range (previousBank (large := large) p prev)
  have hE : ∀ A∈E, @MeasurableSet X large A := by
    rintro _ ⟨s,rfl⟩
    exact previousBank_measurable (large := large) p prev s
  have hCard : #E < κ := Cardinal.mk_range_le.trans_lt (initial_ordinal_earlier_fair_bits_lt κ hκ p.1 p.2)
  exact ObservableStage.mk (large := large) (μ := μ) (BankField small E)
    (bankField_le (large := large) small hsmall E hE)
    (relativeAtomless_after_small_bank (large := large) μ small hsmall hlower E hCard hE)

theorem exists_transfinite_fair_stages (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (small : MeasurableSpace X) (hsmall : small≤large)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hlower : RelativeLocalLower (large := large) μ small κ)
    (T : κ.ord.ToType→Set X) (hT : ∀ i, @MeasurableSet X large (T i)) :
    ∃ out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1),
      ∀ p, ∃ B : ObservableFairBlock (large := large) μ
          (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p (fun q _ => out q)) (p.2+1) (T p.1),
        ObservableFairBlock.read (large := large) B=(out p).read ∧
          ObservableFairBlock.D (large := large) B=(out p).approximation := by
  classical
  let step (p : κ.ord.ToType×ℕ) (prev : (q : κ.ord.ToType×ℕ)→Before q p→RawFairStage X large (q.2+1)) :=
    Classical.choice (exists_observable_fair_block (large := large) μ
      (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p prev) (p.2+1) (T p.1) (hT p.1))
  let F (p : κ.ord.ToType×ℕ) (prev : (q : κ.ord.ToType×ℕ)→Before q p→RawFairStage X large (q.2+1)) :
      RawFairStage X large (p.2+1) :=
    ⟨ObservableFairBlock.read (large := large) (step p prev),
      ObservableFairBlock.measurable (large := large) (step p prev),
      ObservableFairBlock.D (large := large) (step p prev)⟩
  let wf : WellFounded (Before (I := κ.ord.ToType)) := before_wellFounded
  let out := wf.fix F
  refine ⟨out,fun p => ⟨step p (fun q _ => out q), ?_,?_⟩⟩
  · exact (congrArg RawFairStage.read (wf.fix_eq F p)).symm
  · exact (congrArg RawFairStage.approximation (wf.fix_eq F p)).symm

#print axioms relativeAtomless_after_small_bank
#print axioms exists_transfinite_fair_stages

abbrev OrdinalFairTape (κ : Cardinal.{u}) :=
  (p : κ.ord.ToType×ℕ)→Fin (p.2+1)→Bool

def ordinalTapeMap {κ : Cardinal.{u}} (small : MeasurableSpace X)
    (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1)) :
    X → View X small × OrdinalFairTape κ :=
  fun x => (viewMap X small x,fun p => (out p).read x)

theorem ordinalTapeMap_measurable {κ : Cardinal.{u}} (small : MeasurableSpace X)
    (hsmall : small≤large) (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1)) :
    @Measurable X (View X small × OrdinalFairTape κ) large _ (ordinalTapeMap (large := large) small out) := by
  apply (viewMap_measurable (large := large) hsmall).prodMk
  exact (@measurable_pi_iff _ _ _ large _ (fun x p => (out p).read x)).mpr (fun p => (out p).measurable)

theorem ordinalTapeMap_bit_in_pullback {κ : Cardinal.{u}} (small : MeasurableSpace X)
    (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1)) (p : κ.ord.ToType×ℕ)
    (i : Fin (p.2+1)) :
    @MeasurableSet X ((inferInstance : MeasurableSpace (View X small × OrdinalFairTape κ)).comap
      (ordinalTapeMap (large := large) small out)) {x | (out p).read x i=true} := by
  let Y := View X small × OrdinalFairTape κ
  let V : Set Y := {y | y.2 p i=true}
  have hv : @Measurable Y Bool _ _ (fun y => y.2 p i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply p).comp measurable_snd)
  exact ⟨V,hv (measurableSet_singleton true),rfl⟩

theorem transfiniteStage_le_tape_pullback (μ : @Measure X large)
    (small : MeasurableSpace X) (hsmall : small≤large) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hlower : RelativeLocalLower (large := large) μ small κ)
    (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1)) (p : κ.ord.ToType×ℕ) :
    (ObservableStage.field (large := large)
      (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p (fun q _ => out q))) ≤
      (inferInstance : MeasurableSpace (View X small × OrdinalFairTape κ)).comap
        (ordinalTapeMap (large := large) small out) := by
  change BankField small (Set.range (previousBank (large := large) p (fun q _ => out q))) ≤ _
  apply MeasurableSpace.generateFrom_le
  rintro A (hA | ⟨s,rfl⟩)
  · obtain ⟨V,hV,he⟩ := view_covers_observable (large := large) hsmall hA
    exact ⟨Prod.fst ⁻¹' V,measurable_fst hV,he⟩
  · exact ordinalTapeMap_bit_in_pullback (large := large) small out
      (s.1.1,s.1.2.1) ⟨s.1.2.2,s.2.2⟩

set_option maxHeartbeats 900000 in
/-- All originally measurable events of an uncountable homogeneous row
pull back modulo null from one actual observable/tape map. Here the
homogeneity input is the literal local lower-generation condition. -/
theorem transfinite_fair_tape_recovers_generation (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (small : MeasurableSpace X) (hsmall : small≤large)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hlower : RelativeLocalLower (large := large) μ small κ)
    (T : κ.ord.ToType→Set X) (hT : ∀ i, @MeasurableSet X large (T i))
    (hgen : ∀ A : Set X, @MeasurableSet X large A →
      ∃ C : Set X, @MeasurableSet X (BankField small (Set.range T)) C ∧
        (∀ᵐ x ∂μ, x∈C ↔ x∈A)) :
    ∃ out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1),
      (∀ p, ∃ B : ObservableFairBlock (large := large) μ
          (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p (fun q _ => out q))
          (p.2+1) (T p.1), ObservableFairBlock.read (large := large) B=(out p).read ∧
            ObservableFairBlock.D (large := large) B=(out p).approximation) ∧
      ∀ A : Set X, @MeasurableSet X large A →
        ∃ W : Set (View X small × OrdinalFairTape κ), MeasurableSet W ∧
          ∀ᵐ x ∂μ, ordinalTapeMap (large := large) small out x∈W ↔ x∈A := by
  classical
  obtain ⟨out,hout⟩ := exists_transfinite_fair_stages (large := large) μ small hsmall hκ hlower T hT
  let Y := View X small × OrdinalFairTape κ
  let F : X→Y := ordinalTapeMap (large := large) small out
  let M := (inferInstance : MeasurableSpace Y).comap F
  have hbase : small≤M := by
    intro A hA
    obtain ⟨V,hV,he⟩ := view_covers_observable (large := large) hsmall hA
    exact ⟨Prod.fst ⁻¹' V,measurable_fst hV,he⟩
  have hD (p : κ.ord.ToType×ℕ) : @MeasurableSet X M (out p).approximation := by
    obtain ⟨B,rread,rD⟩ := hout p
    have hle := transfiniteStage_le_tape_pullback (large := large) μ small hsmall hκ hlower out p
    have hE : ∀ A∈wordObservations (out p).read, @MeasurableSet X M A := by
      rintro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact ordinalTapeMap_bit_in_pullback (large := large) small out p i
    have hNext := finiteObservedExtension_le_of_events _ M hle _ hE
    apply hNext (out p).approximation
    rw [← rread,← rD]
    exact ObservableFairBlock.realized (large := large) B
  have hRecover (i : κ.ord.ToType) :
      ∃ W : Set Y, MeasurableSet W ∧ (∀ᵐ x ∂μ, F x∈W ↔ x∈T i) := by
    let D (j : ℕ) := (out (i,j)).approximation
    have hmass (j : ℕ) : μ (T i∆D j) ≤ ((2:ENNReal)⁻¹)^(j+1) * μ univ := by
      obtain ⟨B,_,rD⟩ := hout (i,j)
      have he := Measure.le_iff.mp (ObservableFairBlock.error (large := large) B)
        Set.univ MeasurableSet.univ
      rw [Measure.smul_apply,smul_eq_mul,observable_total (large := large) μ _ _,
        observable_total (large := large) μ _ _,rD] at he
      exact he
    have hsum : (∑' j, μ (T i∆D j)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmass)
      rw [ENNReal.tsum_mul_right]
      have hp (j : ℕ) : ((2:ENNReal)⁻¹)^(j+1) ≤ ((2:ENNReal)⁻¹)^j :=
        pow_le_pow_of_le_one bot_le ENNReal.one_half_lt_one.le (Nat.le_succ j)
      have hs : (∑' j, ((2:ENNReal)⁻¹)^(j+1)) ≤ 2 := by
        simpa only [ENNReal.tsum_geometric_two] using ENNReal.tsum_le_tsum hp
      exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (by norm_num) hs) (measure_ne_top μ univ)
    let Dlim : Set X := ⋃ N : ℕ, ⋂ j : ℕ, D (N+j)
    have hDlim : @MeasurableSet X M Dlim :=
      @MeasurableSet.iUnion _ _ M _ _ (fun N => @MeasurableSet.iInter _ _ M _ _
        (fun j => hD (i,N+j)))
    obtain ⟨V,hV,he⟩ := hDlim
    refine ⟨V,hV,?_⟩
    have havoid : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x∉T i∆D j := ae_eventually_notMem hsum
    filter_upwards [havoid] with x hx
    obtain ⟨N,hN⟩ := eventually_atTop.1 hx
    have hEq (j : ℕ) (hj : N≤j) : x∈D j ↔ x∈T i := by
      have hh := hN j hj
      simp only [Set.mem_symmDiff] at hh
      tauto
    rw [show F x∈V ↔ x∈Dlim from Set.ext_iff.mp he x]
    change x∈(⋃ N : ℕ, ⋂ j : ℕ, D (N+j)) ↔ x∈T i
    simp only [Set.mem_iUnion,Set.mem_iInter]
    exact ⟨fun ⟨a,ha⟩ => (hEq (a+N) (Nat.le_add_left _ _)).mp (ha N),
      fun hxi => ⟨N,fun j => (hEq (N+j) (Nat.le_add_right _ _)).mpr hxi⟩⟩
  have hAll : ∀ A : Set X, @MeasurableSet X (BankField small (Set.range T)) A →
      ∃ W : Set Y, MeasurableSet W ∧ (∀ᵐ x ∂μ, F x∈W ↔ x∈A) := by
    intro A hm
    induction A,hm using MeasurableSpace.generateFrom_induction with
    | hC A hA _ =>
      rcases hA with hA | ⟨i,rfl⟩
      · obtain ⟨V,hV,rfl⟩ := hbase A hA
        exact ⟨V,hV,ae_of_all _ fun _ => Iff.rfl⟩
      · exact hRecover i
    | empty => exact ⟨∅,MeasurableSet.empty,ae_of_all _ fun _ => Iff.rfl⟩
    | compl A hA ih =>
      obtain ⟨W,hW,hEq⟩ := ih
      exact ⟨Wᶜ,hW.compl,hEq.mono fun _ hx => not_congr hx⟩
    | iUnion A hA ih =>
      choose W hW hEq using ih
      have hall : ∀ᵐ x ∂μ, ∀ n, F x∈W n ↔ x∈A n := ae_all_iff.2 hEq
      refine ⟨⋃ n,W n,MeasurableSet.iUnion hW,?_⟩
      filter_upwards [hall] with x hx
      simpa only [Set.mem_iUnion] using exists_congr hx
  refine ⟨out,hout,fun A hA => ?_⟩
  obtain ⟨C,hC,hEq⟩ := hgen A hA
  obtain ⟨W,hW,hEq'⟩ := hAll C hC
  refine ⟨W,hW,?_⟩
  filter_upwards [hEq',hEq] with x hx' hx
  exact hx'.trans hx

#print axioms transfinite_fair_tape_recovers_generation

abbrev LexStage (κ : Cardinal.{u}) := κ.ord.ToType ×ₗ ℕ

def ordinalCylinder {κ : Cardinal.{u}} (s : Finset (LexStage κ)) (w : OrdinalFairTape κ) :
    Set (OrdinalFairTape κ) :=
  {z | ∀ p∈s, z (ofLex p)=w (ofLex p)}

def StageMass {κ : Cardinal.{u}} (p : LexStage κ) : ENNReal :=
  ((2:ENNReal)⁻¹)^((ofLex p).2+1)

theorem measurable_ordinalCylinder {κ : Cardinal.{u}} (s : Finset (LexStage κ)) (w : OrdinalFairTape κ) :
    MeasurableSet (ordinalCylinder s w) := by
  have he : ordinalCylinder s w = ⋂ p : s, (fun z : OrdinalFairTape κ => z (ofLex p.1)) ⁻¹' {w (ofLex p.1)} := by
    ext z
    exact ⟨fun h => Set.mem_iInter.2 fun p => h p.1 p.2,
      fun h p hp => Set.mem_iInter.1 h ⟨p,hp⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun p =>
    (measurable_pi_apply (ofLex p.1)) (measurableSet_singleton (w (ofLex p.1)))

theorem earlier_word_test_measurable (μ : @Measure X large) (small : MeasurableSpace X)
    (hsmall : small≤large) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hlower : RelativeLocalLower (large := large) μ small κ)
    (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1))
    (p q : κ.ord.ToType×ℕ) (hpq : Before q p) (w : Fin (q.2+1)→Bool) :
    @MeasurableSet X (ObservableStage.field (large := large)
      (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p (fun q _ => out q)))
      {x | (out q).read x=w} := by
  let E := Set.range (previousBank (large := large) p (fun q _ => out q))
  change @MeasurableSet X (BankField small E) _
  have he : {x | (out q).read x=w} =
      ⋂ i, {x | (out q).read x i=w i} := by
    ext x
    exact ⟨fun h => Set.mem_iInter.2 fun i => congrFun h i,
      fun h => funext fun i => Set.mem_iInter.1 h i⟩
  rw [he]
  refine @MeasurableSet.iInter _ _ (BankField small E) _ _ fun i => ?_
  have hm : @MeasurableSet X (BankField small E) {x | (out q).read x i=true} :=
    MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨⟨(q.1,q.2,i),hpq,i.isLt⟩,rfl⟩)
  cases hwi : w i
  · have hc : {x | (out q).read x i=false} = {x | (out q).read x i=true}ᶜ := by
      ext x
      cases (out q).read x i <;> simp
    rw [hc]
    exact hm.compl
  · exact hm

set_option maxHeartbeats 850000 in
/-- All finite cylinder laws over any original base event, with no bound
on the cardinal of the ordinal bank. -/
theorem transfinite_fair_cylinder_law (μ : @Measure X large) (small : MeasurableSpace X)
    (hsmall : small≤large) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hlower : RelativeLocalLower (large := large) μ small κ)
    (out : (p : κ.ord.ToType×ℕ)→RawFairStage X large (p.2+1))
    (T : κ.ord.ToType→Set X)
    (hout : ∀ p, ∃ B : ObservableFairBlock (large := large) μ
          (transfiniteCurrentStage (large := large) μ small hsmall hκ hlower p (fun q _ => out q))
          (p.2+1) (T p.1), ObservableFairBlock.read (large := large) B=(out p).read ∧
            ObservableFairBlock.D (large := large) B=(out p).approximation)
    (U : Set X) (hU : @MeasurableSet X small U)
    (s : Finset (LexStage κ)) (w : OrdinalFairTape κ) :
    μ (U∩{x | (fun p => (out p).read x)∈ordinalCylinder s w}) =
      (∏ p ∈ s, StageMass p) * μ U := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    simp [ordinalCylinder]
  | insert p s hlt ih =>
    let P : Set X := U∩{x | (fun q => (out q).read x)∈ordinalCylinder s w}
    let E := Set.range (previousBank (large := large) (ofLex p) (fun q _ => out q))
    have hP : @MeasurableSet X (BankField small E) P := by
      have hU0 : @MeasurableSet X (BankField small E) U :=
        MeasurableSpace.measurableSet_generateFrom (Or.inl hU)
      refine hU0.inter ?_
      have he : {x | (fun q => (out q).read x)∈ordinalCylinder s w} =
          ⋂ q : s, {x | (out (ofLex q.1)).read x=w (ofLex q.1)} := by
        ext x
        exact ⟨fun h => Set.mem_iInter.2 fun q => h q.1 q.2,
          fun h q hq => Set.mem_iInter.1 h ⟨q,hq⟩⟩
      rw [he]
      exact @MeasurableSet.iInter _ _ (BankField small E) _ _ fun q =>
        earlier_word_test_measurable (large := large) μ small hsmall hκ hlower out (ofLex p) (ofLex q.1)
          (Prod.Lex.lt_iff.mp (hlt q.1 q.2)) (w (ofLex q.1))
    obtain ⟨B,hread,_⟩ := hout (ofLex p)
    have hlaw := ObservableFairBlock.law_on_event (large := large) μ B P hP (w (ofLex p))
    rw [hread] at hlaw
    have he : U∩{x | (fun q => (out q).read x)∈ordinalCylinder (insert p s) w} =
        P∩{x | (out (ofLex p)).read x=w (ofLex p)} := by
      ext x
      simp only [P,ordinalCylinder,Set.mem_inter_iff,Set.mem_ofPred_eq,Finset.mem_insert]
      constructor
      · rintro ⟨hx,hAll⟩
        exact ⟨⟨hx,fun q hq => hAll q (Or.inr hq)⟩,hAll p (Or.inl rfl)⟩
      · rintro ⟨⟨hx,hOld⟩,hNew⟩
        refine ⟨hx,fun q hq => ?_⟩
        rcases hq with rfl | hq
        · exact hNew
        · exact hOld q hq
    have hp : p∉s := fun hp => lt_irrefl p (hlt p hp)
    rw [he,hlaw,show μ P = _ from ih,Finset.prod_insert hp,StageMass,mul_assoc]

#print axioms transfinite_fair_cylinder_law

def ordinalCylinderFamily (κ : Cardinal.{u}) : Set (Set (OrdinalFairTape κ)) :=
  {A | A=∅ ∨ ∃ s w, A=ordinalCylinder s w}

theorem ordinalCylinderFamily_pi (κ : Cardinal.{u}) : IsPiSystem (ordinalCylinderFamily κ) := by
  intro P hP Q hQ hne
  rcases hP with rfl | ⟨s,w,rfl⟩
  · exact Or.inl (by simp)
  rcases hQ with rfl | ⟨t,v,rfl⟩
  · exact Or.inl (by simp)
  classical
  obtain ⟨z,hzs,hzt⟩ := hne
  refine Or.inr ⟨s∪t,z,?_⟩
  ext x
  constructor
  · rintro ⟨hs,ht⟩ p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hs p hp).trans (hzs p hp).symm
    · exact (ht p hp).trans (hzt p hp).symm
  · intro hx
    exact ⟨fun p hp => (hx p (Finset.mem_union_left t hp)).trans (hzs p hp),
      fun p hp => (hx p (Finset.mem_union_right s hp)).trans (hzt p hp)⟩

theorem ordinalCylinderFamily_generates (κ : Cardinal.{u}) :
    (MeasurableSpace.pi : MeasurableSpace (OrdinalFairTape κ)) =
      MeasurableSpace.generateFrom (ordinalCylinderFamily κ) := by
  classical
  let M := MeasurableSpace.generateFrom (ordinalCylinderFamily κ)
  apply le_antisymm
  · have hy : @Measurable (OrdinalFairTape κ) (OrdinalFairTape κ) M MeasurableSpace.pi id := by
      refine (@measurable_pi_iff _ _ _ M _ id).mpr fun j => ?_
      intro A _
      let expand (p : Fin (j.2+1)→Bool) : OrdinalFairTape κ :=
        fun i => if h : j=i then h ▸ p else fun _ => false
      let C (p : Fin (j.2+1)→Bool) :=
        if p∈A then ordinalCylinder {toLex j} (expand p) else ∅
      have htest (p : Fin (j.2+1)→Bool) :
          ordinalCylinder {toLex j} (expand p) = {z : OrdinalFairTape κ | z j=p} := by
        ext z
        simp [ordinalCylinder,expand]
      have he : (fun z : OrdinalFairTape κ => id z j) ⁻¹' A = ⋃ p, C p := by
        ext z
        constructor
        · intro hz
          apply Set.mem_iUnion.mpr
          refine ⟨z j,?_⟩
          have hz' : z j∈A := hz
          simp [C,hz',htest]
        · intro hz
          obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hz
          by_cases h : p∈A
          · have hz' : z j=p := by simpa [C,h,htest] using hp
            change z j∈A
            rwa [hz']
          · simp [C,h] at hp
      rw [he]
      refine @MeasurableSet.iUnion _ _ M _ _ fun p => ?_
      apply MeasurableSpace.measurableSet_generateFrom
      by_cases h : p∈A
      · exact Or.inr ⟨{toLex j},expand p,by simp [C,h]⟩
      · exact Or.inl (by simp [C,h])
    exact fun _ hA => hy hA
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases hA with rfl | ⟨s,w,rfl⟩
    · exact @MeasurableSet.empty _ MeasurableSpace.pi
    · exact measurable_ordinalCylinder s w

theorem ordinal_fair_probability_unique (κ : Cardinal.{u}) {η ξ : Measure (OrdinalFairTape κ)}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (hEq : ∀ s w, η (ordinalCylinder s w)=ξ (ordinalCylinder s w)) : η=ξ := by
  refine ext_of_generate_finite (ordinalCylinderFamily κ) (ordinalCylinderFamily_generates κ)
    (ordinalCylinderFamily_pi κ) ?_ (by simp)
  rintro _ (rfl | ⟨s,w,rfl⟩)
  · simp
  · exact hEq s w

theorem ordinal_probability_product_from_cylinder_law (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (hμ : μ ≠ 0) (small : MeasurableSpace X) (hsmall : small≤large)
    (κ : Cardinal.{u}) (read : X→OrdinalFairTape κ)
    (hr : @Measurable X (OrdinalFairTape κ) large _ read)
    (hlaw : ∀ (U : Set X), @MeasurableSet X small U →
      ∀ (s : Finset (LexStage κ)) (w : OrdinalFairTape κ),
        μ (U∩(read ⁻¹' ordinalCylinder s w)) =
          (∏ p ∈ s, StageMass p) * μ U) :
    ∃ η : Measure (OrdinalFairTape κ), IsProbabilityMeasure η ∧
      (∀ s w, η (ordinalCylinder s w) = ∏ p ∈ s, StageMass p) ∧
      @Measure.map X (View X small × OrdinalFairTape κ) large _
        (fun x => (viewMap X small x,read x)) μ =
        (observable (large := large) μ hsmall univ).prod η := by
  let Tape := OrdinalFairTape κ
  let η : Measure Tape := (μ univ)⁻¹ • @Measure.map X Tape large _ read μ
  have hpos : μ univ ≠ 0 := fun e => hμ (Measure.measure_univ_eq_zero.mp e)
  have htop : μ univ ≠ ∞ := measure_ne_top μ univ
  have hηtotal : η univ=1 := by
    change ((μ univ)⁻¹ • @Measure.map X Tape large _ read μ) univ = _
    rw [Measure.smul_apply,smul_eq_mul,
      @Measure.map_apply X Tape large _ μ read hr _ MeasurableSet.univ,preimage_univ,
      ENNReal.inv_mul_cancel hpos htop]
  let hηp : IsProbabilityMeasure η := ⟨hηtotal⟩
  have hηread (s : Finset (LexStage κ)) (w : Tape) : η (ordinalCylinder s w) =
      ∏ p ∈ s, StageMass p := by
    change ((μ univ)⁻¹ • @Measure.map X Tape large _ read μ) (ordinalCylinder s w) = _
    rw [Measure.smul_apply,smul_eq_mul,
      @Measure.map_apply X Tape large _ μ read hr _ (measurable_ordinalCylinder s w),
      ← univ_inter (read ⁻¹' ordinalCylinder s w),
      hlaw univ (@MeasurableSet.univ X small),mul_comm _ (μ univ),ENNReal.inv_mul_cancel_left hpos htop]
  refine ⟨η,hηp,hηread,?_⟩
  let F : X→View X small × Tape := fun x => (viewMap X small x,read x)
  have hf : @Measurable X (View X small × Tape) large _ F :=
    (viewMap_measurable (large := large) hsmall).prodMk hr
  apply Measure.ext_prod
  intro V A hV hA
  let U := viewMap X small ⁻¹' V
  have hUsmall : @MeasurableSet X small U :=
    viewMap_measurable (large := small) (le_rfl : small≤small) hV
  let vR := @Measure.map X Tape large _ read (@Measure.restrict X large μ U)
  have ht : vR univ = μ U := by
    change (@Measure.map X Tape large _ read (@Measure.restrict X large μ U)) univ = _
    rw [@Measure.map_apply X Tape large _ _ _ hr _ MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  let hfinite : IsFiniteMeasure vR := ⟨ht.symm ▸ measure_lt_top μ U⟩
  have hmeasure : vR = μ U • η := by
    apply ext_of_generate_finite (ordinalCylinderFamily κ)
      (ordinalCylinderFamily_generates κ) (ordinalCylinderFamily_pi κ)
    · intro C hC
      rcases hC with rfl | ⟨s,w,rfl⟩
      · simp
      · change (@Measure.map X Tape large _ read (@Measure.restrict X large μ U)) _ = _
        rw [@Measure.map_apply X Tape large _ _ _ hr _ (measurable_ordinalCylinder s w),
          @Measure.restrict_apply X large μ U _ (hr (measurable_ordinalCylinder s w)),
          inter_comm,hlaw U hUsmall,Measure.smul_apply,smul_eq_mul,hηread,mul_comm]
    · rw [ht,Measure.smul_apply,smul_eq_mul,hηtotal,mul_one]
  change (@Measure.map X (View X small × Tape) large _ F μ) (V ×ˢ A) = _
  rw [@Measure.map_apply X _ large _ μ F hf _ (hV.prod hA),Measure.prod_prod,
    observable_apply (large := large) μ hsmall _ hV,inter_univ]
  have he : F ⁻¹' (V ×ˢ A) = (read ⁻¹' A) ∩ U := by
    ext x
    exact and_comm
  rw [he,← @Measure.restrict_apply X large μ U _ (hr hA),
    ← @Measure.map_apply X Tape large _ _ _ hr _ hA]
  change vR A = _
  rw [hmeasure,Measure.smul_apply,smul_eq_mul]

#print axioms ordinal_fair_probability_unique
#print axioms ordinal_probability_product_from_cylinder_law

/-- Relative Maharam product at an uncountable type, without any
regularity assumption on that type. The base remains an arbitrary
observable sub-sigma-field; the fair tape has the full exact product law
and recovers every original event modulo null. -/
theorem transfinite_relative_product_representation (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (hμ : μ ≠ 0)
    (small : MeasurableSpace X) (hsmall : small≤large)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hlower : RelativeLocalLower (large := large) μ small κ)
    (T : κ.ord.ToType→Set X) (hT : ∀ i, @MeasurableSet X large (T i))
    (hgen : ∀ A : Set X, @MeasurableSet X large A →
      ∃ C : Set X, @MeasurableSet X (BankField small (Set.range T)) C ∧
        (∀ᵐ x ∂μ, x∈C ↔ x∈A)) :
    ∃ (read : X→OrdinalFairTape κ) (η : Measure (OrdinalFairTape κ)),
      @Measurable X (OrdinalFairTape κ) large _ read ∧ IsProbabilityMeasure η ∧
      (∀ s w, η (ordinalCylinder s w) = ∏ p ∈ s, StageMass p) ∧
      @Measure.map X (View X small × OrdinalFairTape κ) large _
        (fun x => (viewMap X small x,read x)) μ =
        (observable (large := large) μ hsmall univ).prod η ∧
      ∀ A : Set X, @MeasurableSet X large A →
        ∃ W : Set (View X small × OrdinalFairTape κ), MeasurableSet W ∧
          ∀ᵐ x ∂μ, (viewMap X small x,read x)∈W ↔ x∈A := by
  obtain ⟨out,hout,hread⟩ := transfinite_fair_tape_recovers_generation (large := large)
    μ small hsmall hκ hlower T hT hgen
  let read : X→OrdinalFairTape κ := fun x p => (out p).read x
  have hr : @Measurable X (OrdinalFairTape κ) large _ read :=
    (@measurable_pi_iff _ _ _ large _ read).mpr fun p => (out p).measurable
  have hl := transfinite_fair_cylinder_law (large := large) μ small hsmall hκ hlower out T hout
  obtain ⟨η,hη,hηlaw,hprod⟩ :=
    ordinal_probability_product_from_cylinder_law (large := large) μ hμ small hsmall κ read hr hl
  exact ⟨read,η,hr,hη,hηlaw,hprod,hread⟩

#print axioms transfinite_relative_product_representation

open RelativeDivisibility MeasureTheory Filter
open scoped ENNReal NNReal

variable {X : Type u} [large : MeasurableSpace X]

def RelativeGenerators (μ : @Measure X large) (small : MeasurableSpace X)
    (E : Set X) (S : Set (Set X)) : Prop :=
  (∀ A∈S,@MeasurableSet X large A) ∧
  ∀ B : Set X,@MeasurableSet X large B→B⊆E→
    ∃ V : Set X,@MeasurableSet X (BankField small S) V ∧
      (∀ᵐ x∂μ,x∈B ↔ x∈E∩V)

def relativeGeneratingTypes (μ : @Measure X large) (small : MeasurableSpace X) (E : Set X) :
    Set Cardinal.{u} :=
  {κ | ∃ S : Set (Set X),RelativeGenerators (large := large) μ small E S ∧ #S=κ}

theorem relativeGeneratingTypes_nonempty (μ : @Measure X large) (small : MeasurableSpace X)
    (E : Set X) : (relativeGeneratingTypes (large := large) μ small E).Nonempty := by
  let S := {A : Set X | @MeasurableSet X large A}
  refine ⟨#S, S, ⟨fun _ h=>h,fun B mB hB=>⟨B,?_ ,?_⟩⟩,rfl⟩
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inr mB)
  · exact Eventually.of_forall fun x=>⟨fun h=>⟨hB h,h⟩,fun h=>h.2⟩

def relativeMeasuredType (μ : @Measure X large) (small : MeasurableSpace X) (E : Set X) :
    Cardinal.{u} :=
  sInf (relativeGeneratingTypes (large := large) μ small E)

theorem relativeMeasuredType_min (μ : @Measure X large) (small : MeasurableSpace X) (E : Set X) :
    IsLeast (relativeGeneratingTypes (large := large) μ small E)
      (relativeMeasuredType (large := large) μ small E) := by
  unfold relativeMeasuredType
  exact ⟨csInf_mem (relativeGeneratingTypes_nonempty (large := large) μ small E),fun _ h=>csInf_le' h⟩

theorem relativeGenerators_shrink (μ : @Measure X large) (small : MeasurableSpace X)
    {E D : Set X} (hd : D⊆E) {S : Set (Set X)}
    (hS : RelativeGenerators (large := large) μ small E S) :
    RelativeGenerators (large := large) μ small D S := by
  refine ⟨hS.1,fun B mB hB=>?_⟩
  obtain ⟨V,mV,hV⟩ := hS.2 B mB (hB.trans hd)
  exact ⟨V,mV,hV.mono (fun x h=>⟨fun hx=>⟨hB hx,(h.mp hx).2⟩,fun hx=>h.mpr ⟨hd hx.1,hx.2⟩⟩)⟩

theorem relativeMeasuredType_shrink (μ : @Measure X large) (small : MeasurableSpace X)
    {E D : Set X} (hd : D⊆E) :
    relativeMeasuredType (large := large) μ small D≤relativeMeasuredType (large := large) μ small E := by
  obtain ⟨S,g,e⟩ := (relativeMeasuredType_min (large := large) μ small E).1
  exact (relativeMeasuredType_min (large := large) μ small D).2
    ⟨S,relativeGenerators_shrink (large := large) μ small hd g,e⟩

def RelativelyHomogeneous (μ : @Measure X large) (small : MeasurableSpace X)
    (E : Set X) (κ : Cardinal.{u}) : Prop :=
  @MeasurableSet X large E ∧ μ E≠0 ∧
  ∀ D⊆E,@MeasurableSet X large D→μ D≠0 → relativeMeasuredType (large := large) μ small D=κ

theorem exists_positive_homogeneous_restriction (μ : @Measure X large)
    (small : MeasurableSpace X) {E : Set X} (mE : @MeasurableSet X large E) (pE : μ E≠0) :
    ∃ D⊆E,∃ κ,RelativelyHomogeneous (large := large) μ small D κ := by
  let ts := {κ : Cardinal.{u} | ∃ D⊆E,@MeasurableSet X large D ∧ μ D≠0 ∧
    relativeMeasuredType (large := large) μ small D=κ}
  have ne : ts.Nonempty := ⟨_,E,subset_rfl,mE,pE,rfl⟩
  obtain ⟨κ,⟨D,hD,mD,pD,eq⟩,least⟩ := WellFounded.has_min wellFounded_lt ts ne
  refine ⟨D,hD,κ,mD,pD,fun F hF mF pF=>?_⟩
  apply le_antisymm ((relativeMeasuredType_shrink (large := large) μ small hF).trans_eq eq)
  exact le_of_not_gt (least _ ⟨F,hF.trans hD,mF,pF,rfl⟩)

theorem relativelyHomogeneous_localLower {μ : @Measure X large} {small : MeasurableSpace X}
    {κ : Cardinal.{u}} (H : RelativelyHomogeneous (large := large) μ small univ κ) :
    RelativeLocalLower (large := large) μ small κ := by
  intro A mA pA S hS hm hg
  have lo := (relativeMeasuredType_min (large := large) μ small A).2
    (show #S ∈ relativeGeneratingTypes (large := large) μ small A from ⟨S,⟨hm,hg⟩,rfl⟩)
  rw [H.2.2 A (subset_univ _) mA pA] at lo
  exact hS.not_ge lo

@[instance_reducible] def observableTraceField (small : MeasurableSpace X) (D : Set X) : MeasurableSpace X where
  MeasurableSet' A := ∃ B : Set X,@MeasurableSet X small B ∧ A∩D=B∩D
  measurableSet_empty := ⟨∅,@MeasurableSet.empty X small,rfl⟩
  measurableSet_compl := by
    intro A hA
    obtain ⟨B,hB,eq⟩ := hA
    refine ⟨Bᶜ,hB.compl,?_⟩
    have e (x : X) (hx : x∈D) : x∈A↔x∈B := by
      have he := Set.ext_iff.mp eq x
      simpa only [mem_inter_iff,hx,and_true] using he
    exact Set.ext (fun x=>⟨fun hx=>⟨fun h=>hx.1 ((e x hx.2).mpr h),hx.2⟩,
      fun hx=>⟨fun h=>hx.1 ((e x hx.2).mp h),hx.2⟩⟩)
  measurableSet_iUnion := by
    intro A hA
    choose B mB eq using hA
    refine ⟨⋃ n,B n,@MeasurableSet.iUnion _ _ small _ _ mB,?_⟩
    simp only [iUnion_inter,eq]

omit large in
theorem bankField_trace_of_fixed (small : MeasurableSpace X) {D : Set X} {S : Set (Set X)}
    (fixed : ∀ E∈S,D⊆E ∨ D⊆Eᶜ) :
    BankField small S≤observableTraceField small D := by
  apply MeasurableSpace.generateFrom_le
  intro A hA
  apply hA.elim (fun h=>⟨A,h,rfl⟩)
  intro hA
  rcases fixed A hA with h | h
  · exact ⟨univ,@MeasurableSet.univ X small,by rw [inter_eq_right.mpr h,univ_inter]⟩
  · refine ⟨∅,@MeasurableSet.empty X small,?_⟩
    rw [empty_inter]
    exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x hA' hD=>h hD hA')

omit large in
theorem bankField_empty (small : MeasurableSpace X) : BankField small ∅=small := by
  unfold BankField
  simp only [union_empty,MeasurableSpace.generateFrom_measurableSet]

theorem finite_relative_generators_have_zero_patch (μ : @Measure X large)
    (small : MeasurableSpace X) {E : Set X} (mE : @MeasurableSet X large E) (pos : μ E≠0)
    {S : Set (Set X)} (hS : S.Finite) (gen : RelativeGenerators (large := large) μ small E S) :
    ∃ D⊆E,@MeasurableSet X large D ∧ μ D≠0 ∧ relativeMeasuredType (large := large) μ small D=0 := by
  classical
  let _ : Finite S := hS.to_subtype
  let T := S→Bool
  let _ : Finite T := Pi.finite
  let bin (x : X) (t : S) : Bool := decide (x∈t.1)
  let C (v : T) := E∩⋂ t : S,if v t then t.1 else (t.1)ᶜ
  have Ueq : E=⋃ v,C v := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨bin x,⟨hx, mem_iInter.mpr fun t=>?_⟩⟩
      by_cases h : x∈t.1
      · simp [bin,h]
      · simp [bin,h]
    · intro hx
      exact (mem_iUnion.mp hx).choose_spec.1
  obtain ⟨v,hv⟩ : ∃ v,μ (C v)≠0 := by
    by_contra! hz
    exact pos (Ueq.symm ▸ measure_iUnion_null hz)
  let D := C v
  have hd : D⊆E := inter_subset_left
  have mD : @MeasurableSet X large D := mE.inter (@MeasurableSet.iInter _ _ large _ _
    (fun t : S=>by split; exact gen.1 t.1 t.2; exact (gen.1 t.1 t.2).compl))
  have fixed : ∀ A∈S,D⊆A ∨ D⊆Aᶜ := by
    intro A hA
    have h (x : X) (hx : x∈D) := mem_iInter.mp hx.2 (⟨A,hA⟩ : S)
    cases eq : v ⟨A,hA⟩
    · exact Or.inr (fun x hx=>by simpa only [eq,Bool.false_eq_true,ite_false] using h x hx)
    · exact Or.inl (fun x hx=>by simpa only [eq,ite_true] using h x hx)
  have gg := relativeGenerators_shrink (large := large) μ small hd gen
  have nil : RelativeGenerators (large := large) μ small D ∅ := by
    refine ⟨fun _ h=>False.elim h,fun B mB hB=>?_⟩
    obtain ⟨V,mV,eV⟩ := gg.2 B mB hB
    obtain ⟨W,mW,ew⟩ := (bankField_trace_of_fixed small fixed) V mV
    refine ⟨W,by rwa [bankField_empty],?_⟩
    rwa [inter_comm D V,ew,inter_comm] at eV
  refine ⟨D,hd,mD,hv,le_antisymm ?_ bot_le⟩
  exact (relativeMeasuredType_min (large := large) μ small D).2
    ⟨∅,nil,Cardinal.mk_eq_zero _⟩

theorem homogeneous_type_zero_or_infinite {μ : @Measure X large}
    {small : MeasurableSpace X} {E : Set X} {κ : Cardinal.{u}}
    (H : RelativelyHomogeneous (large := large) μ small E κ) : κ=0 ∨ ℵ₀≤κ := by
  by_cases hi : ℵ₀≤κ
  · exact Or.inr hi
  obtain ⟨S,gen,eq⟩ := (relativeMeasuredType_min (large := large) μ small E).1
  rw [H.2.2 E subset_rfl H.1 H.2.1] at eq
  have fin : S.Finite := @Set.toFinite _ _ (Cardinal.mk_lt_aleph0_iff.mp (eq.symm ▸ lt_of_not_ge hi))
  obtain ⟨D,hD,mD,pD,z⟩ := finite_relative_generators_have_zero_patch (large := large) μ small H.1 H.2.1 fin gen
  exact Or.inl ((H.2.2 D hD mD pD).symm.trans z)

#print axioms exists_positive_homogeneous_restriction
#print axioms homogeneous_type_zero_or_infinite
#print axioms relativelyHomogeneous_localLower

theorem relativeGenerators_restrict_iff (μ : @Measure X large) (small : MeasurableSpace X)
    {A : Set X} (mA : @MeasurableSet X large A) (S : Set (Set X)) :
    RelativeGenerators (large := large) (μ.restrict A) small univ S ↔
      RelativeGenerators (large := large) μ small A S := by
  constructor
  · rintro ⟨mS,h⟩
    refine ⟨mS,fun B mB hB=>?_⟩
    obtain ⟨V,mV,hV⟩ := h B mB (subset_univ _)
    rw [ae_restrict_iff' mA] at hV
    exact ⟨V,mV,hV.mono fun x hv=>⟨fun hb=>⟨hB hb,(hv (hB hb)).mp hb |>.2⟩,
      fun hw=>(hv hw.1).mpr ⟨mem_univ _,hw.2⟩⟩⟩
  · rintro ⟨mS,h⟩
    refine ⟨mS,fun B mB _=>?_⟩
    obtain ⟨V,mV,hV⟩ := h (A∩B) (mA.inter mB) inter_subset_left
    refine ⟨V,mV,?_⟩
    rw [ae_restrict_iff' mA]
    exact hV.mono (fun x e hx=>⟨fun hb=>⟨mem_univ _,(e.mp ⟨hx,hb⟩).2⟩,
      fun hb=>(e.mpr ⟨hx,hb.2⟩).2⟩)

theorem relativeMeasuredType_restrict (μ : @Measure X large) (small : MeasurableSpace X)
    {A : Set X} (mA : @MeasurableSet X large A) :
    relativeMeasuredType (large := large) (μ.restrict A) small univ=
      relativeMeasuredType (large := large) μ small A := by
  unfold relativeMeasuredType
  congr 1
  ext k
  constructor
  · rintro ⟨S,h,e⟩
    exact ⟨S,(relativeGenerators_restrict_iff (large := large) μ small mA S).mp h,e⟩
  · rintro ⟨S,h,e⟩
    exact ⟨S,(relativeGenerators_restrict_iff (large := large) μ small mA S).mpr h,e⟩

theorem relativeMeasuredType_congr_AC (μ r : @Measure X large) (small : MeasurableSpace X)
    (hμr : μ≪r) (hrμ : r≪μ) (A : Set X) :
    relativeMeasuredType (large := large) μ small A=relativeMeasuredType (large := large) r small A := by
  unfold relativeMeasuredType
  congr 1
  ext k
  constructor
  · rintro ⟨S,⟨hS,h⟩,e⟩
    exact ⟨S,⟨hS,fun B mB hB=>by obtain ⟨V,mV,hV⟩ := h B mB hB; exact ⟨V,mV,hrμ.ae_le hV⟩⟩,e⟩
  · rintro ⟨S,⟨hS,h⟩,e⟩
    exact ⟨S,⟨hS,fun B mB hB=>by obtain ⟨V,mV,hV⟩ := h B mB hB; exact ⟨V,mV,hμr.ae_le hV⟩⟩,e⟩

theorem RelativelyHomogeneous.equivalent {μ r : @Measure X large}
    {small : MeasurableSpace X} {A : Set X} {κ : Cardinal.{u}}
    (H : RelativelyHomogeneous (large := large) μ small A κ) (hm : μ≪r) (hr : r≪μ) :
    RelativelyHomogeneous (large := large) r small A κ :=
  ⟨H.1,fun h=>H.2.1 (hm h),fun D hD mD pD=>
    (relativeMeasuredType_congr_AC (large := large) μ r small hm hr D).symm.trans
      (H.2.2 D hD mD (fun h=>pD (hr h)))⟩

theorem RelativelyHomogeneous.restrict {μ : @Measure X large}
    {small : MeasurableSpace X} {A : Set X} {κ : Cardinal.{u}}
    (H : RelativelyHomogeneous (large := large) μ small A κ) :
    RelativelyHomogeneous (large := large) (μ.restrict A) small univ κ := by
  refine ⟨MeasurableSet.univ,by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using H.2.1,
    fun D _ mD pD=>?_⟩
  have hA := H.1
  rw [← relativeMeasuredType_restrict (large := large) _ _ mD,Measure.restrict_restrict mD,
    relativeMeasuredType_restrict (large := large) _ _ (mD.inter hA)]
  exact H.2.2 (D∩A) inter_subset_right (mD.inter hA) (by rwa [Measure.restrict_apply mD] at pD)

theorem relativeComplete_from_generators {μ : @Measure X large} {small : MeasurableSpace X} {S : Set (Set X)}
    (gen : RelativeGenerators (large := large) μ small univ S) :
    ∀ A : Set X,@MeasurableSet X large A→
      ∃ V : Set X,@MeasurableSet X (BankField small S) V ∧ (∀ᵐ x∂μ,x∈V ↔ x∈A) := by
  intro A mA
  obtain ⟨V,mV,hV⟩ := gen.2 A mA (subset_univ _)
  exact ⟨V,mV,hV.mono (fun _ h=>⟨fun hx=>h.mpr ⟨mem_univ _,hx⟩,fun hx=>(h.mp hx).2⟩)⟩

theorem homogeneous_zero_complete {μ : @Measure X large} {small : MeasurableSpace X}
    (H : RelativelyHomogeneous (large := large) μ small univ 0) :
    ∀ A : Set X,@MeasurableSet X large A →
      ∃ V : Set X,@MeasurableSet X small V ∧ (∀ᵐ x∂μ,x∈V↔x∈A) := by
  obtain ⟨S,gen,eq⟩ := (relativeMeasuredType_min (large := large) μ small univ).1
  rw [H.2.2 univ subset_rfl MeasurableSet.univ H.2.1] at eq
  have hE : S=∅ := Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp eq)
  subst S
  intro A mA
  obtain ⟨V,mV,hV⟩ := relativeComplete_from_generators (large := large) gen A mA
  exact ⟨V,bankField_empty small ▸ mV,hV⟩

theorem homogeneous_countable_product_recovered (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large)
    (H : RelativelyHomogeneous (large := large) μ small univ ℵ₀) :
    ∃ (f : X→FairTape) (η : Measure FairTape),
      @Measurable X FairTape large _ f ∧ IsProbabilityMeasure η ∧
      (∀ n w,η (fairPrefix n w)=∏ j∈Finset.range n,((2:ENNReal)⁻¹)^(j+1)) ∧
      @Measure.map X (View X small × FairTape) large _ (fun x=>(viewMap X small x,f x)) μ =
        (observable (large := large) μ hs univ).prod η ∧
      ∀ A : Set X,@MeasurableSet X large A→
        ∃ V : Set (View X small × FairTape),MeasurableSet V ∧
          ∀ᵐ x∂μ,(viewMap X small x,f x)∈V ↔ x∈A := by
  obtain ⟨S,gen,eq⟩ := (relativeMeasuredType_min (large := large) μ small univ).1
  rw [H.2.2 univ subset_rfl MeasurableSet.univ H.2.1] at eq
  have hEq : #(ULift.{u} ℕ)=#S := by
    rw [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0,eq]
  obtain ⟨e : ULift.{u} ℕ≃S⟩ := Cardinal.eq.mp hEq
  let T (n : ℕ) := (e ⟨n⟩).1
  have hR : range T=S := by
    ext A
    exact ⟨fun ⟨n,h⟩=>h ▸ (e ⟨n⟩).2,fun h=>⟨(e.symm ⟨A,h⟩).down,by
      change (e (e.symm ⟨A,h⟩)).1=A
      rw [Equiv.apply_symm_apply]⟩⟩
  have rA := relativeAtomless_after_small_bank (large := large) μ small hs
    (relativelyHomogeneous_localLower (large := large) H) ∅
    (by simpa only [Cardinal.mk_eq_zero] using Cardinal.aleph0_pos) (by simp)
  rw [bankField_empty] at rA
  exact countable_relative_product_representation (large := large) μ
    (fun h=>H.2.1 (by rw [h]; rfl)) hs rA T (fun n=>gen.1 _ (e ⟨n⟩).2)
    (by rw [hR]; exact relativeComplete_from_generators (large := large) gen)

theorem homogeneous_uncountable_product_recovered (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large) {κ : Cardinal.{u}} (hκ : ℵ₀<κ)
    (H : RelativelyHomogeneous (large := large) μ small univ κ) :
    ∃ (f : X→OrdinalFairTape κ) (η : Measure (OrdinalFairTape κ)),
      @Measurable X (OrdinalFairTape κ) large _ f ∧ IsProbabilityMeasure η ∧
      (∀ s w,η (ordinalCylinder s w)=∏ j∈s,StageMass j) ∧
      @Measure.map X (View X small × OrdinalFairTape κ) large _ (fun x=>(viewMap X small x,f x)) μ =
        (observable (large := large) μ hs univ).prod η ∧
      ∀ A : Set X,@MeasurableSet X large A→
        ∃ V : Set (View X small × OrdinalFairTape κ),MeasurableSet V ∧
          ∀ᵐ x∂μ,(viewMap X small x,f x)∈V ↔ x∈A := by
  obtain ⟨S,gen,eq⟩ := (relativeMeasuredType_min (large := large) μ small univ).1
  rw [H.2.2 univ subset_rfl MeasurableSet.univ H.2.1] at eq
  obtain ⟨e : κ.ord.ToType≃S⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans eq.symm)
  let T (n : κ.ord.ToType) := (e n).1
  have hR : range T=S := by
    ext A
    exact ⟨fun ⟨n,h⟩=>h ▸ (e n).2,fun h=>⟨e.symm ⟨A,h⟩,by
      change (e (e.symm ⟨A,h⟩)).1=A
      rw [Equiv.apply_symm_apply]⟩⟩
  exact transfinite_relative_product_representation (large := large) μ
    (fun h=>H.2.1 (by rw [h]; rfl)) small hs hκ (relativelyHomogeneous_localLower (large := large) H)
    T (fun n=>gen.1 _ (e n).2)
    (by rw [hR]; exact relativeComplete_from_generators (large := large) gen)

#print axioms homogeneous_zero_complete
#print axioms homogeneous_countable_product_recovered
#print axioms homogeneous_uncountable_product_recovered

open InvariantsAndUniversality.MeasureGeometry

theorem measure_equivalent_to_density_support {W : Type*} [MeasurableSpace W]
    (μ r : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure r] (h : r≪μ) :
    ∃ A : Set W,MeasurableSet A ∧ r≪μ.restrict A ∧ μ.restrict A≪r := by
  let f := r.rnDeriv μ
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  let A := {x | f x≠0}
  have mA : MeasurableSet A := (mf (measurableSet_singleton (0:ENNReal))).compl
  have eq : μ.withDensity f=r := Measure.withDensity_rnDeriv_eq _ _ h
  have aeEq (p : W→Prop) : (∀ᵐ x∂r,p x)↔∀ᵐ x∂μ.restrict A,p x :=
    eq ▸ ae_withDensity_iff_ae_restrict mf
  refine ⟨A,mA,Measure.AbsolutelyContinuous.mk fun B _ hB=>?_,
    Measure.AbsolutelyContinuous.mk fun B _ hB=>?_⟩
  · have hn : ∀ᵐ x∂μ.restrict A,x∉B := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hB)
    have he := ae_iff.mp ((aeEq (·∉B)).mpr hn)
    simpa only [not_not,Set.ofPred_mem_eq] using he
  · have hn : ∀ᵐ x∂r,x∉B := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hB)
    have he := ae_iff.mp ((aeEq (·∉B)).mp hn)
    simpa only [not_not,Set.ofPred_mem_eq] using he

theorem map_density_for_physical_chart {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    (μ : Measure W) {f : W→V} (hf : Measurable f) {d : V→ENNReal} (hd : Measurable d) :
    (μ.withDensity (d∘f)).map f=(μ.map f).withDensity d := by
  refine Measure.ext fun E mE=>?_
  rw [Measure.map_apply hf mE,withDensity_apply _ (hf mE),withDensity_apply _ mE,
    Measure.restrict_map hf mE,lintegral_map hd hf]
  rfl

theorem normalize_relative_subrow (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large)
    (base : Measure (View X small)) [IsFiniteMeasure base]
    (hAC : observable (large := large) μ hs univ≪base) :
    ∃ (A : Set (View X small)) (r : @Measure X large),
      MeasurableSet A ∧ @IsFiniteMeasure X large r ∧ r≪μ ∧ μ≪r ∧
      observable (large := large) r hs univ=base.restrict A := by
  let _ : MeasurableSpace X := large
  let β := observable (large := large) μ hs univ
  obtain ⟨A,mA,h1,h2⟩ := measure_equivalent_to_density_support base β hAC
  let f := viewMap X small
  have mf := viewMap_measurable (large := large) hs
  have eqβ : μ.map f=β := by simp only [β,observable,Measure.restrict_univ]; rfl
  let d := (base.restrict A).rnDeriv β
  have md : Measurable d := Measure.measurable_rnDeriv _ _
  let r := μ.withDensity (d∘f)
  have hprod : r.map f=base.restrict A := by
    change (μ.withDensity (d∘f)).map f=_
    rw [map_density_for_physical_chart μ mf md,eqβ]
    exact Measure.withDensity_rnDeriv_eq _ _ h2
  have hrfin : @IsFiniteMeasure X large r := ⟨by
    have h := congrArg (fun σ : Measure (View X small)=>σ univ) hprod
    rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ] at h
    rw [h]; exact measure_lt_top _ _⟩
  have positive : ∀ᵐ x∂μ,d (f x)≠0 := by
    have h : ∀ᵐ y ∂μ.map f,0<d y := eqβ.symm ▸ h1.ae_le (Measure.rnDeriv_pos h2)
    exact ((ae_map_iff (μ := μ) (f := f) (p := fun y=>0<d y) mf.aemeasurable
      (md (t := Set.Ioi 0) measurableSet_Ioi)).mp h).mono fun _ h=>h.ne'
  refine ⟨A,r,mA,hrfin,withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (md.comp mf).aemeasurable positive,?_⟩
  simpa only [observable,Measure.restrict_univ] using hprod

theorem distinct_homogeneous_types_singular (μ r : @Measure X large)
    [@IsFiniteMeasure X large μ] [@IsFiniteMeasure X large r]
    (small : MeasurableSpace X) {a b : Cardinal.{u}}
    (hμ : RelativelyHomogeneous (large := large) μ small univ a)
    (hr : RelativelyHomogeneous (large := large) r small univ b) (hab : a≠b) :
    μ.MutuallySingular r := by
  let _ : MeasurableSpace X := large
  by_contra hn
  let w := μ⊓r
  have hw : w≠0 := fun he=>hn (Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr he))
  let _ : @IsFiniteMeasure X large w := isFiniteMeasure_of_le μ inf_le_left
  obtain ⟨D,mD,hD,kD⟩ := measure_equivalent_to_density_support μ w
    (Measure.absolutelyContinuous_of_le inf_le_left)
  obtain ⟨E,mE,hE,kE⟩ := measure_equivalent_to_density_support r w
    (Measure.absolutelyContinuous_of_le inf_le_right)
  have d : μ D≠0 := fun z=>hw (Measure.absolutelyContinuous_zero_iff.mp
    (show w≪0 from Measure.restrict_zero_set z ▸ hD))
  have e : r E≠0 := fun z=>hw (Measure.absolutelyContinuous_zero_iff.mp
    (show w≪0 from Measure.restrict_zero_set z ▸ hE))
  have ht : relativeMeasuredType (large := large) w small univ=a := by
    rw [relativeMeasuredType_congr_AC (large := large) w (μ.restrict D) small hD kD,
      relativeMeasuredType_restrict (large := large) μ small mD]
    exact hμ.2.2 D (subset_univ _) mD d
  have ht' : relativeMeasuredType (large := large) w small univ=b := by
    rw [relativeMeasuredType_congr_AC (large := large) w (r.restrict E) small hE kE,
      relativeMeasuredType_restrict (large := large) r small mE]
    exact hr.2.2 E (subset_univ _) mE e
  exact hab (ht.symm.trans ht')

def RecoveredMarkedHomogeneousRow (small : MeasurableSpace X) (hs : small≤large)
    (base : Measure (View X small)) (r : @Measure X large) : Prop :=
  @IsFiniteMeasure X large r ∧
    ∃ (A : Set (View X small)) (κ : Cardinal.{u}),MeasurableSet A ∧
      observable (large := large) r hs univ=base.restrict A ∧
      RelativelyHomogeneous (large := large) r small univ κ

theorem exists_normalized_homogeneous_subrow (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (pos : μ≠0) (small : MeasurableSpace X) (hs : small≤large)
    (base : Measure (View X small)) [IsFiniteMeasure base]
    (hAC : observable (large := large) μ hs univ≪base) :
    ∃ r : @Measure X large,r≪μ ∧ RecoveredMarkedHomogeneousRow (large := large) small hs base r := by
  let _ : MeasurableSpace X := large
  obtain ⟨A,_,κ,hA⟩ := exists_positive_homogeneous_restriction (large := large)
    μ small (E := univ) MeasurableSet.univ (fun h=>pos (Measure.measure_univ_eq_zero.mp h))
  have hac : observable (large := large) (μ.restrict A) hs univ≪base := by
    rw [observable,Measure.restrict_univ]
    apply (Measure.AbsolutelyContinuous.map
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self : μ.restrict A≤μ))
      (viewMap_measurable (large := large) hs)).trans
    simpa only [observable,Measure.restrict_univ] using hAC
  obtain ⟨B,r,mB,rf,hR,hAR,mark⟩ := normalize_relative_subrow (large := large) (μ.restrict A) small hs base hac
  exact ⟨r,hR.trans Measure.restrict_le_self.absolutelyContinuous,rf,B,κ,mB,mark,hA.restrict.equivalent hAR hR⟩

theorem observable_map_ac_in_generated {I : Type*} (small : MeasurableSpace X) (hs : small≤large)
    (base : Measure (View X small)) (G : I→@Measure X large)
    (hg : ∀ i,observable (large := large) (G i) hs univ≪base)
    (m : @Measure X large) (hm : @CountablyGeneratedAC X I large G m) :
    observable (large := large) m hs univ≪base := by
  let _ : MeasurableSpace X := large
  obtain ⟨J,_,ac⟩ := hm
  change (m.restrict univ).map (viewMap X small)≪base
  rw [Measure.restrict_univ]
  have mf := viewMap_measurable (large := large) hs
  apply (ac.map mf).trans
  rw [Measure.map_sum mf.aemeasurable]
  exact Measure.absolutelyContinuous_sum_left (fun j=>by
    simpa only [observable,Measure.restrict_univ] using hg j.1)

set_option maxHeartbeats 1500000 in
theorem generated_homogeneous_marked_bank_recovered {I : Type*}
    (small : MeasurableSpace X) (hs : small≤large) (base : Measure (View X small))
    [IsFiniteMeasure base] (G : I→@Measure X large)
    (hg : ∀ i,observable (large := large) (G i) hs univ≪base) :
    ∃ J : Set (@Measure X large),
      (∀ r∈J,RecoveredMarkedHomogeneousRow (large := large) small hs base r) ∧
      J.Pairwise (fun x y=>x.MutuallySingular y) ∧
      ∀ μ : @Measure X large, @IsFiniteMeasure X large μ →
        (@CountablyGeneratedAC X I large G μ ↔
          @CountablyGeneratedAC X J large (fun j=>j.1) μ) := by
  let _ : MeasurableSpace X := large
  let B := {r : @Measure X large | @CountablyGeneratedAC X I large G r ∧
    RecoveredMarkedHomogeneousRow (large := large) small hs base r}
  let K := {D : Set (@Measure X large) | D⊆B ∧ D.Pairwise (fun a b=>a.MutuallySingular b)}
  obtain ⟨J,mx⟩ := zorn_subset K (fun C hC chain => by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun D hD=>subset_sUnion_of_mem hD⟩
    · intro x hx
      obtain ⟨D,hD,hd⟩ := mem_sUnion.mp hx
      exact (hC hD).1 hd
    · intro x hx y hy hxy
      obtain ⟨D,hD,xd⟩ := mem_sUnion.mp hx
      obtain ⟨E,hE,ye⟩ := mem_sUnion.mp hy
      rcases eq_or_ne D E with rfl | ne
      · exact (hC hD).2 xd ye hxy
      · rcases chain hD hE ne with le | le
        · exact (hC hE).2 (le xd) ye hxy
        · exact (hC hD).2 xd (le ye) hxy)
  let _ : ∀ j : J,@IsFiniteMeasure X large j.1 := fun j=>(mx.1.1 j.2).2.1
  have maximal {r : @Measure X large} (h : r∈B)
      (d : ∀ j∈J,r.MutuallySingular j) : r∈J := by
    have mem : insert r J∈K := ⟨Set.insert_subset h mx.1.1,by
      intro x hx y hy hxy
      rcases mem_insert_iff.mp hx with he | hx
      · subst x
        rcases mem_insert_iff.mp hy with he | hy
        · exact False.elim (hxy he.symm)
        · exact d _ hy
      · rcases mem_insert_iff.mp hy with he | hy
        · subst y
          exact (d _ hx).symm
        · exact mx.1.2 hx hy hxy⟩
    exact mx.2 mem (subset_insert _ _) (mem_insert _ _)
  refine ⟨J,fun r hr=>(mx.1.1 hr).2,mx.1.2,fun μ fμ=>⟨?_,?_⟩⟩
  · intro hμ
    let _ := fμ
    apply (@countablyGeneratedAC_iff_double_singular X J large (fun j=>j.1) _ μ _).2
    intro ν d
    apply Measure.mutuallySingular_iff_disjoint.mpr
    rw [disjoint_iff]
    by_contra nz
    let w := μ⊓ν
    let _ : @IsFiniteMeasure X large w := isFiniteMeasure_of_le μ inf_le_left
    have hw : @CountablyGeneratedAC X I large G w := hμ.mono inf_le_left
    obtain ⟨r,hrw,hr⟩ := exists_normalized_homogeneous_subrow (large := large)
      w nz small hs base (observable_map_ac_in_generated (large := large) small hs base G hg w hw)
    have d' (j : @Measure X large) (hj : j∈J) : r.MutuallySingular j :=
      (d ⟨j,hj⟩).symm.mono_ac (hrw.trans (Measure.absolutelyContinuous_of_le inf_le_right)) .rfl
    have hi := maximal ⟨hw.trans_ac hrw,hr⟩ d'
    have hz := (Measure.MutuallySingular.self_iff r).mp (d' r hi)
    obtain ⟨_,A,κ,_,_,hp⟩ := hr
    exact hp.2.1 (by rw [hz]; rfl)
  · intro hμ
    exact hμ.of_generators (fun j=>(mx.1.1 j.2).1)

#print axioms distinct_homogeneous_types_singular
#print axioms generated_homogeneous_marked_bank_recovered

open scoped Topology

theorem physical_replicate_positive_type_recovered (μ : @Measure X large)
    [@IsFiniteMeasure X large μ] (small : MeasurableSpace X) (hs : small≤large)
    (κ : Cardinal.{u}) (hk : 0<κ)
    (H : RelativelyHomogeneous (large := large) μ small univ κ) :
    ∃ R : ℕ→@Measure X large,
      (∀ j,@IsFiniteMeasure X large (R j) ∧ R j≪μ ∧
        observable (large := large) (R j) hs univ=observable (large := large) μ hs univ ∧
        RelativelyHomogeneous (large := large) (R j) small univ κ) ∧
      Pairwise (fun j k=>(R j).MutuallySingular (R k)) ∧ μ≪Measure.sum R := by
  let _ : MeasurableSpace X := large
  have empty_lt : #(∅ : Set (Set X))<κ := by simpa only [Cardinal.mk_eq_zero] using hk
  have atomless := relativeAtomless_after_small_bank (large := large) μ small hs
    (relativelyHomogeneous_localLower (large := large) H) ∅ empty_lt (by simp)
  rw [bankField_empty] at atomless
  obtain ⟨P,p0,mp,split,law⟩ := exists_observable_dyadic_tree (large := large) μ hs atomless MeasurableSet.univ
  let C (n : ℕ) := P (List.replicate n false)
  let D (n : ℕ) := P (true :: List.replicate n false)
  have mD (n : ℕ) : @MeasurableSet X large (D n) := mp _
  have mC (n : ℕ) : @MeasurableSet X large (C n) := mp _
  have c0 : C 0=univ := p0
  have step (n : ℕ) : C (n+1)∪D n=C n := by
    simpa only [C,D,List.replicate_succ] using (split (List.replicate n false)).2
  have db (n : ℕ) : Disjoint (C (n+1)) (D n) := by
    simpa only [C,D,List.replicate_succ] using (split (List.replicate n false)).1
  have hDC (n : ℕ) : D n⊆C n := by rw [← step n]; exact subset_union_right
  have ant : Antitone C := antitone_nat_of_succ_le (fun n=>by rw [← step n]; exact subset_union_left)
  have dj : Pairwise (fun i j=>Disjoint (D i) (D j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact ((db i).mono_left ((hDC j).trans (ant h))).symm
    · exact (db j).mono_left ((hDC i).trans (ant h))
  let U := ⋃ n,D n
  have mU : @MeasurableSet X large U := MeasurableSet.iUnion mD
  have outside (n : ℕ) : Uᶜ⊆C n := by
    induction n with
    | zero => rw [c0]; exact subset_univ _
    | succ n ih =>
      intro x hx
      have h : x∈C (n+1)∪D n := step n ▸ ih hx
      exact h.elim id (fun hd=>False.elim (hx (mem_iUnion.mpr ⟨n,hd⟩)))
  have pureC (n : ℕ) : μ (C n)=((2:ENNReal)⁻¹)^n * μ univ := by
    have h := congrArg (fun a : Measure (View X small)=>a univ) (law (List.replicate n false))
    simpa only [observable_total (large := large),Measure.smul_apply,smul_eq_mul,List.length_replicate] using h
  have tail : μ Uᶜ=0 := by
    refine le_antisymm ?_ bot_le
    have t : Tendsto (fun n : ℕ=>((2:ENNReal)⁻¹)^n * μ univ) atTop (𝓝 0) := by
      simpa only [zero_mul] using (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (2:ENNReal)⁻¹<1 by norm_num))
        (Or.inr (measure_ne_top μ univ)))
    exact ge_of_tendsto' t (fun n=>pureC n ▸ measure_mono (outside n))
  have ex : Measure.sum (fun n=>(μ.restrict (D n)))=μ := by
    rw [← Measure.restrict_iUnion dj mD]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr tail)
  let c (n : ℕ) : ENNReal := (2:ENNReal)^(n+1)
  let R (n : ℕ) := c n • μ.restrict (D n)
  have cn (n : ℕ) : c n≠0 := pow_ne_zero _ (by norm_num)
  have ct (n : ℕ) : c n≠∞ := by
    have h : c n=(((2:ℝ≥0)^(n+1):ℝ≥0):ENNReal) := by simp [c]
    rw [h]
    exact ENNReal.coe_ne_top
  have fR (n : ℕ) : @IsFiniteMeasure X large (R n) := ⟨by
    change (c n • μ.restrict (D n)) univ<∞
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ct n)) (measure_lt_top _ _)⟩
  have aR (n : ℕ) : R n≪μ.restrict (D n) := Measure.AbsolutelyContinuous.rfl.smul_left _
  have aD (n : ℕ) : μ.restrict (D n)≪R n := Measure.absolutelyContinuous_smul (cn n)
  have lawR (n : ℕ) : observable (large := large) (R n) hs univ=observable (large := large) μ hs univ := by
    have lh := law (true :: List.replicate n false)
    simp only [List.length_cons,List.length_replicate] at lh
    have er : observable (large := large) (R n) hs univ=c n • observable (large := large) μ hs (D n) := by
      simp only [observable,Measure.restrict_univ,R,
        Measure.map_smul _ (viewMap_measurable (large := large) hs).aemeasurable]
    rw [er,show D n=P (true :: List.replicate n false) from rfl,lh,smul_smul]
    simp only [c,← mul_pow,ENNReal.mul_inv_cancel (by norm_num : (2:ENNReal)≠0)
      (by norm_num : (2:ENNReal)≠∞),one_pow,one_smul]
  have posD (n : ℕ) : μ (D n)≠0 := by
    intro hz
    have h := congrArg (fun a : Measure (View X small)=>a univ)
      (law (true :: List.replicate n false))
    simp only [List.length_cons,List.length_replicate,observable_total (large := large),Measure.smul_apply,smul_eq_mul] at h
    apply H.2.1
    exact (mul_eq_zero.mp (hz ▸ h.symm)).resolve_left (pow_ne_zero _ (by norm_num))
  have HN (n : ℕ) : RelativelyHomogeneous (large := large) (R n) small univ κ :=
    ((show RelativelyHomogeneous (large := large) μ small (D n) κ from
      ⟨mD n,posD n,fun U hU mU pU=>H.2.2 U (subset_univ _) mU pU⟩).restrict).equivalent (aD n) (aR n)
  refine ⟨R,fun n=>⟨fR n,(aR n).trans Measure.restrict_le_self.absolutelyContinuous,lawR n,HN n⟩,?_,?_⟩
  · intro n m h
    have hd : (μ.restrict (D n)).MutuallySingular (μ.restrict (D m)) := by
      refine ⟨(D n)ᶜ,(mD n).compl,?_,?_⟩
      · rw [Measure.restrict_apply (mD n).compl,compl_inter_self,measure_empty]
      · rw [compl_compl,Measure.restrict_apply (mD n),disjoint_iff_inter_eq_empty.mp (dj h),measure_empty]
    exact hd.mono_ac (aR n) (aR m)
  · rw [← ex]
    exact Measure.absolutelyContinuous_sum_left fun n=>(aD n).trans ((Measure.le_sum R n).absolutelyContinuous)

#print axioms physical_replicate_positive_type_recovered

inductive RelativeFibreShape where
  | point
  | countable
  | larger (κ : Cardinal.{u})

@[reducible] def RelativeFibreShape.Fibre : RelativeFibreShape.{u}→Type u
  | .point => ULift.{u} Unit
  | .countable => ULift.{u} FairTape
  | .larger κ => OrdinalFairTape κ

instance relativeFibreMeasurable (s : RelativeFibreShape.{u}) : MeasurableSpace s.Fibre := by
  cases s
  · exact inferInstanceAs (MeasurableSpace (ULift.{u} Unit))
  · exact inferInstanceAs (MeasurableSpace (ULift.{u} FairTape))
  · exact inferInstanceAs (MeasurableSpace (OrdinalFairTape _))

def RelativeFibreShape.ofCardinal (κ : Cardinal.{u}) : RelativeFibreShape.{u} := by
  classical
  exact if κ=0 then .point else if κ=ℵ₀ then .countable else .larger κ

def RelativeFibreShape.Fair (s : RelativeFibreShape.{u}) : Measure s.Fibre→Prop :=
  match s with
  | .point => fun _=>True
  | .countable => fun η => ∀ n w,
      η ((MeasurableEquiv.ulift : ULift.{u} FairTape ≃ᵐ FairTape) ⁻¹' fairPrefix n w) =
        ∏ j∈Finset.range n,((2:ENNReal)⁻¹)^(j+1)
  | .larger _ => fun η => ∀ s w,η (ordinalCylinder s w)=∏ j∈s,StageMass j

structure HomogeneousFibreChart (μ : @Measure X large) (small : MeasurableSpace X)
    (hsmall : small≤large) (s : RelativeFibreShape.{u}) where
  read : X→s.Fibre
  measurable : @Measurable X s.Fibre large _ read
  law : Measure s.Fibre
  probability : IsProbabilityMeasure law
  fair : s.Fair law
  product : @Measure.map X (View X small × s.Fibre) large _ (fun x=>(viewMap X small x,read x)) μ =
    (observable (large := large) μ hsmall univ).prod law
  complete : ∀ A : Set X,@MeasurableSet X large A→
    ∃ V : Set (View X small × s.Fibre),MeasurableSet V ∧
      ∀ᵐ x∂μ,(viewMap X small x,read x)∈V ↔ x∈A

set_option maxHeartbeats 850000 in
theorem canonical_homogeneous_fibre_chart_recovered (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (small : MeasurableSpace X) (hs : small≤large) (κ : Cardinal.{u})
    (H : RelativelyHomogeneous (large := large) μ small univ κ) :
    Nonempty (HomogeneousFibreChart (large := large) μ small hs (RelativeFibreShape.ofCardinal κ)) := by
  let _ : MeasurableSpace X := large
  classical
  have mf := viewMap_measurable (large := large) hs
  by_cases h0 : κ=0
  · subst κ
    rw [show RelativeFibreShape.ofCardinal (0 : Cardinal.{u})=.point by simp [RelativeFibreShape.ofCardinal]]
    let d : ULift.{u} Unit := ⟨()⟩
    let η := Measure.dirac d
    let f (x : X) := (viewMap X small x,d)
    have hp : μ.map f=(observable (large := large) μ hs univ).prod η := by
      rw [show η=Measure.dirac d from rfl,Measure.prod_dirac,observable,Measure.restrict_univ,
        Measure.map_map measurable_prodMk_right mf]
      rfl
    refine ⟨@HomogeneousFibreChart.mk X large μ small hs .point (fun _=>d) measurable_const η
      (by infer_instance) trivial hp ?_⟩
    intro A mA
    obtain ⟨V,mV,t⟩ := homogeneous_zero_complete (large := large) H A mA
    obtain ⟨B,mB,e⟩ := view_covers_observable (large := large) hs mV
    refine ⟨Prod.fst⁻¹'B,measurable_fst mB,?_⟩
    change ∀ᵐ x∂μ,x∈viewMap X small ⁻¹'B ↔ x∈A
    rwa [e]
  · by_cases he : κ=ℵ₀
    · subst κ
      rw [show RelativeFibreShape.ofCardinal (ℵ₀ : Cardinal.{u})=.countable by simp [RelativeFibreShape.ofCardinal,h0]]
      obtain ⟨f,η,mf',hp,hfair,hprod,hcomp⟩ := homogeneous_countable_product_recovered
        (large := large) μ small hs H
      let down : ULift.{u} FairTape ≃ᵐ FairTape := MeasurableEquiv.ulift
      let up := down.symm
      let η' := η.map up
      have hp' : IsProbabilityMeasure η' := ⟨by
        change (η.map up) univ=1
        rw [Measure.map_apply up.measurable MeasurableSet.univ,preimage_univ]
        exact hp.measure_univ⟩
      have hfair' : RelativeFibreShape.Fair .countable η' := by
        intro n w
        change η.map up (down⁻¹' fairPrefix n w)=_
        rw [Measure.map_apply up.measurable (down.measurable (measurable_fairPrefix n w))]
        have eu : up⁻¹'(down⁻¹' fairPrefix n w)=fairPrefix n w := by
          ext z
          simp only [mem_preimage,up,MeasurableEquiv.apply_symm_apply]
        rw [eu]
        exact hfair n w
      let g (x : X) := (viewMap X small x,f x)
      have mg : Measurable g := mf.prodMk mf'
      have eqp : μ.map (fun x=>(viewMap X small x,up (f x)))=
          (observable (large := large) μ hs univ).prod η' := by
        rw [show (fun x=>(viewMap X small x,up (f x)))=Prod.map id up∘g from rfl,
          ← Measure.map_map (measurable_id.prodMap up.measurable) mg]
        change (μ.map g).map (Prod.map id up)=_
        rw [show μ.map g=(observable (large := large) μ hs univ).prod η from hprod]
        let _ : IsProbabilityMeasure η := hp
        simpa only [Measure.map_id] using
          (Measure.map_prod_map (observable (large := large) μ hs univ) η
            measurable_id up.measurable).symm
      refine ⟨@HomogeneousFibreChart.mk X large μ small hs .countable (up∘f)
        (up.measurable.comp mf') η' hp' hfair' eqp ?_⟩
      intro A mA
      obtain ⟨V,mV,hV⟩ := hcomp A mA
      exact ⟨(Prod.map id down)⁻¹'V,(measurable_id.prodMap down.measurable) mV,
        hV.mono fun x h=>by simpa only [up,comp_apply,mem_preimage,Prod.map_apply,id_eq,
          MeasurableEquiv.apply_symm_apply] using h⟩
    · have lt : ℵ₀<κ := lt_of_le_of_ne ((homogeneous_type_zero_or_infinite (large := large) H).resolve_left h0) (fun e=>he e.symm)
      rw [show RelativeFibreShape.ofCardinal κ=.larger κ by simp [RelativeFibreShape.ofCardinal,h0,he]]
      obtain ⟨f,η,mf',hp,hfair,hprod,hcomp⟩ := homogeneous_uncountable_product_recovered (large := large)
        μ small hs lt H
      exact ⟨@HomogeneousFibreChart.mk X large μ small hs (.larger κ) f mf' η hp hfair hprod hcomp⟩

theorem RelativeFibreShape.fair_unique_recovered (s : RelativeFibreShape.{u})
    (η ξ : Measure s.Fibre) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (hη : s.Fair η) (hξ : s.Fair ξ) : η=ξ := by
  cases s with
  | point =>
    refine Measure.ext fun A _=>?_
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      have he : A=univ := eq_univ_iff_forall.mpr (fun y=>Subsingleton.elim x y ▸ hx)
      rw [he,measure_univ,measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,measure_empty]
  | countable =>
    let down : ULift.{u} FairTape ≃ᵐ FairTape := MeasurableEquiv.ulift
    have fp (r : Measure (ULift.{u} FairTape)) [IsProbabilityMeasure r] :
        IsProbabilityMeasure (r.map down) := ⟨by
      rw [Measure.map_apply down.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
    let _ : IsProbabilityMeasure (η.map down) := fp η
    let _ : IsProbabilityMeasure (ξ.map down) := fp ξ
    have eq : η.map down=ξ.map down := fairTape_probability_unique (fun n w=>by
      rw [Measure.map_apply down.measurable (measurable_fairPrefix n w),
        Measure.map_apply down.measurable (measurable_fairPrefix n w)]
      exact (hη n w).trans (hξ n w).symm)
    refine Measure.ext fun U mU=>?_
    have e := congrArg (fun r : Measure FairTape=>r (down.symm⁻¹' U)) eq
    rw [Measure.map_apply down.measurable (down.symm.measurable mU),
      Measure.map_apply down.measurable (down.symm.measurable mU)] at e
    simpa only [← preimage_comp,show (down.symm : FairTape→ULift.{u} FairTape)∘down=id from
      funext down.symm_apply_apply,preimage_id] using e
  | larger κ => exact ordinal_fair_probability_unique κ (fun s w=>(hη s w).trans (hξ s w).symm)

#print axioms canonical_homogeneous_fibre_chart_recovered
#print axioms RelativeFibreShape.fair_unique_recovered

section OriginalBaseBridge
variable {Y T : Type*} [MeasurableSpace Y] [MeasurableSpace T]

abbrev OriginalObservableSpace (p : X→Y) := MeasurableSpace.comap p (inferInstance : MeasurableSpace Y)

omit large in
def actualMarkFromView (p : X→Y) : View X (OriginalObservableSpace p)→Y :=
  p∘View.point

omit large in
theorem actualMarkFromView_comap (p : X→Y) :
    MeasurableSpace.comap (actualMarkFromView p) (inferInstance : MeasurableSpace Y)=
      inferInstanceAs (MeasurableSpace (View X (OriginalObservableSpace p))) :=
  MeasurableSpace.comap_comp.symm

omit large in
theorem actualMarkFromView_measurable (p : X→Y) : Measurable (actualMarkFromView p) :=
  Measurable.of_comap_le (actualMarkFromView_comap p).le

omit large in
theorem actualMarkFromView_every_event (p : X→Y) {A : Set (View X (OriginalObservableSpace p))}
    (mA : MeasurableSet A) : ∃ E : Set Y,MeasurableSet E ∧ actualMarkFromView p⁻¹' E=A :=
  show @MeasurableSet _ (MeasurableSpace.comap (actualMarkFromView p) inferInstance) A from
    (actualMarkFromView_comap p).symm ▸ mA

omit large in
theorem actualMarkProduct_every_event (p : X→Y) {A : Set (View X (OriginalObservableSpace p)×T)}
    (mA : MeasurableSet A) :
    ∃ E : Set (Y×T),MeasurableSet E ∧ Prod.map (actualMarkFromView p) id⁻¹' E=A := by
  have h := MeasurableSpace.comap_prodMap (mα := (inferInstance : MeasurableSpace Y))
    (mβ := (inferInstance : MeasurableSpace T)) (actualMarkFromView p) (id : T→T)
  rw [actualMarkFromView_comap,MeasurableSpace.comap_id] at h
  exact show @MeasurableSet _ (MeasurableSpace.comap (Prod.map (actualMarkFromView p) id) inferInstance) A
    from h.symm ▸ mA

omit large in
theorem actualMarkFromView_eq_of_eq_map (p : X→Y)
    {a b : Measure (View X (OriginalObservableSpace p))}
    (h : a.map (actualMarkFromView p)=b.map (actualMarkFromView p)) : a=b := by
  refine Measure.ext fun A mA=>?_
  obtain ⟨E,mE,he⟩ := actualMarkFromView_every_event p mA
  rw [← he,← Measure.map_apply (actualMarkFromView_measurable p) mE,h,
    Measure.map_apply (actualMarkFromView_measurable p) mE]

theorem actualBase_le (p : X→Y) (hp : Measurable p) : OriginalObservableSpace p≤large :=
  hp.comap_le

theorem actualBase_map_observable (p : X→Y) (hp : Measurable p) (μ : @Measure X large) :
    (observable (large := large) μ (actualBase_le (large := large) p hp) univ).map
      (actualMarkFromView p)=μ.map p := by
  rw [observable,Measure.restrict_univ,Measure.map_map (actualMarkFromView_measurable p)
    (viewMap_measurable (large := large) (actualBase_le (large := large) p hp))]
  rfl

theorem physical_chart_on_literal_original_base (p : X→Y) (hp : Measurable p)
    (μ : @Measure X large) [@IsFiniteMeasure X large μ]
    (s : RelativeFibreShape.{u})
    (C : HomogeneousFibreChart (large := large) μ (OriginalObservableSpace p) (actualBase_le p hp) s) :
    @Measure.map X (Y×s.Fibre) large _ (fun x=>(p x,C.read x)) μ=(μ.map p).prod C.law ∧
    ∀ A : Set X,@MeasurableSet X large A→∃ E : Set (Y×s.Fibre),MeasurableSet E ∧
      ∀ᵐ x∂μ,(p x,C.read x)∈E ↔ x∈A := by
  let g (x : X) := (viewMap X (OriginalObservableSpace p) x,C.read x)
  let d := actualMarkFromView p
  have hd : Measurable d := actualMarkFromView_measurable p
  have mg : Measurable g := (viewMap_measurable (large := large) (actualBase_le p hp)).prodMk C.measurable
  refine ⟨?_,?_⟩
  · rw [show (fun x=>(p x,C.read x))=Prod.map d id∘g from rfl,← Measure.map_map (hd.prodMap measurable_id) mg]
    change (μ.map g).map (Prod.map d id)=_
    rw [show μ.map g=(observable (large := large) μ (actualBase_le p hp) univ).prod C.law from C.product]
    let _ : IsProbabilityMeasure C.law := C.probability
    rw [← Measure.map_prod_map _ _ hd measurable_id,Measure.map_id,actualBase_map_observable (large := large) p hp]
  · intro A mA
    obtain ⟨V,mV,hV⟩ := C.complete A mA
    obtain ⟨E,mE,hE⟩ := actualMarkProduct_every_event p mV
    refine ⟨E,mE,hV.mono fun x h=>?_⟩
    change g x∈V ↔ x∈A at h
    rwa [← hE] at h

end OriginalBaseBridge

#print axioms physical_chart_on_literal_original_base

section LiteralOriginalBand

variable {Y : Type*} [MeasurableSpace Y]

structure OriginalFibreBank (p : X→Y) (hp : @Measurable X Y large _ p) (base : Measure Y) where
  slots : Type u
  row : slots→@Measure X large
  domain : slots→Set Y
  type : slots→Cardinal.{u}
  finite : ∀ j,@IsFiniteMeasure X large (row j)
  measurable_domain : ∀ j,MeasurableSet (domain j)
  marked : ∀ j,@Measure.map X Y large _ p (row j)=base.restrict (domain j)
  homogeneous : ∀ j,RelativelyHomogeneous (large := large) (row j) (OriginalObservableSpace p) univ (type j)
  disjoint : Pairwise (fun j k=>(row j).MutuallySingular (row k))
  repeated : ∀ j,0<type j→∃ e : ℕ↪slots,∀ n,domain (e n)=domain j ∧ type (e n)=type j

set_option maxHeartbeats 1700000 in
theorem actual_original_fibre_bank {I : Type*} [Nonempty I]
    (p : X→Y) (hp : @Measurable X Y large _ p) (base : Measure Y) [IsFiniteMeasure base]
    (G : I→@Measure X large) (hG : ∀ i,(G i).map p=base) :
    ∃ P : @OriginalFibreBank X large Y _ p hp base,
      ∀ μ : @Measure X large,@IsFiniteMeasure X large μ→
        (@CountablyGeneratedAC X I large G μ ↔ @CountablyGeneratedAC X P.slots large P.row μ) := by
  classical
  let _ : MeasurableSpace X := large
  let small := OriginalObservableSpace p
  let _ : MeasurableSpace X := large
  let hs : small≤large := actualBase_le (large := large) p hp
  let i₀ : I := Classical.choice inferInstance
  let β := observable (large := large) (G i₀) hs univ
  have hb : β.map (actualMarkFromView p)=base :=
    (actualBase_map_observable (large := large) p hp (G i₀)).trans (hG i₀)
  let _ : IsFiniteMeasure β := ⟨by
    have h := congrArg (fun r : Measure Y=>r univ) hb
    rw [Measure.map_apply (actualMarkFromView_measurable p) MeasurableSet.univ,preimage_univ] at h
    rw [h]
    exact measure_lt_top _ _⟩
  have family (i : I) : observable (large := large) (G i) hs univ=β :=
    actualMarkFromView_eq_of_eq_map p
      ((actualBase_map_observable (large := large) p hp (G i)).trans ((hG i).trans hb.symm))
  obtain ⟨J,hJ,hDJ,hEq⟩ := generated_homogeneous_marked_bank_recovered (large := large)
    small hs β G (fun i=>(family i).symm ▸ Measure.AbsolutelyContinuous.rfl)
  choose rf D κ mD mark H using fun j : J=>hJ j.1 j.2
  have liftDom (A : Set (View X small)) (mA : MeasurableSet A) :=
    actualMarkFromView_every_event p mA
  let lift (A : Set (View X small)) (mA : MeasurableSet A) := Classical.choose (liftDom A mA)
  have mlift (j : J) : MeasurableSet (lift (D j) (mD j)) :=
    (Classical.choose_spec (liftDom (D j) (mD j))).1
  have flift (j : J) : actualMarkFromView p⁻¹' lift (D j) (mD j)=D j :=
    (Classical.choose_spec (liftDom (D j) (mD j))).2
  let E (j : J) := lift (D j) (mD j)
  have bank (j : J) : ∃ r : ℕ→@Measure X large,
      (∀ n,@IsFiniteMeasure X large (r n) ∧ r n≪j.1 ∧
        observable (large := large) (r n) hs univ=β.restrict (D j) ∧
        RelativelyHomogeneous (large := large) (r n) small univ (κ j)) ∧
      (0<κ j → Pairwise (fun n m=>(r n).MutuallySingular (r m))) ∧
      (0<κ j → j.1≪Measure.sum r) ∧ (κ j=0 → r 0=j.1) := by
    by_cases h : 0<κ j
    · let _ : @IsFiniteMeasure X large j.1 := rf j
      obtain ⟨r,hr,hd,hc⟩ := physical_replicate_positive_type_recovered (large := large) j.1 small hs (κ j) h (H j)
      exact ⟨r,fun n=>⟨(hr n).1,(hr n).2.1,(hr n).2.2.1.trans (mark j),(hr n).2.2.2⟩,
        fun _=>hd,fun _=>hc,fun z=>False.elim (h.ne z.symm)⟩
    · exact ⟨fun _=>j.1,fun _=>⟨rf j,Measure.AbsolutelyContinuous.rfl,mark j,H j⟩,
        fun hh=>False.elim (h hh),fun hh=>False.elim (h hh),fun _=>rfl⟩
  choose r hr hsep hex hzero using bank
  let K := {j : J×ℕ // 0<κ j.1 ∨ j.2=0}
  let R (i : K) := r i.1.1 i.1.2
  have pairs : Pairwise (fun a b : K => (R a).MutuallySingular (R b)) := by
    intro a b hab
    by_cases hj : a.1.1=b.1.1
    · have hst : a.1.2≠b.1.2 := fun he=>hab (Subtype.ext (Prod.ext hj he))
      have hκ : 0<κ a.1.1 := by
        by_contra hn
        have hna := a.2.resolve_left hn
        have hnb := b.2.resolve_left (by rwa [← hj])
        exact hst (hna.trans hnb.symm)
      change (r a.1.1 a.1.2).MutuallySingular (r b.1.1 b.1.2)
      rw [← hj]
      exact hsep a.1.1 hκ hst
    · exact (hDJ a.1.1.2 b.1.1.2 (fun h=>hj (Subtype.ext h))).mono_ac
        (hr a.1.1 a.1.2).2.1 (hr b.1.1 b.1.2).2.1
  have lawR (i : K) : @Measure.map X Y large _ p (R i)=base.restrict (E i.1.1) := by
    rw [← actualBase_map_observable (large := large) p hp,show
      observable (large := large) (R i) (actualBase_le p hp) univ=β.restrict (D i.1.1) from
        (hr i.1.1 i.1.2).2.2.1,
      ← flift i.1.1,← Measure.restrict_map (actualMarkFromView_measurable p) (mlift i.1.1),hb]
  let P : @OriginalFibreBank X large Y _ p hp base :=
    @OriginalFibreBank.mk X large Y _ p hp base K R (fun n=>E n.1.1) (fun n=>κ n.1.1)
      (fun n=>(hr n.1.1 n.1.2).1) (fun n=>mlift n.1.1) lawR
      (fun n=>(hr n.1.1 n.1.2).2.2.2) pairs
      (fun n pos=>⟨⟨fun k=>⟨(n.1.1,k),Or.inl pos⟩,fun _ _ h=>congrArg (fun z : K=>z.1.2) h⟩,
        fun _=>⟨rfl,rfl⟩⟩)
  have grow (j : J) : @CountablyGeneratedAC X K large R j.1 := by
    by_cases hj : 0<κ j
    · let f (n : ℕ) : K := ⟨(j,n),Or.inl hj⟩
      exact ⟨range f,Set.countable_range _,(hex j hj).trans
        (Measure.absolutelyContinuous_sum_left (fun n=>
          (Measure.le_sum (fun k : range f=>R k.1) ⟨f n,mem_range_self n⟩).absolutelyContinuous))⟩
    · have Hz : κ j=0 := nonpos_iff_eq_zero.mp (le_of_not_gt hj)
      let f : K := ⟨(j,0),Or.inr rfl⟩
      have he : R f=j.1 := hzero j Hz
      exact ⟨{f},Set.countable_singleton _,he ▸
        (Measure.le_sum (fun k : ({f} : Set K)=>R k.1) ⟨f,mem_singleton f⟩).absolutelyContinuous⟩
  have shrink (k : K) : @CountablyGeneratedAC X J large (fun j=>j.1) (R k) :=
    @CountablyGeneratedAC.trans_ac X J large (fun j=>j.1) _ _
      (@CountablyGeneratedAC.generator X J large (fun j=>j.1) k.1.1) (hr k.1.1 k.1.2).2.1
  refine ⟨P,fun μ hm=>(hEq μ hm).trans ?_⟩
  exact ⟨fun h=>@CountablyGeneratedAC.of_generators X J K large (fun j=>j.1) R μ h grow,
    fun h=>@CountablyGeneratedAC.of_generators X K J large R (fun j=>j.1) μ h shrink⟩

end LiteralOriginalBand
#print axioms actual_original_fibre_bank

end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals

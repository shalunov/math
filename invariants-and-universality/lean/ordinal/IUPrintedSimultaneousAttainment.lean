import IUOrdinalConditionalSpine
import IUChapter4DescendantPrefixBank

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Order
noncomputable section
set_option maxHeartbeats 50000

namespace BankSharpness
universe v w

theorem bankPrefixChain (L : LadderSystem.{u}) (a : Ordinal.{u}) :
    Chapter1.PrefixChain a (BankPrefix L a) := by
  refine ⟨fun _ _ r hr => (not_lt_zero hr).elim, ?_, ?_⟩
  · intro s t hst _ x y h r hr
    exact h r (hr.trans_le hst)
  · intro t ht _ x y
    constructor
    · intro h s hs r hr
      exact h r (hr.trans hs)
    · intro h r hr
      exact h (Order.succ r.1) (ht.succ_lt hr) r (Order.lt_succ _)

theorem bankChapter1ClassUpper {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (γ θ : Ordinal.{u})
    (hθ : θ ≤ a) (x₀ : (FS L a).carrier) :
    Chapter1.Reduces (Chapter1.restrictRel (BankPrefix L a θ) (Chapter1.pointClass (BankPrefix L a γ) x₀))
      (IntervalCode L (Chapter1.tail θ γ)).rel := by
  obtain ⟨f,hf,he⟩ := bankClassUpper L hc γ θ hθ x₀
  let e (x : Chapter1.pointClass (BankPrefix L a γ) x₀) : BankClass L a γ x₀ :=
    ⟨x.1,(bankPrefixEquiv L a γ).symm x.2⟩
  exact ⟨f ∘ e,hf.comp measurable_subtype_coe.subtype_mk,fun x y => he (e x) (e y)⟩

theorem pullbackRestriction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Chapter1.Relation X} {S T : Chapter1.Relation Y} (f : X → Y) (hf : Measurable f)
    (hp : ∀ x y, P x y ↔ S (f x) (f y)) (hq : ∀ x y, Q x y ↔ T (f x) (f y))
    (x : X) :
    Chapter1.Reduces (Chapter1.restrictRel Q (Chapter1.pointClass P x))
      (Chapter1.restrictRel T (Chapter1.pointClass S (f x))) := by
  let g : Chapter1.pointClass P x → Chapter1.pointClass S (f x) :=
    fun y => ⟨f y.1,(hp x y.1).1 y.2⟩
  exact ⟨g,(hf.comp measurable_subtype_coe).subtype_mk,fun y z => hq y.1 z.1⟩

def allowedLengths {ρ : Type w} {Y : ρ → Type*} [∀ r, MeasurableSpace (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u})
    (Q : ∀ r, Chapter1.Relation (Y r)) (r : ρ) (e : Ordinal.{u}) : Prop :=
  e ≤ a ∧ Chapter1.Reduces (IntervalCode L e).rel (Q r)

theorem allowedLengths_down {ρ : Type w} {Y : ρ → Type*}
    [∀ r, MeasurableSpace (Y r)] (L : LadderSystem.{u}) {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (Q : ∀ r, Chapter1.Relation (Y r))
    (r : ρ) {s t : Ordinal.{u}} (hst : s ≤ t) (ht : allowedLengths L a Q r t) :
    allowedLengths L a Q r s := by
  refine ⟨hst.trans ht.1,?_⟩
  exact Chapter1.Reduces.trans (intervalCodeMono L (countableOrdinalDown hc ht.1) hst) ht.2

theorem allowedLengths_zero {ρ : Type w} {Y : ρ → Type*}
    [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u})
    (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y, Q r y y) (r : ρ) :
    allowedLengths L a Q r 0 := by
  let y := Classical.choice (inferInstance : Nonempty (Y r))
  refine ⟨zero_le, ?_⟩
  rw [IntervalCode, ite_eq_left rfl]
  exact ⟨fun _ => y,measurable_const,fun _ _ => ⟨fun _ => hQ r y,fun _ => trivial⟩⟩


/-- One permissible cut vector yields one concrete Borel family on the
actual Friedman--Stanley source, entirely independent of canonization. -/
theorem borelKernelsForAdmissibleVector
    {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type*}
    [MeasurableSpace X] [∀ r, MeasurableSpace (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u}) (hc : Countable (Iio a))
    (ha : 0 < a) (E : Chapter1.Relation X)
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    (hback : Chapter1.Reduces E (FS L a).rel)
    (v : ι → Ordinal.{u})
    (hv : Chapter1.intervalAdmissible a S T (allowedLengths L a Q) v) :
    ∃ K : ι → Chapter1.Relation X,
      (∀ i, Equivalence (K i) ∧ (∀ x y, E x y → K i x y) ∧
        MeasurableSet {p : X × X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ U x, Chapter1.Reduces
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
        (IntervalCode L (Chapter1.tail a (Chapter1.cut v U))).rel := by
  obtain ⟨r,hr,hback₀⟩ := hback
  have hback (x y : X) : E x y ↔ BankPrefix L a a (r x) (r y) :=
    (hback₀ x y).trans (bankPrefix_top ha _ _).symm
  let K : ι → Chapter1.Relation X := fun i x y => BankPrefix L a (v i) (r x) (r y)
  have compare (U : Set ι) (x y : X) :
      Chapter1.joint K U x y ↔ BankPrefix L a (Chapter1.cut v U) (r x) (r y) := by
    change Chapter1.joint (fun i => BankPrefix L a (v i)) U (r x) (r y) ↔ _
    rw [Chapter1.prefix_joint (bankPrefixChain L a) hv.1 U]
  refine ⟨K,?_,?_,?_⟩
  · intro i
    have he := bankPrefixEquiv L a (v i)
    exact ⟨⟨fun x => he.refl (r x),fun h => he.symm h,fun h k => he.trans h k⟩,
      fun x y h => (bankPrefixChain L a).decreasing (hv.1 i) le_rfl ((hback x y).1 h),
      Chapter1.pull_prefix_borel (fun s _ => bankPrefixBorel L a s hc) hv.1 hr i⟩
  · intro q x
    exact (pullbackRestriction r hr (compare (S q)) (compare (T q)) x).trans
      ((bankChapter1ClassUpper L hc _ _ (Chapter1.cut_le_height hv.1 _) (r x)).trans
        (hv.2 q).2)
  · intro U x
    exact (pullbackRestriction r hr (compare U) hback x).trans
      (bankChapter1ClassUpper L hc _ _ le_rfl (r x))

/-- Full Borel consequence of Chapter 1 Theorem 1.4.1. The source is the
actual Friedman--Stanley jump (or any relation Borel reducible to it).
The prefix bank realizes this directly; no raw endpoint attainment or
simultaneous diagram canonization is assumed. -/
theorem simultaneousBorelUpperOnFriedmanStanley
    {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type*}
    [MeasurableSpace X] [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0)
    (ha : 0 < a) (E : Chapter1.Relation X)
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y, Q r y y)
    (hcount : (Chapter1.noMaxTargets T (allowedLengths L a Q)).Countable)
    (hback : Chapter1.Reduces E (FS L a).rel) :
    ∃ K : ι → Chapter1.Relation X,
      (∀ i, Equivalence (K i) ∧ (∀ x y, E x y → K i x y) ∧
        MeasurableSet {p : X × X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ U x, Chapter1.Reduces
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
        (IntervalCode L (Chapter1.minResidual
          (Chapter1.intervalAdmissible a S T (allowedLengths L a Q)) a U)).rel := by
  have hc := Chapter1.countable_Iio_of_card_le hac
  obtain ⟨v,hv,hvD⟩ := Chapter1.simultaneousAttainmentOfCountableTargets a hac S T
    (allowedLengths L a Q) (allowedLengths_down L hc Q) (allowedLengths_zero L a Q hQ) hcount
  obtain ⟨K,hK,hr,hmax⟩ := borelKernelsForAdmissibleVector L a hc ha E S T Q hback v hv
  refine ⟨K,hK,hr,fun U x => ?_⟩
  rw [← hvD U]
  exact hmax U x

/-- The sharp Borel witness half of printed Theorem 1.3.1 at each fixed U.
No countability of observations or rules is imposed. The universal lower
conclusion of 1.3.1 is separate and uses simultaneous canonization. -/
theorem conditionalRestrictionsBorelSharpness
    {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type*}
    [MeasurableSpace X] [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u}) (hc : Countable (Iio a))
    (ha : 0 < a) (E : Chapter1.Relation X)
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y, Q r y y)
    (hback : Chapter1.Reduces E (FS L a).rel) (U : Set ι) :
    ∃ K : ι → Chapter1.Relation X,
      (∀ i, Equivalence (K i) ∧ (∀ x y, E x y → K i x y) ∧
        MeasurableSet {p : X × X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ x, Chapter1.Reduces
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
        (IntervalCode L (Chapter1.minResidual
          (Chapter1.intervalAdmissible a S T (allowedLengths L a Q)) a U)).rel := by
  have h0 : Chapter1.intervalAdmissible a S T (allowedLengths L a Q) (fun _ => 0) := by
    refine ⟨fun _ => zero_le,fun q => ?_⟩
    simpa only [Chapter1.cut_zero,Chapter1.tail,Ordinal.sub_self] using allowedLengths_zero L a Q hQ q
  obtain ⟨v,hv,he⟩ := Chapter1.minResidual_attained ⟨_,h0⟩ a U
  obtain ⟨K,hK,hr,hmax⟩ := borelKernelsForAdmissibleVector L a hc ha E S T Q hback v hv
  refine ⟨K,hK,hr,fun x => ?_⟩
  rw [← he]
  exact hmax U x

/-- Complete printed Theorem 1.4.1 (`intro:attain`): the numerical extrema
and the corresponding simultaneous Borel upper certificates. -/
theorem simultaneousAttainmentPrinted
    {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type*}
    [MeasurableSpace X] [∀ r, MeasurableSpace (Y r)] [∀ r, Nonempty (Y r)]
    (L : LadderSystem.{u}) (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0)
    (ha : 0 < a) (E : Chapter1.Relation X)
    (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r)) (hQ : ∀ r y, Q r y y)
    (hcount : (Chapter1.noMaxTargets T (allowedLengths L a Q)).Countable)
    (hback : Chapter1.Reduces E (FS L a).rel) :
    ∃ v, Chapter1.intervalAdmissible a S T (allowedLengths L a Q) v ∧
      (∀ U, Chapter1.tail a (Chapter1.cut v U) =
        Chapter1.minResidual (Chapter1.intervalAdmissible a S T (allowedLengths L a Q)) a U) ∧
      ∃ K : ι → Chapter1.Relation X,
        (∀ i, Equivalence (K i) ∧ (∀ x y, E x y → K i x y) ∧
          MeasurableSet {p : X × X | K i p.1 p.2}) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
        ∀ U x, Chapter1.Reduces
          (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
          (IntervalCode L (Chapter1.tail a (Chapter1.cut v U))).rel := by
  have hc := Chapter1.countable_Iio_of_card_le hac
  obtain ⟨v,hv,hvD⟩ := Chapter1.simultaneousAttainmentOfCountableTargets a hac S T
    (allowedLengths L a Q) (allowedLengths_down L hc Q) (allowedLengths_zero L a Q hQ) hcount
  exact ⟨v,hv,hvD,borelKernelsForAdmissibleVector L a hc ha E S T Q hback v hv⟩

end BankSharpness

end
end InvariantsUniversality.Chapter4.Interval

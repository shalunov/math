import IU11121Synthesis

/-! The sigma algebra comparison at the end of the printed proof.
The equivalence is induced by pullback itself, with complementation and
countable union computed on arbitrary representatives. -/
open Set MeasureTheory ProbabilityTheory Function unitInterval
open InvariantsAndUniversality.MeasureGeometry
namespace IU11121.Colored
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Test (X : Type) [MeasurableSpace X] := GraphOriginalEvent X
abbrev TraceTest (f : X → Y) := @Test X (rawGraphSigma f)

def disagreement {A : Type} (s t : Set A) := (s \ t) ∪ (t \ s)

def countRel (f : X → Y) : Setoid (TraceTest f) where
  r a b := (disagreement a.val b.val).Countable
  iseqv := by
    constructor
    · intro a
      simp only [disagreement,sdiff_self,union_self,countable_empty]
    · intro a b h
      rwa [disagreement,union_comm]
    · intro a b c ab bc
      apply (ab.union bc).mono
      intro x hx
      rcases hx with ⟨ha,hc⟩|⟨hc,ha⟩
      · exact (Classical.em (x ∈ b.val)).elim
          (fun hb => Or.inr (Or.inl ⟨hb,hc⟩)) (fun hb => Or.inl (Or.inl ⟨ha,hb⟩))
      · exact (Classical.em (x ∈ b.val)).elim
          (fun hb => Or.inl (Or.inr ⟨hb,ha⟩)) (fun hb => Or.inr (Or.inr ⟨hc,hb⟩))

def pull (f : X → Y) (a : Test (X × Y)) : TraceTest f :=
  ⟨read f a.val,rawGraphSigma_measurable f a.property⟩

def pullRel (f : X → Y) : Setoid (Test (X × Y)) :=
  Setoid.comap (pull f) (countRel f)

theorem law_rel [StandardBorelSpace X] {Q : Kernel X Y} [IsMarkovKernel Q] {f : X → Y}
    (h : UniversalTrace Q f) (a b : Test (X × Y)) :
    (pullRel f).r a b ↔ ∀ μ : Measure X, IsProbabilityMeasure μ → NullSingletonClass μ →
      (μ ⊗ₘ Q) (disagreement a.val b.val) = 0 := by
  have md : MeasurableSet (disagreement a.val b.val) :=
    (a.property.diff b.property).union (b.property.diff a.property)
  exact (h _ md).2.trans (common_ideal Q md)

def compTest {A : Type} [MeasurableSpace A] (a : Test A) : Test A :=
  ⟨a.valᶜ,a.property.compl⟩

def joinTests {A : Type} [MeasurableSpace A] (a : ℕ → Test A) : Test A :=
  ⟨⋃ n, (a n).val,MeasurableSet.iUnion (fun n => (a n).property)⟩

theorem quotient_iso (f : X → Y) :
    ∃ e : Quotient (pullRel f) ≃ Quotient (countRel f),
      (∀ a, e (Quotient.mk _ a) = Quotient.mk _ (pull f a)) ∧
      (∀ a, e (Quotient.mk _ (compTest a)) =
        Quotient.mk _ (@compTest X (rawGraphSigma f) (pull f a))) ∧
      (∀ a, e (Quotient.mk _ (joinTests a)) =
        Quotient.mk _ (@joinTests X (rawGraphSigma f) (pull f ∘ a))) := by
  let map : Quotient (pullRel f) → Quotient (countRel f) :=
    Quotient.map (pull f) (fun _ _ h => h)
  have bij : Bijective map := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y eq
      exact Quotient.sound (Quotient.exact (s := countRel f) (a := pull f x) (b := pull f y) eq)
    · intro a
      refine Quotient.inductionOn a ?_
      rintro ⟨_,s,ms,rfl⟩
      exact ⟨Quotient.mk _ ⟨s,ms⟩,rfl⟩
  refine ⟨Equiv.ofBijective map bij,fun _ => rfl,fun _ => rfl,?_⟩
  intro a
  change Quotient.mk _ (pull f (joinTests a)) = _
  apply congrArg (Quotient.mk (countRel f))
  apply Subtype.ext
  exact preimage_iUnion

theorem simultaneous_quotient [StandardBorelSpace X] {s : X → I}
    (hs : Simultaneous s) [StandardBorelSpace Y] [Nonempty Y]
    (Q : Kernel X Y) [IsMarkovKernel Q] :
    ∃ T : X → I → Y, Measurable (uncurry T) ∧ (∀ x, volume.map (T x) = Q x) ∧
      let f := fun x => T x (s x)
      (∀ μ : Measure X, IsProbabilityMeasure μ → NullSingletonClass μ →
        rawGraphFamily μ f = Principal μ Q) ∧
      (∀ a b, (pullRel f).r a b ↔ ∀ μ : Measure X, IsProbabilityMeasure μ →
        NullSingletonClass μ → (μ ⊗ₘ Q) (disagreement a.val b.val) = 0) ∧
      ∃ e : Quotient (pullRel f) ≃ Quotient (countRel f),
        ∀ a, e (Quotient.mk _ a) = Quotient.mk _ (pull f a) := by
  obtain ⟨T,mt,law,tr,all⟩ := hs Q
  obtain ⟨e,he,_⟩ := quotient_iso (fun x => T x (s x))
  exact ⟨T,mt,law,all,law_rel tr,e,he⟩

#print axioms simultaneous_quotient
end IU11121.Colored

import IU743OriginalDiffuseMarginals
import IU492Simultaneous

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

universe u v w

/-- The stage records both ideals. Its sole K is primeCompose s.I s.J. -/
structure StrictColumns492 {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (ξ : CountableRank) (s : PrimeStageData) : Prop where
  rank : ξ.val ≤ s.rank.val
  proper : s.ideal.Proper
  borel : s.ideal.Borel
  finite : s.ideal.ContainsFinite
  composition : ∀ A : Set ℕ, A ∈ s.ideal.sets ↔
    {n | {m | ∃ k, tripleIndex n m k ∈ A} ∉ s.J.sets} ∈ s.I.sets
  equiv : Equivalence s.ideal.Rel
  graph : MeasurableSet {p : Cantor × Cantor | s.ideal.Rel p.1 p.2}
  lower : ∃ f : X → Cantor, Measurable f ∧ ∀ x y, E x y ↔ s.ideal.Rel (f x) (f y)
  strict : ¬ ∃ g : Cantor → X, Measurable g ∧ ∀ x y, s.ideal.Rel x y ↔ E (g x) (g y)
  copy : ∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
    primeColumnCopyIn s.I s.J A

theorem exists_strict_columns492 {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X → X → Prop) (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (eE : Equivalence E) (ξ : CountableRank) :
    ∃ s : PrimeStageData, StrictColumns492 E ξ s := by
  obtain ⟨s,le,⟨t,pol,bor,r⟩,red⟩ := PrimeStageData.exists_extension ξ E mE eE
  have fin : s.ideal.ContainsFinite := by
    intro A hA
    have d : bitsDiff (boolCode A) (fun _ => false) = A := by
      ext i
      simp [bitsDiff,boolCode]
    rw [← d]
    exact primeCompose_of_finite_diff s.jfin (d.symm ▸ hA)
  exact ⟨s,(Order.le_succ ξ.val).trans le,s.proper,s.borel,fin,fun _ => Iff.rfl,
    s.control.iseqv,s.ideal.diff_code_borel s.borel,red,s.no_reduction_at_stage_rank eE r,
    fun _ m h => primeCompose_has_actual_column_copy s.I s.J m h⟩

/-- Each target supplies its own reduction, at the original ambient rank
or to isomorphism of the typed countable structures. -/
def target492 (ξ : CountableRank) {Y : Type u} [MeasurableSpace Y] (H : Setoid Y) : Prop :=
  potentialRankRead.{u,v} H ξ.val ∨
  (∃ g : Y → StructureTape, Measurable g ∧ ∀ x y, H.r x y ↔ structureIso (g x) (g y))

theorem both_classes492 (s : PrimeStageData) (ξ : CountableRank) (le : ξ.val ≤ s.rank.val)
    {Y : Type u} [MeasurableSpace Y] (H : Setoid Y) (f : Cantor → Y) (mf : Measurable f)
    (hf : ∀ x y, s.ideal.Rel x y → H.r (f x) (f y)) (h : target492.{u,v} ξ H) :
    bothFixedClasses H.r f := by
  rcases h with ⟨Z,t,m,c,b,R,eq,r,g,mg,red⟩ | ⟨g,mg,red⟩
  · exact prime_rank_both_classes s (H := H) f mf hf R eq (r.mono le) g mg red
  · let obs : Observation (fun _ : Unit => Y) (fun _ => H) s.control :=
      ⟨fun _ => f, fun _ => mf, fun _ => hf⟩
    exact native_prime_both_classes obs s.ifin s.jfin () g mg red

/-- Prime extensions, prime.tex 66–84. The choice of s precedes every
target, family and prescribed set. D is disagreement modulo s.ideal. -/
theorem printed_prime_extensions_4_9_2 {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (E : X → X → Prop) (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (eE : Equivalence E) (ξ : CountableRank) (_hξ : 1 ≤ ξ.val) :
    ∃ s : PrimeStageData, StrictColumns492 E ξ s ∧
    (∀ {Y : Type u} [MeasurableSpace Y] (H : Setoid Y) (f : Cantor → Y),
      Measurable f → (∀ x y, s.ideal.Rel x y → H.r (f x) (f y)) →
      target492.{u,v} ξ H → bothFixedClasses H.r f) ∧
    ∀ {ι : Type w} [Countable ι] {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)]
      (H : ∀ i, Setoid (Y i)) (f : ∀ i, Cantor → Y i),
      (∀ i, Measurable (f i)) → (∀ i x y, s.ideal.Rel x y → (H i).r (f i x) (f i y)) →
      (∀ i, target492.{u,v} ξ (H i)) →
      ∀ A : Set Cantor, MeasurableSet A → (¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) →
      ∃ e : Cantor → Cantor, Continuous e ∧ Injective e ∧ range e ⊆ A ∧
        ((∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
         (∀ x y, s.ideal.Rel (e x) (e y) ↔ s.ideal.Rel x y)) ∧
        ∀ i x y, (H i).r (f i (e x)) (f i (e y)) := by
  obtain ⟨s,hs⟩ := exists_strict_columns492 E mE eE ξ
  refine ⟨s,hs,?_,?_⟩
  · intro Y m H f mf hf h
    exact both_classes492 s ξ hs.rank H f mf hf h
  intro ι cnt Y m H f mf hf h A mA large
  exact simultaneous_copy492 JPCube.fairHaar
    (fun e => (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
              (∀ x y, s.ideal.Rel (e x) (e y) ↔ s.ideal.Rel x y))
    hs.copy H f (fun i => both_classes492 s ξ hs.rank (H i) (f i) (mf i) (hf i) (h i)) A mA large

#print axioms exists_strict_columns492
#print axioms both_classes492
#print axioms printed_prime_extensions_4_9_2
end InvariantsUniversality.PrimeExtension

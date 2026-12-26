import AnalyticHull
import LNEnumerate
import IUBorelCategoryStock
import Mathlib.MeasureTheory.Measure.Prod

/-!
Independent formalization for the shared implications of Products and orbit
relations. The build assigns this file the module name IU931MeasureCategory
to resolve the existing consumer's import. No old receiver object is needed.

We project the two incidence relations from triples directly, apply
invariant separation in Z × Y, and fill the bad fibers. This works on
standard Borel spaces regardless of the multiplicities of the reduction.
-/

namespace InvariantsUniversality.MeasureCategory
open Set MeasureTheory HKLColoring BorelCategory

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

structure Reduction [MeasurableSpace X] [MeasurableSpace Z]
    (E : Setoid X) (R : Setoid Z) (f : X → Z) : Prop where
  source : MeasurableSet (graphOf E)
  target : MeasurableSet (graphOf R)
  borel : Measurable f
  rel : ∀ x x', E x x' ↔ R (f x) (f x')

def Invariant (E : Setoid X) (P : Set (X × Y)) : Prop :=
  ∀ x x', E x x' → Section P x = Section P x'

def CountableChoice [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (P : Set (X × Y)) : Prop :=
  ∃ s : X → ℕ → Y, Measurable s ∧ (∀ x n, (x,s x n) ∈ P) ∧
    ∀ x x', E x x' → range (s x) = range (s x')

def ChoiceM [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (P : Set (X × Y)),
    MeasurableSet P → Invariant E P → (∀ x, 0 < μ (Section P x)) → CountableChoice E P

def ChoiceC [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → Invariant E P →
    (∀ x, ¬ IsMeagre (Section P x)) → CountableChoice E P

def OrdinaryM (X : Type u) [MeasurableSpace X] : Prop :=
  ∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (P : Set (X × Y)),
    MeasurableSet P → (∀ x, 0 < μ (Section P x)) →
    ∃ s : X → Y, Measurable s ∧ ∀ x, (x,s x) ∈ P

def OrdinaryC (X : Type u) [MeasurableSpace X] : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → (∀ x, ¬ IsMeagre (Section P x)) →
    ∃ s : X → Y, Measurable s ∧ ∀ x, (x,s x) ∈ P

variable [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  {E : Setoid X} {R : Setoid Z} {f : X → Z}

/-- Incidence anywhere in the class of an image point. -/
def spread (R : Setoid Z) (f : X → Z) (P : Set (X × Y)) : Set (Z × Y) :=
  {p | ∃ x, R (f x) p.1 ∧ (x,p.2) ∈ P}

section Extend
variable [MeasurableSpace Y] [StandardBorelSpace Y]

theorem spread_analytic [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    (d : Reduction E R f) {P : Set (X × Y)} (m : MeasurableSet P) :
    AnalyticSet (spread R f P) := by
  let L : Set (X × (Z × Y)) := {t | R (f t.1) t.2.1 ∧ (t.1,t.2.2) ∈ P}
  have ml : MeasurableSet L :=
    (d.target.preimage ((d.borel.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).inter
      (m.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have eq : spread R f P = Prod.snd '' L := by
    ext p
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(x,p),hx,rfl⟩
    · rintro ⟨⟨x,p⟩,h,rfl⟩
      exact ⟨x,h⟩
  rw [eq]
  exact ml.analyticSet_image measurable_snd

/-- Both halves use the same saturated domain. No Borelness of that
domain is asserted. Each hit class recovers its entire original section. -/
theorem extend_on_hits (d : Reduction E R f) {P : Set (X × Y)}
    (mp : MeasurableSet P) (ip : Invariant E P) :
    ∃ B : Set (Z × Y), MeasurableSet B ∧ Invariant R B ∧
      ∀ x z, R (f x) z → Section B z = Section P x := by
  let := upgradeStandardBorel Z
  let := upgradeStandardBorel Y
  let T := Setoid.prod R (⟨Eq,eq_equivalence⟩ : Setoid Y)
  have mt : MeasurableSet (graphOf T) :=
    (d.target.preimage ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have apart : ∀ a ∈ spread R f P, ∀ b ∈ spread R f Pᶜ, ¬ T a b := by
    rintro ⟨z,y⟩ ⟨x,hx,hy⟩ ⟨w,t⟩ ⟨u,hu,ht⟩ h
    have e : E x u := (d.rel x u).mpr (R.trans hx (R.trans h.1 (R.symm hu)))
    have same : y = t := h.2
    apply ht
    change t ∈ Section P u
    rw [← same, ← ip x u e]
    exact hy
  obtain ⟨B,pos,neg,mb,stable⟩ := exists_invariant_borel_separator mt.analyticSet
    (spread_analytic d mp) (spread_analytic d mp.compl) apart
  refine ⟨B,mb,?_,?_⟩
  · intro z w h
    ext y
    exact ⟨fun hy => stable (z,y) hy (w,y) ⟨h,rfl⟩,
      fun hy => stable (w,y) hy (z,y) ⟨R.symm h,rfl⟩⟩
  · intro x z hx
    ext y
    exact ⟨fun hy => by_contra fun no =>
      disjoint_left.mp neg (show (z,y) ∈ B from hy) ⟨x,hx,no⟩,
      fun hy => pos (a := (z,y)) ⟨x,hx,hy⟩⟩

/-- Repair the failed test by putting the entire output space in those
fibers. None of the candidate lists at image points is affected. -/
theorem transfer_test (d : Reduction E R f) {P : Set (X × Y)}
    (mp : MeasurableSet P) (ip : Invariant E P)
    (Good : Set Y → Prop) (total : Good univ)
    (test : ∀ B : Set (Z × Y), MeasurableSet B → MeasurableSet {z | Good (Section B z)})
    (hp : ∀ x, Good (Section P x))
    (solve : ∀ Q : Set (Z × Y), MeasurableSet Q → Invariant R Q →
      (∀ z, Good (Section Q z)) → CountableChoice R Q) : CountableChoice E P := by
  classical
  obtain ⟨B,mb,ib,agree⟩ := extend_on_hits d mp ip
  let A := {z | Good (Section B z)}
  let Q := B ∪ (Prod.fst ⁻¹' A)ᶜ
  have mq : MeasurableSet Q := mb.union ((test B mb).preimage measurable_fst).compl
  have fibers (z : Z) : Section Q z =
      if Good (Section B z) then Section B z else univ := by
    ext y
    change ((z,y) ∈ B ∨ ¬ Good (Section B z)) ↔ _
    by_cases h : Good (Section B z)
    · rw [ite_eq_left h, or_iff_left (not_not.mpr h)]
      rfl
    · rw [ite_eq_right h]
      exact iff_of_true (Or.inr h) (mem_univ _)
  have iq : Invariant R Q := by
    intro z w h
    rw [fibers z, fibers w, ib z w h]
  have gq (z : Z) : Good (Section Q z) := by
    rw [fibers z]
    split
    · assumption
    · exact total
  have hit (x : X) : Section Q (f x) = Section P x := by
    rw [fibers (f x), agree x _ (R.refl _), ite_eq_left (hp x)]
  obtain ⟨s,ms,sel,stable⟩ := solve Q mq iq gq
  refine ⟨s ∘ f, ms.comp d.borel, ?_, fun x u h => stable _ _ ((d.rel x u).mp h)⟩
  intro x n
  change s (f x) n ∈ Section P x
  rw [← hit x]
  exact sel _ _

end Extend

theorem M_down (d : Reduction E R f) (h : ChoiceM.{w,v} R) :
    ChoiceM.{u,v} E := by
  intro Y mY sY μ prob P mp ip hp
  refine transfer_test d mp ip (fun S => 0 < μ S) (by rw [measure_univ]; exact zero_lt_one)
    ?_ hp (h Y μ)
  intro B mb
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := μ) mb)

theorem C_down (d : Reduction E R f) (h : ChoiceC.{w,v} R) :
    ChoiceC.{u,v} E := by
  intro Y tY pY mY bY P mp ip hp
  rcases isEmpty_or_nonempty X with hx | hx
  · exact ⟨isEmptyElim, measurable_of_empty _, fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  obtain ⟨x⟩ := hx
  let : Nonempty Y := ⟨(nonempty_of_not_isMeagre (hp x)).choose⟩
  let := upgradeStandardBorel Z
  refine transfer_test d mp ip (fun S => ¬ IsMeagre S)
    (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) ?_ hp (h Y)
  intro B mb
  simpa only [largeParameters, inter_univ] using
    measurableSet_largeParameters mb (isOpen_univ (X := Y))

/-- One Borel choice per parameter gives the image of the whole class.
Repetitions and the order of the enumeration play no role. -/
theorem class_image [MeasurableSpace Y] (mr : MeasurableSet (graphOf R))
    (hc : ∀ z, {w | R z w}.Countable) {P : Set (Z × Y)} (ip : Invariant R P)
    (ordinary : ∃ s : Z → Y, Measurable s ∧ ∀ z, (z,s z) ∈ P) :
    CountableChoice R P := by
  obtain ⟨s,ms,select⟩ := ordinary
  obtain ⟨e,_,me,enum,_,_⟩ :=
    LusinNovikov.exists_borel_class_enumerator_and_reanchor R R.iseqv mr hc
  let l := fun z n => s (e n z)
  have image_eq (z : Z) : range (l z) = s '' {w | R z w} := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨e n z,(enum z _).mpr ⟨n,rfl⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨n,rfl⟩ := (enum z w).mp hw
      exact ⟨n,rfl⟩
  refine ⟨l, measurable_pi_iff.mpr (fun n => ms.comp (me n)), ?_, ?_⟩
  · intro z n
    change s (e n z) ∈ Section P z
    rw [ip z (e n z) ((enum z _).mpr ⟨n,rfl⟩)]
    exact select _
  · intro z w h
    rw [image_eq, image_eq]
    have same : {t | R z t} = {t | R w t} := by
      ext t
      exact ⟨R.trans (R.symm h), R.trans h⟩
    rw [same]

theorem EC_M (d : Reduction E R f) (hc : ∀ z, {w | R z w}.Countable)
    (ordinary : OrdinaryM.{w,v} Z) : ChoiceM.{u,v} E := by
  apply M_down d
  intro Y mY sY μ prob P mp ip hp
  exact class_image d.target hc ip (ordinary Y μ P mp hp)

theorem EC_C (d : Reduction E R f) (hc : ∀ z, {w | R z w}.Countable)
    (ordinary : OrdinaryC.{w,v} Z) : ChoiceC.{u,v} E := by
  apply C_down d
  intro Y tY pY mY bY P mp ip hp
  exact class_image d.target hc ip (ordinary Y P mp hp)

end InvariantsUniversality.MeasureCategory

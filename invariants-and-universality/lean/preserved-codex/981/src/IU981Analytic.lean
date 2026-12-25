import IU981Base
import AnalyticHull

/-! The projective quantifiers used in the last paragraph on printed p. 151. -/
open Set Function MeasureTheory
namespace InvariantsUniversality.DoubleLarge

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev AN (p : X → Prop) : Prop := AnalyticSet {x | p x}
abbrev CA (p : X → Prop) : Prop := AnalyticSet {x | ¬ p x}

theorem an_and [T2Space X] {p q : X → Prop} (hp : AN p) (hq : AN q) :
    AN (fun x => p x ∧ q x) := HKLColoring.analytic_inter hp hq

theorem an_or {p q : X → Prop} (hp : AN p) (hq : AN q) :
    AN (fun x => p x ∨ q x) := by
  let D (b : Bool) : Set X := if b then {x | p x} else {x | q x}
  have hD (b : Bool) : AnalyticSet (D b) := by cases b; exact hq; exact hp
  unfold AN
  rw [show {x | p x ∨ q x} = ⋃ b, D b by ext; simp [D, Bool.exists_bool, or_comm]]
  exact AnalyticSet.iUnion hD

theorem an_ex {p : X → Y → Prop} (hp : AN (fun t : X × Y => p t.1 t.2)) :
    AN (fun x => ∃ y, p x y) := by
  unfold AN
  rw [show {x | ∃ y, p x y} = Prod.fst '' {t : X × Y | p t.1 t.2} by ext; simp]
  exact hp.image_of_continuous continuous_fst

theorem an_all [T2Space X] {ι : Type} [Nonempty ι] [Countable ι] {p : X → ι → Prop}
    (hp : ∀ i, AN (fun x => p x i)) : AN (fun x => ∀ i, p x i) := by
  unfold AN
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact AnalyticSet.iInter hp

theorem ca_and {p q : X → Prop} (hp : CA p) (hq : CA q) :
    CA (fun x => p x ∧ q x) := by
  unfold CA
  simp only [not_and_or]
  exact an_or hp hq

theorem ca_all {p : X → Y → Prop} (hp : CA (fun t : X × Y => p t.1 t.2)) :
    CA (fun x => ∀ y, p x y) := by
  unfold CA
  simp only [not_forall]
  exact an_ex hp

theorem ca_not {p : X → Prop} (hp : AN p) : CA (fun x => ¬ p x) := by
  unfold CA
  simp only [not_not]
  exact hp

/-- Boldface Σ¹₂ with an ordinary Baire real as witness. -/
def SigmaTwo (S : Set X) : Prop :=
  ∃ C : Set (X × B), AnalyticSet Cᶜ ∧ S = Prod.fst '' C

theorem sigma_project [PolishSpace X] [Nonempty Y] [PolishSpace Y]
    {p : X → Y → Prop} (hp : CA (fun t : X × Y => p t.1 t.2)) :
    SigmaTwo {x | ∃ y, p x y} := by
  obtain ⟨f,hf,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  refine ⟨{t | p t.1 (f t.2)},hp.preimage (continuous_fst.prodMk (hf.comp continuous_snd)),?_⟩
  ext x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := hs y
    exact ⟨(x,b),hy,rfl⟩
  · rintro ⟨⟨_,b⟩,hb,rfl⟩
    exact ⟨f b,hb⟩

end InvariantsUniversality.DoubleLarge

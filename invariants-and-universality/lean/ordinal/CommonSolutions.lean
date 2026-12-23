import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Chapter 1, Common solutions and joint fibers (Theorem 1.6.1).
Pinned monograph commit dcbbcc7e4412fa8bf9937f082618b28412e4bf39. -/
universe uι uX uZ uY uA
namespace InvariantsUniversality.Chapter1.Common
open Set Function MeasureTheory MeasurableSpace
set_option linter.style.haveILetI false
noncomputable section

abbrev Cantor := ℕ → Bool
abbrev Rel (α : Type*) := α → α → Prop

def IsReduction {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (L : Rel Z) (P : Rel X) (r : Z → X) : Prop :=
  Measurable r ∧ ∀ z w, L z w ↔ P (r z) (r w)

theorem IsReduction.comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {L : Rel Z} {R : Rel Y} {P : Rel X}
    {r : Y → X} {s : Z → Y} (hr : IsReduction R P r) (hs : IsReduction L R s) :
    IsReduction L P (r ∘ s) :=
  ⟨hr.1.comp hs.1, fun z w => (hs.2 z w).trans (hr.2 (s z) (s w))⟩

def PrimeToEquality {Z : Type*} [MeasurableSpace Z] (L : Rel Z) : Prop :=
  ∀ f : Z → Cantor, Measurable f → (∀ z w, L z w → f z = f w) →
    ∃ s, IsReduction L L s ∧ ∀ z w, f (s z) = f (s w)

theorem prime_countable_tuple {ι Z : Type*} [Countable ι] [MeasurableSpace Z]
    {L : Rel Z} (hp : PrimeToEquality L)
    (A : ι → Type*) [∀ i, MeasurableSpace (A i)] [∀ i, StandardBorelSpace (A i)]
    (g : ∀ i, Z → A i) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i z w, L z w → g i z = g i w) :
    ∃ s, IsReduction L L s ∧ ∀ i z w, g i (s z) = g i (s w) := by
  let G (z : Z) (i : ι) := g i z
  have hG : Measurable G := measurable_pi_iff.2 hg
  obtain ⟨e,he,hei⟩ := measurable_injection_nat_bool_of_countablySeparated (α := ∀ i, A i)
  obtain ⟨s, hs, hs'⟩ := hp (e ∘ G) (he.comp hG) (by
    intro z w h
    exact congrArg e (funext fun i => hi i z w h))
  exact ⟨s, hs, fun i z w => congrFun (hei (hs' z w)) i⟩

def classOf {Y : Type*} (H : Rel Y) (y : Y) : Set Y := {x | H x y}

theorem classOf_eq {Y : Type*} {H : Rel Y} (h : Equivalence H) (y z : Y) :
    classOf H y = classOf H z ↔ H y z := by
  constructor
  · intro e
    exact show y ∈ classOf H z from e ▸ (show y ∈ classOf H y from h.refl y)
  · intro hyz
    ext x
    exact ⟨fun hxy => h.trans hxy hyz, fun hxz => h.trans hxz (h.symm hyz)⟩

section Families
variable {ι : Type uι} {X : Type uX} {Z : Type uZ}
variable (Y : ι → Type uY)
variable [MeasurableSpace X] [MeasurableSpace Z] [∀ i, MeasurableSpace (Y i)]
variable (P : Rel X) (L : Rel Z) (H : ∀ i, Rel (Y i))
variable (f : ∀ i, X → Y i)

def BorelHomFamily : Prop :=
  ∀ i, Measurable (f i) ∧ ∀ x y, P x y → H i (f i x) (f i y)

def FiberCarries : Prop :=
  ∃ r, IsReduction L P r ∧ ∀ i, ∃ y, ∀ z, H i (f i (r z)) y

/-- Different task/quotient classes can carry unrelated standard Borel
structures on their allowed portions of the common answer set. -/
structure Problem where
  Answer : ι → Type uA
  carrier : ∀ i, Set (Y i) → Set (Answer i)
  ms : ∀ i c, MeasurableSpace (carrier i c)
  std : ∀ i c, @StandardBorelSpace (carrier i c) (ms i c)
  good : ∀ i, X → Set (Answer i)
  nonempty : ∀ i x, (good i x).Nonempty
  eligible : ∀ i x, good i x ⊆ carrier i (classOf (H i) (f i x))

variable {Y H f} in
def Problem.Local (A : Problem.{uι,uX,uY,uA} Y H f) : Prop :=
  ∀ i (r : Z → X), IsReduction L P r → ∀ y : Y i,
    (∀ z, H i (f i (r z)) y) →
      ∃ g : Z → A.carrier i (classOf (H i) y),
        @Measurable _ _ _ (A.ms i (classOf (H i) y)) g ∧
        (∀ z w, L z w → g z = g w) ∧ ∀ z, (g z).1 ∈ A.good i (r z)

variable {Y H f} in
def Problem.Fixed (A : Problem.{uι,uX,uY,uA} Y H f) : Prop :=
  ∃ r, IsReduction L P r ∧ ∀ i, ∃ b : A.Answer i, ∀ z, b ∈ A.good i (r z)

def EveryProblemFixed : Prop :=
  ∀ A : Problem.{uι,uX,uY,uA} Y H f, A.Local P L → A.Fixed P L

def EverySingletonFixed : Prop :=
  ∀ labels : ∀ i, Set (Y i) → Cantor, ∃ r, IsReduction L P r ∧
    ∀ i, ∃ b : Cantor, ∀ z, labels i (classOf (H i) (f i (r z))) = b

def EveryBorelSectionFixed : Prop :=
  ∀ A : ι → Set (X × Cantor), (∀ i, MeasurableSet (A i)) →
    (∀ i x, ∃ b, (x,b) ∈ A i) →
    (∀ i x y, H i (f i x) (f i y) → ∀ b, (x,b) ∈ A i ↔ (y,b) ∈ A i) →
    ∃ r, IsReduction L P r ∧ ∀ i, ∃ b, ∀ z, (r z,b) ∈ A i

theorem homFamily_iff_product :
    BorelHomFamily Y P H f ↔
      Measurable (fun x i => f i x) ∧ ∀ x y, P x y → ∀ i, H i (f i x) (f i y) := by
  constructor
  · intro hf
    exact ⟨measurable_pi_iff.2 fun i => (hf i).1, fun x y h i => (hf i).2 x y h⟩
  · rintro ⟨hm, hh⟩ i
    exact ⟨measurable_pi_iff.1 hm i, fun x y h => hh x y h i⟩

omit [∀ i, MeasurableSpace (Y i)] in
theorem fiberCarries_iff_product :
    FiberCarries Y P L H f ↔
      ∃ r, IsReduction L P r ∧ ∃ y : ∀ i, Y i, ∀ z i, H i (f i (r z)) (y i) := by
  constructor
  · rintro ⟨r, hr, hc⟩
    choose y hy using hc
    exact ⟨r, hr, y, fun z i => hy i z⟩
  · rintro ⟨r, hr, y, hy⟩
    exact ⟨r,hr,fun i => ⟨y i,fun z => hy z i⟩⟩

end Families
section Proofs
variable {ι : Type uι} {X : Type uX} {Z : Type uZ} {Y : ι → Type uY}
variable [Countable ι] [Nonempty Z] [MeasurableSpace X] [MeasurableSpace Z]
variable [∀ i, MeasurableSpace (Y i)]
variable {P : Rel X} {L : Rel Z} {H : ∀ i, Rel (Y i)} {f : ∀ i, X → Y i}

omit [∀ i, MeasurableSpace (Y i)] in
theorem fixed_of_fiber (hp : PrimeToEquality L)
    (h : FiberCarries Y P L H f) (A : Problem.{uι,uX,uY,uA} Y H f)
    (hA : A.Local P L) : A.Fixed P L := by
  obtain ⟨r, hr, hclass⟩ := h
  choose y hy using hclass
  let B (i : ι) : Type uA := A.carrier i (classOf (H i) (y i))
  letI mB (i : ι) : MeasurableSpace (B i) := A.ms i _
  letI sB (i : ι) : StandardBorelSpace (B i) := A.std i _
  have ha (i : ι) : ∃ g : Z → B i, Measurable g ∧
      (∀ z w, L z w → g z = g w) ∧ ∀ z, (g z).1 ∈ A.good i (r z) :=
    hA i r hr (y i) (hy i)
  choose g hgmeas hginv hgacc using ha
  obtain ⟨s, hs, hg⟩ := prime_countable_tuple (ι := ι) (Z := Z) hp B g hgmeas hginv
  let z₀ := Classical.choice (inferInstance : Nonempty Z)
  refine ⟨r ∘ s, hr.comp hs, fun i => ⟨(g i (s z₀)).1, fun z => ?_⟩⟩
  exact (hg i z z₀) ▸ hgacc i (s z)

omit [Countable ι] [Nonempty Z] [∀ i, MeasurableSpace (Y i)] in
theorem singletons_of_everyProblemFixed (hH : ∀ i, Equivalence (H i))
    (h : EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f) :
    EverySingletonFixed Y P L H f := by
  intro labels
  let one (i : ι) (c : Set (Y i)) : Set (ULift.{uA} Cantor) :=
    {ULift.up (labels i c)}
  letI (i : ι) (c : Set (Y i)) : MeasurableSpace (one i c) := ⊤
  letI (i : ι) (c : Set (Y i)) : Subsingleton (one i c) :=
    ⟨fun x y => Subtype.ext (Set.mem_singleton_iff.1 x.2 |>.trans (Set.mem_singleton_iff.1 y.2).symm)⟩
  letI (i : ι) (c : Set (Y i)) : DiscreteMeasurableSpace (one i c) :=
    ⟨fun _ => trivial⟩
  let A : Problem.{uι,uX,uY,uA} Y H f :=
    { Answer := fun _ => ULift.{uA} Cantor
      carrier := one
      ms := fun _ _ => ⊤
      std := fun i c => inferInstanceAs (StandardBorelSpace (one i c))
      good := fun i x => one i (classOf (H i) (f i x))
      nonempty := fun _ _ => singleton_nonempty _
      eligible := fun _ _ => Subset.rfl }
  have hloc : A.Local P L := by
    intro i r hr y hy
    let a : A.carrier i (classOf (H i) y) := ⟨ULift.up (labels i (classOf (H i) y)), rfl⟩
    refine ⟨fun _ => a, measurable_const, fun _ _ _ => rfl, fun z => ?_⟩
    change a.1 ∈ one i (classOf (H i) (f i (r z)))
    rw [(classOf_eq (hH i) _ _).2 (hy z)]
    exact a.2
  obtain ⟨r,hr,hfix⟩ := h A hloc
  refine ⟨r,hr,?_⟩
  intro i
  obtain ⟨b,hb⟩ := hfix i
  exact ⟨b.down, fun z => congrArg ULift.down ((Set.mem_singleton_iff.1 (hb z)).symm)⟩

omit [Countable ι] in
theorem singleton_fiber [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i)) (h : EverySingletonFixed Y P L H f) :
    FiberCarries Y P L H f := by
  classical
  choose e he hEinj using fun i => measurable_injection_nat_bool_of_countablySeparated (α := Y i)
  let chooseClass (i : ι) (c : Set (Y i)) (hc : c.Nonempty) := hc.some
  let label (i : ι) (c : Set (Y i)) : Cantor :=
    if hc : c.Nonempty then e i (chooseClass i c hc) else fun _ => false
  obtain ⟨r,hr,hfix⟩ := h label
  let z₀ := Classical.choice (inferInstance : Nonempty Z)
  refine ⟨r,hr,fun i => ⟨f i (r z₀), fun z => ?_⟩⟩
  obtain ⟨b,hb⟩ := hfix i
  let x := f i (r z)
  let y := f i (r z₀)
  have hx : (classOf (H i) x).Nonempty := ⟨x,(hH i).refl x⟩
  have hy : (classOf (H i) y).Nonempty := ⟨y,(hH i).refl y⟩
  have heq : label i (classOf (H i) x) = label i (classOf (H i) y) :=
    (hb z).trans (hb z₀).symm
  obtain e' : chooseClass i (classOf (H i) x) hx = chooseClass i (classOf (H i) y) hy :=
    hEinj i (by simpa only [label, dite_eq_left hx, dite_eq_left hy] using heq)
  have h₁ : H i (chooseClass i (classOf (H i) x) hx) x := hx.some_mem
  have h₂ : H i (chooseClass i (classOf (H i) y) hy) y := hy.some_mem
  exact (hH i).trans ((hH i).symm h₁) (e'.symm ▸ h₂)

/-- Fixed-homomorphism version of Theorem 1.6.1. All three assertions
are equivalent for the same family of maps. -/
theorem commonSolutionsFixedFamily [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i)) (hp : PrimeToEquality L) :
    (FiberCarries Y P L H f ↔ EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f) ∧
    (EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f ↔ EverySingletonFixed Y P L H f) := by
  have h₁ : FiberCarries Y P L H f → EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f :=
    fun h A hA => fixed_of_fiber hp h A hA
  have h₂ : EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f → EverySingletonFixed Y P L H f :=
    singletons_of_everyProblemFixed hH
  have h₃ : EverySingletonFixed Y P L H f → FiberCarries Y P L H f := singleton_fiber hH
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

omit [Countable ι] [∀ i, MeasurableSpace (Y i)] in
theorem sections_of_fiber (hH : ∀ i, Equivalence (H i)) (h : FiberCarries Y P L H f) :
    EveryBorelSectionFixed Y P L H f := by
  intro A _ hA hinv
  obtain ⟨r,hr,hfiber⟩ := h
  let z₀ := Classical.choice (inferInstance : Nonempty Z)
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hA i (r z₀)
  obtain ⟨y,hy⟩ := hfiber i
  exact ⟨b, fun z => (hinv i (r z) (r z₀) ((hH i).trans (hy z) ((hH i).symm (hy z₀))) b).2 hb⟩

omit [Countable ι] in
theorem fiber_of_sections [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i)) (hB : ∀ i, MeasurableSet {p : Y i × Y i | H i p.1 p.2})
    (hf : ∀ i, Measurable (f i)) (h : EveryBorelSectionFixed Y P L H f) :
    FiberCarries Y P L H f := by
  choose e he hEinj using fun i => measurable_injection_nat_bool_of_countablySeparated (α := Y i)
  let A (i : ι) : Set (X × Cantor) :=
    Prod.map id (e i) '' {p : X × Y i | H i (f i p.1) p.2}
  have hA (i : ι) : MeasurableSet (A i) := by
    have hProd : MeasurableEmbedding (Prod.map (@id X) (e i)) :=
      MeasurableEmbedding.id.prodMap ((he i).measurableEmbedding (hEinj i))
    apply hProd.measurableSet_image.2
    exact (hB i).preimage ((hf i).comp measurable_fst |>.prodMk measurable_snd)
  have read (i : ι) (x : X) (b : Cantor) :
      (x,b) ∈ A i ↔ ∃ y, H i (f i x) y ∧ e i y = b := by
    constructor
    · rintro ⟨⟨x',y⟩, hy, hxy⟩
      have e' : x' = x := congrArg Prod.fst hxy
      exact ⟨y,e' ▸ hy,congrArg Prod.snd hxy⟩
    · rintro ⟨y,hy,hb⟩
      exact ⟨(x,y),hy,Prod.ext rfl hb⟩
  have hpos (i : ι) (x : X) : ∃ b, (x,b) ∈ A i :=
    ⟨e i (f i x), (read i x _).2 ⟨f i x, (hH i).refl _, rfl⟩⟩
  have hinv (i : ι) (x y : X) (hxy : H i (f i x) (f i y)) (b : Cantor) :
      (x,b) ∈ A i ↔ (y,b) ∈ A i := by
    rw [read,read]
    constructor
    · rintro ⟨v,hv,hbv⟩
      exact ⟨v,(hH i).trans ((hH i).symm hxy) hv,hbv⟩
    · rintro ⟨v,hv,hbv⟩
      exact ⟨v,(hH i).trans hxy hv,hbv⟩
  obtain ⟨r,hr,hfix⟩ := h A hA hpos hinv
  let z₀ := Classical.choice (inferInstance : Nonempty Z)
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hfix i
  obtain ⟨y₀,_,hby₀⟩ := (read i (r z₀) b).1 (hb z₀)
  refine ⟨y₀,fun z => ?_⟩
  obtain ⟨y,hz,hby⟩ := (read i (r z) b).1 (hb z)
  exact (hEinj i (hby.trans hby₀.symm)) ▸ hz

omit [Countable ι] [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)] in
theorem classInvariantSections_locallySolvable
    (hH : ∀ i, Equivalence (H i)) (A : ι → Set (X × Cantor))
    (hA : ∀ i x, ∃ b, (x,b) ∈ A i)
    (hinv : ∀ i x y, H i (f i x) (f i y) → ∀ b, (x,b) ∈ A i ↔ (y,b) ∈ A i)
    (i) (r : Z → X) (y : Y i) (hy : ∀ z, H i (f i (r z)) y) :
    ∃ g : Z → Cantor, Measurable g ∧ (∀ z w, L z w → g z = g w) ∧
      ∀ z, (r z,g z) ∈ A i := by
  let z₀ := Classical.choice (inferInstance : Nonempty Z)
  obtain ⟨b,hb⟩ := hA i (r z₀)
  exact ⟨fun _ => b, measurable_const, fun _ _ _ => rfl, fun z =>
    (hinv i (r z) (r z₀) ((hH i).trans (hy z) ((hH i).symm (hy z₀))) b).2 hb⟩

omit [Countable ι] in
/-- The final Borel-target clause of Theorem 1.6.1. The test accepts
arbitrary nonempty Borel sections constant on each observed class;
local solvability is automatic for those sections. -/
theorem commonSolutionsBorelSection [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i))
    (hB : ∀ i, MeasurableSet {p : Y i × Y i | H i p.1 p.2})
    (hf : ∀ i, Measurable (f i)) :
    FiberCarries Y P L H f ↔ EveryBorelSectionFixed Y P L H f :=
  ⟨sections_of_fiber hH, fiber_of_sections hH hB hf⟩

variable (Y P L H)

/-- Theorem 1.6.1, common solutions and joint fibers. The universal
quantifiers range over all Borel homomorphisms to the fixed product.
The proof does not require analyticity of the equivalence relations. -/
theorem commonSolutionsAndJointFibers [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i)) (hp : PrimeToEquality L) :
    ((∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f → FiberCarries Y P L H f) ↔
      (∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f →
        EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f)) ∧
    ((∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f →
        EveryProblemFixed.{uι,uX,uZ,uY,uA} Y P L H f) ↔
      (∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f → EverySingletonFixed Y P L H f)) := by
  exact ⟨⟨fun h f hf => (commonSolutionsFixedFamily hH hp).1.1 (h f hf),
      fun h f hf => (commonSolutionsFixedFamily hH hp).1.2 (h f hf)⟩,
    ⟨fun h f hf => (commonSolutionsFixedFamily hH hp).2.1 (h f hf),
      fun h f hf => (commonSolutionsFixedFamily hH hp).2.2 (h f hf)⟩⟩

omit [Countable ι] in
theorem commonSolutionsAndJointFibersBorel [∀ i, StandardBorelSpace (Y i)]
    (hH : ∀ i, Equivalence (H i))
    (hB : ∀ i, MeasurableSet {p : Y i × Y i | H i p.1 p.2}) :
    (∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f → FiberCarries Y P L H f) ↔
    (∀ f : ∀ i, X → Y i, BorelHomFamily Y P H f → EveryBorelSectionFixed Y P L H f) :=
  ⟨fun h f hf => (commonSolutionsBorelSection hH hB (fun i => (hf i).1)).1 (h f hf),
    fun h f hf => (commonSolutionsBorelSection hH hB (fun i => (hf i).1)).2 (h f hf)⟩

end Proofs

end
end InvariantsUniversality.Chapter1.Common

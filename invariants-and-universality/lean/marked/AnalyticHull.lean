module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open Set Function MeasureTheory
open scoped Topology

set_option linter.style.haveILetI false

namespace InvariantsUniversality.HKLColoring

def RelIndependent {X : Type*} (R : Set (X × X)) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (x,y) ∉ R

def relImage {X : Type*} (R : Set (X × X)) (A : Set X) : Set X :=
  {y | ∃ x ∈ A, (x,y) ∈ R}

def graphOf {X : Type*} (E : Setoid X) : Set (X × X) :=
  {p | E p.1 p.2}

theorem analytic_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ×ˢ B) := by
  obtain ⟨D,_,_,f,hf,hfA⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  obtain ⟨H,_,_,g,hg,hgB⟩ := analyticSet_iff_exists_polishSpace_range.mp hB
  rw [← hfA, ← hgB, ← Set.range_prodMap]
  exact analyticSet_range_of_polishSpace (hf.prodMap hg)

theorem analytic_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  rw [show A ∩ B = ⋂ b : Bool, if b then A else B by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr (fun b => by cases b <;> simp [hx.1,hx.2])
    · intro hx
      exact ⟨by simpa using mem_iInter.mp hx true, by simpa using mem_iInter.mp hx false⟩]
  exact AnalyticSet.iInter (fun b => by cases b <;> simp [hA,hB])

theorem analytic_univ_of_analytic_equivalence {X : Type*} [TopologicalSpace X]
    {E : Setoid X} (hE : AnalyticSet (graphOf E)) : AnalyticSet (univ : Set X) := by
  rw [← show Prod.fst '' graphOf E = univ by
    apply eq_univ_of_forall
    intro x
    exact ⟨(x,x),E.refl x,rfl⟩]
  exact hE.image_of_continuous continuous_fst

theorem analytic_of_measurable_continuous_surj
    {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace X] [MeasurableSpace X] {f : Z → X}
    (hfc : Continuous f) (hfm : Measurable f) (hfs : Surjective f)
    {A : Set X} (hA : MeasurableSet A) : AnalyticSet A := by
  rw [← hfs.image_preimage A]
  exact (hA.preimage hfm).analyticSet.image_of_continuous hfc

theorem analytic_of_measurable_on_analytic_space {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (hX : AnalyticSet (univ : Set X))
    {A : Set X} (hA : MeasurableSet A) : AnalyticSet A := by
  obtain ⟨D,_,_,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hX
  letI : MeasurableSpace D := borel _
  haveI : BorelSpace D := ⟨rfl⟩
  exact analytic_of_measurable_continuous_surj hf hf.measurable (range_eq_univ.mp hr) hA

/-- Uses the product measurable structure, without asserting it equals the
Borel sigma algebra of X×X for an arbitrary Hausdorff X. -/
theorem analytic_of_product_measurable_on_analytic_space {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (hX : AnalyticSet (univ : Set X))
    {A : Set (X × X)} (hA : MeasurableSet A) : AnalyticSet A := by
  obtain ⟨D,_,_,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hX
  letI : MeasurableSpace D := borel _
  haveI : BorelSpace D := ⟨rfl⟩
  exact analytic_of_measurable_continuous_surj (hf.prodMap hf)
    (hf.measurable.prodMap hf.measurable)
    ((range_eq_univ.mp hr).prodMap (range_eq_univ.mp hr)) hA

theorem analytic_relImage {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : AnalyticSet (univ : Set X)) {A : Set X} {R : Set (X × X)}
    (hA : AnalyticSet A) (hR : AnalyticSet R) : AnalyticSet (relImage R A) := by
  rw [show relImage R A = Prod.snd '' ((A ×ˢ (univ : Set X)) ∩ R) by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨(x,y),⟨⟨hx,mem_univ y⟩,hxy⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,hz,rfl⟩
      exact ⟨x,hz.1.1,hz.2⟩]
  exact (analytic_inter (analytic_prod hA hX) hR).image_of_continuous continuous_snd

/-- Lusin separation twice gives an actual measurable independent superset. -/
theorem exists_measurable_independent_hull {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (hX : AnalyticSet (univ : Set X))
    {A : Set X} {R : Set (X × X)} (hA : AnalyticSet A) (hR : AnalyticSet R)
    (hsym : ∀ x y, (x,y) ∈ R → (y,x) ∈ R) (hind : RelIndependent R A) :
    ∃ B : Set X, A ⊆ B ∧ MeasurableSet B ∧ RelIndependent R B := by
  have hd : Disjoint A (relImage R A) := Set.disjoint_left.mpr (by
    rintro y hy ⟨x,hx,hxy⟩
    exact hind x hx y hy hxy)
  obtain ⟨C,hAC,hdC,hCB⟩ := hA.measurablySeparable (analytic_relImage hX hA hR) hd
  have hd2 : Disjoint A (relImage R C) := Set.disjoint_left.mpr (by
    rintro y hy ⟨x,hx,hxy⟩
    exact Set.disjoint_left.mp hdC ⟨y,hy,hsym x y hxy⟩ hx)
  obtain ⟨D,hAD,hdD,hDB⟩ := hA.measurablySeparable
    (analytic_relImage hX (analytic_of_measurable_on_analytic_space hX hCB) hR) hd2
  exact ⟨C ∩ D,fun x hx => ⟨hAC hx,hAD hx⟩,hCB.inter hDB,
    fun x hx y hy hxy => Set.disjoint_left.mp hdD ⟨x,hx.1,hxy⟩ hy.2⟩

private theorem saturating_independent_of_diff {X : Type*} {E F : Setoid X} (hEF : E ≤ F)
    {A : Set X} (hA : RelIndependent (graphOf F \ graphOf E) A) :
    RelIndependent (graphOf F \ graphOf E) (relImage (graphOf E) A) := by
  intro x hx y hy hxy
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  exact hA a ha b hb ⟨F.trans (hEF hax) (F.trans hxy.1 (hEF (E.symm hby))),
    fun hab => hxy.2 (E.trans (E.symm hax) (E.trans hab hby))⟩

/-- Miller, Lecture III, Proposition 2. The independent hull is Borel and
E-invariant, not merely a hull for the original color test. -/
theorem exists_invariant_independent_borel_hull {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {E F : Setoid X}
    (hEF : E ≤ F) (hE : AnalyticSet (graphOf E)) (hnE : AnalyticSet (graphOf E)ᶜ)
    (hF : AnalyticSet (graphOf F)) {A : Set X}
    (hA : AnalyticSet A) (hind : RelIndependent (graphOf F \ graphOf E) A) :
    ∃ B : Set X, A ⊆ B ∧ MeasurableSet B ∧ RelIndependent (graphOf F \ graphOf E) B ∧
      ∀ x ∈ B, ∀ y, E x y → y ∈ B := by
  classical
  let R := graphOf F \ graphOf E
  have hX : AnalyticSet (univ : Set X) := analytic_univ_of_analytic_equivalence hE
  have hR : AnalyticSet R := analytic_inter hF hnE
  have hs (x y : X) (h : (x,y) ∈ R) : (y,x) ∈ R :=
    ⟨F.symm h.1,fun he => h.2 (E.symm he)⟩
  let good := {B : Set X // AnalyticSet B ∧ RelIndependent R B}
  have hex (B : good) : ∃ C : Set X, B.val ⊆ C ∧ MeasurableSet C ∧ RelIndependent R C :=
    exists_measurable_independent_hull hX B.property.1 hR hs B.property.2
  let C (B : good) := (hex B).choose
  have hC (B : good) : B.val ⊆ C B ∧ MeasurableSet (C B) ∧ RelIndependent R (C B) :=
    (hex B).choose_spec
  let next (B : good) : good :=
    ⟨relImage (graphOf E) (C B),
      analytic_relImage hX (analytic_of_measurable_on_analytic_space hX (hC B).2.1) hE,
      saturating_independent_of_diff hEF (hC B).2.2⟩
  let seq : ℕ → good := Nat.rec ⟨A,hA,hind⟩ (fun _ a => next a)
  let B (n : ℕ) := C (seq n)
  have step (n : ℕ) : relImage (graphOf E) (B n) ⊆ B (n+1) := (hC (seq (n+1))).1
  have mono : Monotone B := monotone_nat_of_le_succ fun n _ hx =>
    step n ⟨_,hx,E.refl _⟩
  refine ⟨⋃ n, B n,fun x hx => mem_iUnion.mpr ⟨0,(hC (seq 0)).1 hx⟩,
    MeasurableSet.iUnion (fun n => (hC (seq n)).2.1),?_,?_⟩
  · rintro x hx y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact (hC (seq (max n m))).2.2 x (mono (le_max_left _ _) hn) y (mono (le_max_right _ _) hm)
  · intro x hx y hxy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,step n ⟨x,hn,hxy⟩⟩

/-- Miller, Lecture III, Proposition 1, in the stronger single-separator
form. The complement of the returned invariant Borel set gives the other
side of the E-discrete Borel pair. -/
theorem exists_invariant_borel_separator {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {E : Setoid X}
    (hE : AnalyticSet (graphOf E)) {A D : Set X}
    (hA : AnalyticSet A) (hD : AnalyticSet D)
    (hsep : ∀ x ∈ A, ∀ y ∈ D, ¬ E x y) :
    ∃ B : Set X, A ⊆ B ∧ Disjoint B D ∧ MeasurableSet B ∧
      ∀ x ∈ B, ∀ y, E x y → y ∈ B := by
  classical
  let Z := relImage (graphOf E) D
  have hX := analytic_univ_of_analytic_equivalence hE
  have hZ : AnalyticSet Z := analytic_relImage hX hD hE
  have hAZ : Disjoint A Z := Set.disjoint_left.mpr (by
    rintro x hx ⟨y,hy,hyx⟩
    exact hsep x hx y hy (E.symm hyx))
  let good := {B : Set X // AnalyticSet B ∧ Disjoint B Z}
  have hex (B : good) : ∃ C : Set X, B.val ⊆ C ∧ Disjoint Z C ∧ MeasurableSet C :=
    B.property.1.measurablySeparable hZ B.property.2
  let C (B : good) := (hex B).choose
  have hC (B : good) : B.val ⊆ C B ∧ Disjoint Z (C B) ∧ MeasurableSet (C B) :=
    (hex B).choose_spec
  let next (B : good) : good :=
    ⟨relImage (graphOf E) (C B),
      analytic_relImage hX (analytic_of_measurable_on_analytic_space hX (hC B).2.2) hE,
      Set.disjoint_left.mpr (by
        rintro x ⟨b,hb,hbx⟩ ⟨d,hd,hdx⟩
        have hdb : E d b := E.trans (show E d x from hdx) (E.symm (show E b x from hbx))
        exact Set.disjoint_left.mp (hC B).2.1 ⟨d,hd,hdb⟩ hb)⟩
  let seq : ℕ → good := Nat.rec ⟨A,hA,hAZ⟩ (fun _ B => next B)
  let B (n : ℕ) := C (seq n)
  refine ⟨⋃ n, B n, fun x hx => mem_iUnion.mpr ⟨0,(hC (seq 0)).1 hx⟩,
    Set.disjoint_left.mpr (by
      intro x hx hD'
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hC (seq n)).2.1 ⟨x,hD',E.refl x⟩ hn),
    MeasurableSet.iUnion (fun n => (hC (seq n)).2.2), ?_⟩
  intro x hx y hxy
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n+1,(hC (seq (n+1))).1 ⟨x,hn,hxy⟩⟩

end InvariantsUniversality.HKLColoring

end


import IUPrintedErasureImageForkStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3700000

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _=>trivial⟩

private theorem measurableSet_varCylinder {X : Type u} [MeasurableSpace X]
    {s : X→List ℕ} (hs : Measurable s) {p : X→BaireCode} (hp : Measurable p) :
    MeasurableSet {x | p x∈cylinder (s x)} := by
  have e : {x | p x∈cylinder (s x)} =
      ⋃ t : List ℕ,{x | s x=t}∩{x | p x∈cylinder t} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h=>⟨s x,rfl,h⟩,by rintro ⟨t,rfl,h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun t=>
    ((measurableSet_singleton t).preimage hs).inter ((cylinder_closed t).measurableSet.preimage hp)

theorem goodImageFork_measurable {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : BaireCode→Y} (hf : Continuous f) (g : BaireCode→Z) :
    MeasurableSet {v : Y×ImageForkCode | goodImageFork f g v.1 v.2} := by
  let D := Y×ImageForkCode
  let s (l : WordCode) (v : D) := v.2.1 l
  let p (l : WordCode) (v : D) := v.2.2 l
  have hs (l : WordCode) : Measurable (s l) := (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
  have hp (l : WordCode) : Measurable (p l) := (measurable_pi_apply l).comp (measurable_snd.comp measurable_snd)
  let A (l : WordCode) : Set D :=
    {v | p l v∈cylinder (s l v) ∧ f (p l v)=v.1 ∧ l.length≤(s l v).length}
  let B (l : WordCode) (b : Bool) : Set D :=
    {v | cylinder (s (b::l) v)⊆cylinder (s l v)}
  let C (l : WordCode) : Set D :=
    {v | Disjoint (g '' cylinder (s (false::l) v)) (g '' cylinder (s (true::l) v))}
  have eq : {v : D | goodImageFork f g v.1 v.2}=(⋂ l,A l)∩(⋂ l,⋂ b,B l b)∩⋂ l,C l := by
    ext v
    simp only [goodImageFork,mem_ofPred_eq,mem_inter_iff,mem_iInter,A,B,C,p,s]
    exact ⟨fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h=>⟨h.1.1,h.1.2,h.2⟩⟩
  have hA (l : WordCode) : MeasurableSet (A l) :=
    (measurableSet_varCylinder (hs l) (hp l)).inter
      ((measurableSet_eq_fun (hf.measurable.comp (hp l)) measurable_fst).inter
        ((Set.to_countable {t : List ℕ | l.length≤t.length}).measurableSet.preimage (hs l)))
  have hB (l : WordCode) (b : Bool) : MeasurableSet (B l b) :=
    (Set.to_countable {q : List ℕ×List ℕ | cylinder q.1⊆cylinder q.2}).measurableSet.preimage
      ((hs (b::l)).prodMk (hs l))
  have hC (l : WordCode) : MeasurableSet (C l) :=
    (Set.to_countable {q : List ℕ×List ℕ | Disjoint (g '' cylinder q.1) (g '' cylinder q.2)}).measurableSet.preimage
      ((hs (false::l)).prodMk (hs (true::l)))
  rw [eq]
  exact ((MeasurableSet.iInter hA).inter
    (MeasurableSet.iInter fun l=>MeasurableSet.iInter (hB l))).inter (MeasurableSet.iInter hC)

/-- Exact analytic bad-base test for an analytic graph, rather than
the easier Borel-only case. Different witnesses for the same value
are not counted as distinct. -/
theorem analytic_uncountable_sections_of_analytic {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    {P : Set (Y×Z)} (hP : AnalyticSet P) :
    AnalyticSet {y | ¬{z | (y,z)∈P}.Countable} := by
  rw [AnalyticSet] at hP
  rcases hP with hE|⟨F,hF,hRan⟩
  · have e : {y | ¬{z | (y,z)∈P}.Countable}=(∅ : Set Y) := by ext y; simp [hE]
    rw [e]
    exact analyticSet_empty
  · let f := Prod.fst ∘ F
    let g := Prod.snd ∘ F
    have hEq (y : Y) : {z | (y,z)∈P}=g '' {p | f p=y} := by
      ext z
      rw [←hRan]
      constructor
      · rintro ⟨p,h⟩
        exact ⟨p,congrArg Prod.fst h,congrArg Prod.snd h⟩
      · rintro ⟨p,h₁,h₂⟩
        exact ⟨p,Prod.ext h₁ h₂⟩
    have hcf : Continuous f := continuous_fst.comp hF
    have hcg : Continuous g := continuous_snd.comp hF
    have e : {y | ¬{z | (y,z)∈P}.Countable} =
        Prod.fst '' {v : Y×ImageForkCode | goodImageFork f g v.1 v.2} := by
      ext y
      constructor
      · intro h
        change ¬{z | (y,z)∈P}.Countable at h
        rw [hEq] at h
        obtain ⟨W,hW⟩ := goodImageFork_exists f g hcg y h
        exact ⟨(y,W),hW,rfl⟩
      · rintro ⟨⟨y,W⟩,hW,rfl⟩
        change ¬{z | (y,z)∈P}.Countable
        rw [hEq]
        exact goodImageFork_uncountable hcf hW
    rw [e]
    exact (goodImageFork_measurable hcf g).analyticSet_image measurable_fst

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.analytic_uncountable_sections_of_analytic

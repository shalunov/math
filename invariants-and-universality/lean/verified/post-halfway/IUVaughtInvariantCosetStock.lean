import IUVaughtGateActionStock
import IUBorelCategoryStock
import IUMarkedExhaustionPi03Stock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze.ExhaustionRoster (IsPi03 isPi03_of_bank)
open scoped Classical Topology
noncomputable section
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type z} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem invariant_read_pi03_coset (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (r : X→Y) (mr : Measurable r) (F : ℕ→ℕ→Set Y) (hF : ∀ m j,IsClosed (F m j))
    (hInv : ∀ (s : G) (x : X), r (s • x)∈(⋂ m,⋃ j,F m j) ↔ r x∈(⋂ m,⋃ j,F m j))
    (x : X) :
    r x∈(⋂ m,⋃ j,F m j) ↔ ∀ (m : ℕ) (a : FiberIndex B),
      ∃ (j : ℕ) (b : FiberIndex B),fiberAt B b⊆fiberAt B a ∧
        x∉deltaOn B (r ⁻¹' (F m j)ᶜ) b := by
  let U (m : ℕ) : Set X := ⋃ j,r ⁻¹' F m j
  have mF (m j : ℕ) : MeasurableSet (r ⁻¹' F m j) := (hF m j).measurableSet.preimage mr
  have mU (m : ℕ) : MeasurableSet (U m) := MeasurableSet.iUnion (mF m)
  constructor
  · intro hx m a
    have ha : x∈deltaOn B (U m) a := by
      obtain ⟨s,hs⟩ := B.surj a.1 a.2
      intro hm
      apply not_isMeagre_of_isOpen (B.openFiber a.1 a.2) ⟨s,hs⟩ (hm.mono ?_)
      intro g hg
      have hr := (hInv g x).mpr hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hr m)
      exact ⟨mem_iUnion.mpr ⟨j,hj⟩,hg⟩
    change x∈deltaOn B (⋃ j,r ⁻¹' F m j) a at ha
    rw [deltaOn_iUnion] at ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    have hc : x∈deltaOn B ((r ⁻¹' F m j)ᶜ)ᶜ a := by simpa only [compl_compl] using hj
    obtain ⟨b,hba,hb⟩ := (deltaOn_compl B ((mF m j).compl) a x).mp hc
    exact ⟨j,b,hba,hb⟩
  · intro h
    have mbad (m : ℕ) : IsMeagre {g : G | g • x∉U m} := by
      let E (c : B.K 0) : Set G := {g : G | g • x∉U m}∩fiberAt B ⟨0,c⟩
      have he : {g : G | g • x∉U m}=⋃ c,E c := by
        ext g
        constructor
        · intro hg
          exact mem_iUnion.mpr ⟨B.q 0 g,hg,rfl⟩
        · intro hg
          obtain ⟨c,hc⟩ := mem_iUnion.mp hg
          exact hc.1
      rw [he]
      apply isMeagre_iUnion
      intro c
      by_contra hm
      have ho : x∈deltaOn B (U m)ᶜ ⟨0,c⟩ := hm
      obtain ⟨b,_hb,hb'⟩ := (deltaOn_compl B (mU m) ⟨0,c⟩ x).mp ho
      obtain ⟨j,d,hd,hd'⟩ := h m b
      have hg₁ : IsMeagre ({g : G | g • x∈U m}∩fiberAt B b) :=
        Classical.not_not.mp hb'
      have hg₂ : IsMeagre ({g : G | g • x∉r ⁻¹' F m j}∩fiberAt B d) :=
        Classical.not_not.mp hd'
      obtain ⟨g,hg⟩ := B.surj d.1 d.2
      apply not_isMeagre_of_isOpen (B.openFiber d.1 d.2) ⟨g,hg⟩ ((hg₁.union hg₂).mono _)
      intro t ht
      by_cases hh : t • x∈r ⁻¹' F m j
      · exact .inl ⟨mem_iUnion.mpr ⟨j,hh⟩,hd ht⟩
      · exact .inr ⟨hh,ht⟩
    have hne : (⋂ m,{g : G | g • x∈U m}).Nonempty := by
      by_contra he
      apply not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set G)) ⟨1,trivial⟩
      apply (isMeagre_iUnion mbad).mono
      intro g _
      by_contra hg
      apply he
      exact ⟨g,mem_iInter.mpr (fun m=>by
        by_contra hbad
        exact hg (mem_iUnion.mpr ⟨m,hbad⟩))⟩
    obtain ⟨g,hg⟩ := hne
    apply (hInv g x).mp
    apply mem_iInter.mpr
    intro m
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hg m)
    exact mem_iUnion.mpr ⟨j,hj⟩

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.invariant_read_pi03_coset

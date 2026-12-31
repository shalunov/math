import Lipecki2013.Tags
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

variable {P : ℕ → RawOutputFinitePartition n}

def pureMass (x : Extensions μ n) := mass (part x.raw)

/-- The same complement works for every tag, even if the patch is null. -/
theorem attain_common (cof : RawHullRankCofinal (m := m) μ P) :
    let U := patch μ P
    let h := rawRelativeInfiniteRank_measurable (m := m) μ P univ
    ∃ (y : Extensions (μ.restrict Uᶜ) n) (x : Tag → Extensions μ n),
      Extreme y ∧ IsCA y ∧
      (∀ s, Extreme (x s) ∧ clip h.compl (x s) = y ∧ pureMass (x s) = μ U) ∧
      Pairwise (fun s t => Separated (part (x s).raw) (part (x t).raw)) := by
  let U := patch μ P
  have h : RawMS m U := rawRelativeInfiniteRank_measurable (m := m) μ P univ
  obtain ⟨V,hV,dj,sub,hull⟩ := rawFullHull_disjoint_sequence_infinitePatch (m := m) μ P
  obtain ⟨x,hx,sep⟩ := tagged_rows μ h hV dj sub hull
  obtain ⟨y,hy⟩ := extreme_exists (μ.restrict Uᶜ) n
  have ca := outside_ca cof y
  have e (s : Tag) := part_paste h (hx s).2 ca
  refine ⟨y,fun s => paste h (x s) y,hy,ca,?_,?_⟩
  · intro s
    refine ⟨paste_extreme h (hx s).1 hy,(clip_paste h (x s) y).2,?_⟩
    unfold pureMass
    rw [e,mass_ext,Measure.restrict_apply_univ]
  · intro s t ne
    rw [e,e]
    exact sep ne

theorem maxima (cof : RawHullRankCofinal (m := m) μ P) :
    IsGreatest (Set.range (pureMass (μ := μ) (n := n))) (μ (patch μ P)) ∧
    IsGreatest (pureMass '' {x : Extensions μ n | Extreme x}) (μ (patch μ P)) := by
  obtain ⟨_,x,_,_,ex,_⟩ := attain_common cof
  let s : Tag := fun _ => false
  refine ⟨⟨⟨x s,(ex s).2.2⟩,?_⟩,⟨⟨x s,(ex s).1,(ex s).2.2⟩,?_⟩⟩
  · rintro _ ⟨y,rfl⟩
    exact upper cof y
  · rintro _ ⟨y,_,rfl⟩
    exact upper cof y

theorem pairwise_extremes (cof : RawHullRankCofinal (m := m) μ P) (pos : 0 < μ (patch μ P)) :
    ∃ x : Tag ↪ Extensions μ n,
      (∀ s, Extreme (x s) ∧ ¬ IsCA (x s) ∧ pureMass (x s) = μ (patch μ P)) ∧
      Pairwise (fun s t => Separated (part (x s).raw) (part (x t).raw)) := by
  obtain ⟨_,x,_,_,ex,sep⟩ := attain_common cof
  have nz (s : Tag) : mass (part (x s).raw) ≠ 0 := by
    change pureMass (x s) ≠ 0
    rw [(ex s).2.2]
    exact pos.ne'
  have inj : Injective x := by
    intro s t e
    by_contra ne
    exact (sep ne).ne (nz s) (by rw [e])
  exact ⟨⟨x,inj⟩,fun s => ⟨(ex s).1,mt (zero_iff_ca (x s)).mpr (nz s),(ex s).2.2⟩,sep⟩

theorem allCA_iff_null (cof : RawHullRankCofinal (m := m) μ P) :
    (∀ x : Extensions μ n, IsCA x) ↔ μ (patch μ P) = 0 := by
  constructor
  · intro ca
    obtain ⟨x,h⟩ := (maxima cof).1.1
    exact h.symm.trans ((zero_iff_ca x).mpr (ca x))
  · intro z x
    exact (zero_iff_ca x).mp (nonpos_iff_eq_zero.mp ((upper cof x).trans_eq z))

end Lipecki2013

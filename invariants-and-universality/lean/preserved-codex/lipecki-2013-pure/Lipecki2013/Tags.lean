import Lipecki2013.Extreme
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

abbrev Tag := RawPureCubeColumn → Bool

/-- An actual event separates the two original charges. -/
def Separated {r : MeasurableSpace Ω} (d e : Charge r) : Prop :=
  ∃ A : Event r, d.value A = 0 ∧ e.value (flip A) = 0

theorem Separated.symm {r : MeasurableSpace Ω} {d e : Charge r}
    (h : Separated d e) : Separated e d := by
  obtain ⟨A,ha,hb⟩ := h
  refine ⟨flip A,hb,?_⟩
  rwa [show flip (flip A) = A from Subtype.ext (compl_compl _)]

theorem Separated.ne {r : MeasurableSpace Ω} {d e : Charge r}
    (h : Separated d e) (hd : mass d ≠ 0) : d ≠ e := by
  rintro rfl
  obtain ⟨A,a,b⟩ := h
  apply hd
  exact (value_split d A ⟨univ,MeasurableSet.univ⟩).trans (by
    change mass (slice d A) + mass (slice d (flip A)) = _
    rw [mass_slice,mass_slice,a,b,zero_add])

variable {V : ℕ → Set Ω} {hV : ∀ j, RawMS (m ⊔ n) (V j)}
  {A : ℕ → RawPureCubeColumn → Bool}

theorem separate_bits {x y : Extensions μ n} {s t : Tag}
    (hx : x.read (rawPureStoneTag V hV A id s)ᶜ = 0)
    (hy : y.read (rawPureStoneTag V hV A id t)ᶜ = 0)
    (c : RawPureCubeColumn) (a : s c = false) (b : t c = true) :
    Separated x.raw y.raw := by
  let E := rawPureStoneColumnToken V hV A c
  refine ⟨E,?_,?_⟩
  · rw [← law_hat]
    refine measure_mono_null ?_ hx
    intro z hz ht
    have eq : z.1 E = s c := mem_iInter.mp ht c
    exact Bool.false_ne_true (a.symm.trans (eq.symm.trans hz))
  · rw [← law_hat,show rawStoneHat _ (flip E) = (rawStoneHat _ E)ᶜ from
      rawStoneHat_compl (rawSigmaAlgebra (m ⊔ n)) E]
    apply measure_mono_null _ hy
    apply compl_subset_compl.mpr
    intro z hz
    have eq : z.1 E = t c := mem_iInter.mp hz c
    exact eq.trans b

theorem separate_tags {x y : Extensions μ n} {s t : Tag}
    (hx : x.read (rawPureStoneTag V hV A id s)ᶜ = 0)
    (hy : y.read (rawPureStoneTag V hV A id t)ᶜ = 0)
    (ne : s ≠ t) : Separated x.raw y.raw := by
  obtain ⟨c,nc⟩ := Function.ne_iff.mp ne
  cases a : s c <;> cases b : t c
  · exact (nc (a.trans b.symm)).elim
  · exact separate_bits hx hy c a b
  · exact (separate_bits hy hx c b a).symm
  · exact (nc (a.trans b.symm)).elim

theorem tagged_rows (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    (hU : RawMS m U) (hV : ∀ j, RawMS (m ⊔ n) (V j)) (dj : Pairwise (Disjoint on V))
    (sub : ∀ j, V j ⊆ U) (hull : ∀ j, rawBaseHull (m := m) μ (V j) =ᵐ[μ] U) :
    ∃ x : Tag → Extensions (μ.restrict U) n,
      (∀ s, Extreme (x s) ∧ RawPurePositive (x s).raw) ∧
      Pairwise (fun s t => Separated (x s).raw (x t).raw) := by
  obtain ⟨A,hA⟩ := exists_rawPureCubeMatrix
  have cover := rawPureStoneTailCube_image_covers μ V hV dj hU sub hull A hA
  let T := rawPureStoneTail V hV
  let D := rawPureStoneTag V hV A id
  have choose (s : Tag) : ∃ x : Extensions (μ.restrict U) n,
      Extreme x ∧ x.read (T ∩ D s)ᶜ = 0 := by
    apply extreme_carried
    · exact (rawPureStoneTail_closed V hV).inter (rawPureStoneTag_closed V hV A id s)
    · intro y hy
      obtain ⟨z,hz,eq⟩ := cover (show (y,s) ∈ _ from ⟨hy,mem_univ _⟩)
      refine ⟨z,⟨hz,mem_iInter.mpr fun c => ?_⟩,congrArg Prod.fst eq⟩
      exact congrFun (congrArg Prod.snd eq) c
  choose x ex hx using choose
  have tag (s : Tag) : (x s).read (D s)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr inter_subset_right) (hx s)
  refine ⟨x,fun s => ⟨ex s,?_⟩,fun s t ne => separate_tags (tag s) (tag t) ne⟩
  have u : (x s).read Tᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr inter_subset_left) (hx s)
  have p := rawPurePositive_of_stoneTail_carried V hV dj (rawChargeRadon (x s).raw) u
  rwa [radonRawCharge_of_rawChargeRadon] at p

end Lipecki2013

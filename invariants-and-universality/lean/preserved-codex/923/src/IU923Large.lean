import IU923Borel
import Mathlib.Topology.Baire.BaireMeasurable

/-! Exchange the two section quantifiers for the actual Borel field.
The probability proof uses Fubini on the complement. The category proof
uses Kuratowski–Ulam, proved here by a countable basis argument. -/

open Set Filter MeasureTheory TopologicalSpace
open InvariantsUniversality.RowPermutation

namespace IU923

variable {P : W → Set B}

theorem large_measure (ν : Measure B) [IsProbabilityMeasure ν]
    (h : MeasurableSet {p : W × B | p.2 ∈ P p.1}) (hP : ∀ x, 0 < ν (P x)) :
    0 < ν {y | 0 < μ {x | y ∈ P x}} := by
  apply pos_iff_ne_zero.mpr
  intro hn
  have hy : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, y ∉ P x := by
    have he : ∀ᵐ y ∂ν, ¬ 0 < μ {x | y ∈ P x} := by
      rw [ae_iff]
      simpa only [not_not] using hn
    refine he.mono fun y hzero => ?_
    rw [ae_iff]
    simpa only [not_not] using (not_ne_iff.mp (mt pos_iff_ne_zero.mpr hzero))
  have hx := (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun x y => y ∉ P x) h.compl).mpr hy
  obtain ⟨x, hzero⟩ := hx.exists
  apply (hP x).ne'
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hzero

section KuratowskiUlam

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]

private theorem dense_open_sections {G : Set (X × Y)} (ho : IsOpen G) (hd : Dense G) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x,y) ∈ G := by
  have ht : ∀ᶠ x in residual X, ∀ V ∈ countableBasis Y, ∃ y ∈ V, (x,y) ∈ G := by
    apply (eventually_countable_ball (countable_countableBasis Y)).mpr
    intro V hV
    have hv := isOpen_of_mem_countableBasis hV
    let T := Prod.fst '' ((univ ×ˢ V) ∩ G)
    have hot : IsOpen T := isOpenMap_fst _ ((isOpen_univ.prod hv).inter ho)
    have hdt : Dense T := by
      refine dense_iff_inter_open.mpr fun U hu hne => ?_
      obtain ⟨⟨x,y⟩, ⟨hx, hy⟩, hxy⟩ :=
        hd.inter_open_nonempty _ (hu.prod hv) (hne.prod (nonempty_of_mem_countableBasis hV))
      exact ⟨x, hx, (x,y), ⟨⟨mem_univ _, hy⟩, hxy⟩, rfl⟩
    refine mem_of_superset (residual_of_dense_open hot hdt) ?_
    rintro _ ⟨⟨x,y⟩, ⟨⟨_, hy⟩, hxy⟩, rfl⟩
    exact ⟨y, hy, hxy⟩
  refine ht.mono fun x hx => residual_of_dense_open ?_ ?_
  · exact ho.preimage (continuous_const.prodMk continuous_id)
  · exact (isBasis_countableBasis Y).dense_iff.mpr fun V hV _ => hx V hV

theorem residual_sections {p : X × Y → Prop} (h : ∀ᶠ z in residual (X × Y), p z) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, p (x,y) := by
  obtain ⟨S, ho, hd, hc, hS⟩ := mem_residual_iff.mp h
  have hs : ∀ᶠ x in residual X, ∀ G ∈ S, ∀ᶠ y in residual Y, (x,y) ∈ G :=
    (eventually_countable_ball hc).mpr fun G hg => dense_open_sections (ho G hg) (hd G hg)
  exact hs.mono fun _ hx => ((eventually_countable_ball hc).mpr hx).mono
    fun _ hy => hS (mem_sInter.mpr hy)

end KuratowskiUlam

theorem large_category (h : MeasurableSet {p : W × B | p.2 ∈ P p.1})
    (hP : ∀ x, ¬ IsMeagre (P x)) : ¬ IsMeagre {y | ¬ IsMeagre {x | y ∈ P x}} := by
  obtain ⟨U, ho, he⟩ := h.residualEq_isOpen
  have hagree : ∀ᶠ p in residual (W × B), p.2 ∈ P p.1 ↔ p ∈ U := eventuallyEqSet_iff.mp he
  have hne : U.Nonempty := by
    obtain ⟨x, hx⟩ := (dense_of_mem_residual (residual_sections hagree)).nonempty
    by_contra hn
    apply hP x
    exact Eventually.mono hx fun y hy hmem => hn ⟨(x,y), hy.mp hmem⟩
  have hs : ∀ᶠ p in residual (B × W), p.1 ∈ P p.2 ↔ (p.2,p.1) ∈ U :=
    (tendsto_residual_of_isOpenMap continuous_swap (Homeomorph.prodComm B W).isOpenMap).eventually
      hagree
  intro hm
  have hy : ∀ᶠ y in residual B, IsMeagre {x | y ∈ P x} := by
    simpa only [IsMeagre, Filter.Eventually, Set.compl_ofPred, not_not] using hm
  have hd := dense_of_mem_residual ((residual_sections hs).and hy)
  obtain ⟨y, ⟨⟨x, y⟩, hxy, rfl⟩, heq, hmy⟩ :=
    hd.inter_open_nonempty _ (isOpenMap_snd _ ho) (hne.image Prod.snd)
  have hu : IsOpen {z : W | (z,y) ∈ U} := ho.preimage (continuous_id.prodMk continuous_const)
  apply not_isMeagre_of_isOpen hu ⟨x, hxy⟩
  have hmy' : ∀ᶠ z in residual W, y ∉ P z := hmy
  exact (heq.and hmy').mono fun _ hz hu' => hz.2 (hz.1.mpr hu')

end IU923

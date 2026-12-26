import IU921CategorySplice
import IU921HaarWholeField

open Set Filter MeasureTheory
open InvariantsUniversality.RowPermutation (Ω μ C Window)

namespace InvariantsUniversality.TypicalConstantSelection

abbrev Baire := ℕ → ℕ

def F (x z : Ω) : Prop :=
  {i : ℕ | {j : ℕ | x i j ≠ z i j}.Infinite}.Finite

theorem F_window (x z : Ω) :
    F x z ↔ ∃ S : Window, ∀ i ∉ S, {j : ℕ | x i j ≠ z i j}.Finite := by
  constructor
  · intro h
    unfold F at h
    refine ⟨h.toFinset, fun i hi => ?_⟩
    by_contra hn
    exact hi (h.mem_toFinset.mpr hn)
  · rintro ⟨S,hS⟩
    apply S.finite_toSet.subset
    intro i hi
    by_contra h
    exact hi (hS i h)

/-- Literal section equality as in IU911Pullback, with no dependency on its broader lane. -/
def FieldInvariant (E : Ω → Ω → Prop) (P : Set (Ω × Baire)) : Prop :=
  ∀ x x', E x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P

def D (L : Filter Ω) (P : Set (Ω × Baire)) : Set Baire :=
  {y | ∀ᶠ x in L, (x,y) ∈ P}

def PairLaw (L : Filter (Ω × Ω)) (P : Set (Ω × Baire)) : Prop :=
  ∃ T : Set (Ω × Ω), MeasurableSet T ∧ T ∈ L ∧
    ∀ p ∈ T, Prod.mk p.2 ⁻¹' P = Prod.mk p.1 ⁻¹' P

/-- The exact data consumed by the two original pair theorems. -/
def Labels (P : Set (Ω × Baire)) : Prop :=
  ∃ (A : RowCore.Family) (K : C → Set Baire),
    ∀ L ∈ ({ae μ, residual Ω} : Set (Filter Ω)),
      RowCore.Regular L A ∧ RowCore.Capture L A ∧
        ∀ᶠ x in L, Prod.mk x ⁻¹' P = ⋃ v ∈ A x, K v

theorem pairs_of_labels {P : Set (Ω × Baire)}
    (hF : FieldInvariant F P) (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty)
    (h : Labels P) : PairLaw (ae (μ.prod μ)) P ∧ PairLaw (residual (Ω × Ω)) P := by
  obtain ⟨A,K,H⟩ := h
  obtain ⟨rm,cm,dm⟩ := H (ae μ) (by simp)
  obtain ⟨rc,cc,dc⟩ := H (residual Ω) (by simp)
  let Q := fun x : Ω => Prod.mk x ⁻¹' P
  obtain ⟨T,mT,nT,eT,_⟩ := haar_whole_field_pair_921 A K Q rm cm dm
    (fun x z h => hF x z ((F_window x z).mpr h))
  refine ⟨⟨T,mT,mem_ae_iff.mpr nT,eT⟩, ?_⟩
  exact (category_whole_component_splice Q A K rc cc (by
    filter_upwards [dc] with z hz y
    change y ∈ Prod.mk z ⁻¹' P ↔ _
    simp only [hz, mem_iUnion, exists_prop]) hF hne).1

def OneSection (L : Filter Ω) (P : Set (Ω × Baire)) : Prop :=
  ∃ z : Ω, ∀ᶠ x in L, Prod.mk x ⁻¹' P = Prod.mk z ⁻¹' P

theorem fibres_of_pairs {P : Set (Ω × Baire)}
    (hm : PairLaw (ae (μ.prod μ)) P) (hc : PairLaw (residual (Ω × Ω)) P) :
    OneSection (ae μ) P ∧ OneSection (residual Ω) P := by
  let := RowCore.res_ne
  obtain ⟨T,_,hT,eT⟩ := hm
  obtain ⟨G,_,hG,eG⟩ := hc
  have eq : ∀ᵐ p ∂μ.prod μ, Prod.mk p.2 ⁻¹' P = Prod.mk p.1 ⁻¹' P := by
    filter_upwards [hT] with p hp using eT p hp
  obtain ⟨z,hz⟩ := (TauCeti.eventually_eventually_right_of_mem_residual hG).exists
  exact ⟨(Measure.ae_ae_of_ae_prod eq).exists, z,
    hz.mono fun x hx => (eG (x,z) hx).symm⟩

theorem transfer {P : Set (Ω × Baire)} {L : Filter (Ω × Ω)}
    (h : PairLaw L P) (s : Ω → Baire) (hs : ∀ z, (z, s z) ∈ P) :
    ∀ᶠ p in L, (p.1, s p.2) ∈ P := by
  obtain ⟨T,_,hT,eq⟩ := h
  filter_upwards [hT] with p hp
  change s p.2 ∈ Prod.mk p.1 ⁻¹' P
  rw [← eq p hp]
  exact hs p.2

variable {L : Filter Ω} [L.NeBot] {P : Set (Ω × Baire)}

theorem identify (h : OneSection L P) :
    ∃ z, D L P = Prod.mk z ⁻¹' P ∧ ∀ᶠ x in L, Prod.mk x ⁻¹' P = D L P := by
  obtain ⟨z,hz⟩ := h
  have e : D L P = Prod.mk z ⁻¹' P := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := (hz.and hy).exists
      rw [← hx]
      exact hxy
    · intro hy
      exact hz.mono fun x hx => show y ∈ Prod.mk x ⁻¹' P by rwa [hx]
  exact ⟨z,e,by rwa [e]⟩

theorem common_fibre (h : OneSection L P)
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty) :
    IsSigmaCompact (D L P) ∧ (D L P).Nonempty := by
  obtain ⟨z,e,_⟩ := identify h
  rw [e]
  exact ⟨hK z,hne z⟩

theorem dichotomy (h : OneSection L P) (y : Baire) :
    (y ∈ D L P ↔ ∃ᶠ x in L, (x,y) ∈ P) ∧
    (y ∉ D L P ↔ ∃ᶠ x in L, (x,y) ∉ P) := by
  obtain ⟨_,_,he⟩ := identify h
  have e : ∀ᶠ x in L, (x,y) ∈ P ↔ y ∈ D L P := by
    filter_upwards [he] with x hx
    exact Set.ext_iff.mp hx y
  constructor
  · exact ⟨fun hy => (e.mono fun _ hx => hx.mpr hy).frequently,
      fun f => by obtain ⟨x,hx,hxy⟩ := (f.and_eventually e).exists; exact hxy.mp hx⟩
  · exact ⟨fun hy => (e.mono fun _ hx => mt hx.mp hy).frequently,
      fun f => by obtain ⟨x,hx,hxy⟩ := (f.and_eventually e).exists; exact mt hxy.mpr hx⟩

end InvariantsUniversality.TypicalConstantSelection

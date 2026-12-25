import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Filter Topology TopologicalSpace Order
noncomputable section

/-- The dense-open section test used for each finite substitution of old
payloads into fresh slots. -/
theorem eventually_denseOpen_sections {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {O : Set (X × Y)}
    (ho : IsOpen O) (hd : Dense O) :
    ∀ᶠ x : X in residual X, IsOpen {y : Y | (x,y) ∈ O} ∧ Dense {y : Y | (x,y) ∈ O} := by
  let K := {V : Set Y // V ∈ countableBasis Y ∧ V.Nonempty}
  have : Countable K := ((countable_countableBasis Y).mono
    (show {V : Set Y | V ∈ countableBasis Y ∧ V.Nonempty} ⊆ countableBasis Y
      from fun _ hV => hV.1)).to_subtype
  let Q (V : K) : Set X := Prod.fst '' (O ∩ (univ ×ˢ V.1))
  have hQ (V : K) : IsOpen (Q V) :=
    isOpenMap_fst _ (ho.inter (isOpen_univ.prod ((isBasis_countableBasis Y).isOpen V.2.1)))
  have hD (V : K) : Dense (Q V) := by
    apply dense_iff_inter_open.2
    intro U hu hU
    obtain ⟨⟨x,y⟩, hUV, hO⟩ := hd.inter_open_nonempty (U ×ˢ V.1)
      (hu.prod ((isBasis_countableBasis Y).isOpen V.2.1)) (hU.prod V.2.2)
    exact ⟨x,hUV.1,⟨(x,y), ⟨hO, mem_univ x,hUV.2⟩, rfl⟩⟩
  have hg : ∀ᶠ x in residual X, ∀ V, x ∈ Q V :=
    eventually_countable_forall.2 fun V => residual_of_dense_open (hQ V) (hD V)
  refine hg.mono fun x hx => ⟨ho.preimage (continuous_const.prodMk continuous_id), ?_⟩
  refine (isBasis_countableBasis Y).dense_iff.2 ?_
  intro V hV hN
  obtain ⟨⟨xx,y⟩,⟨hO,_,hy⟩, he⟩ := hx ⟨V,hV,hN⟩
  change xx = x at he
  exact ⟨y,hy,he ▸ hO⟩

theorem eventually_comeager_sections {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace (X × Y)]
    {O : Set (X × Y)} (hO : O ∈ residual (X × Y)) :
    ∀ᶠ x : X in residual X, {y : Y | (x,y) ∈ O} ∈ residual Y := by
  obtain ⟨G, hGO, hG, hD⟩ := mem_residual.mp hO
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hUD n : Dense (U n) := hD.mono (iInter_subset U n)
  have h : ∀ᶠ x in residual X, ∀ n,
      IsOpen {y : Y | (x,y) ∈ U n} ∧ Dense {y : Y | (x,y) ∈ U n} :=
    eventually_countable_forall.2 fun n => eventually_denseOpen_sections (hU n) (hUD n)
  refine h.mono fun x hx => Filter.mem_of_superset ?_ (fun _ hy => hGO hy)
  have hE : {y : Y | (x,y) ∈ ⋂ n, U n} = ⋂ n, {y : Y | (x,y) ∈ U n} := by
    ext y; simp
  change {y : Y | (x,y) ∈ ⋂ n, U n} ∈ residual Y
  rw [hE]
  exact countable_iInter_mem.mpr fun n => residual_of_dense_open (hx n).1 (hx n).2

end
end InvariantsUniversality.Chapter4.Interval1873Gregory

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.Interval1873Gregory
open scoped Classical Topology

/-- Converse Kuratowski–Ulam for Baire predicates, paired with the
checked forward section theorem from the actual prefix library. -/
theorem comeager_of_comeager_sections {X W : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace W] [BaireSpace W]
    [SecondCountableTopology W] [BaireSpace (X×W)]
    {A : Set (X×W)} (hA : BaireMeasurableSet A)
    (hSec : ∀ᵇ x : X, ∀ᵇ w : W, (x,w)∈A) : A∈residual (X×W) := by
  obtain ⟨O,ho,he⟩ := hA.residualEq_isOpen
  have hh := Filter.eventuallyEqSet_iff.mp he
  have hPair := eventually_comeager_sections hh
  have hO : Dense O := by
    apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨⟨x,w⟩,hx⟩ := hn
    obtain ⟨U,T,hU,hT,hxU,hwT,hsub⟩ := isOpen_prod_iff.mp hv x w hx
    obtain ⟨a,ha,hGood⟩ := (dense_of_mem_residual (hSec.and hPair)).inter_open_nonempty U hU ⟨x,hxU⟩
    obtain ⟨b,hb,hB⟩ := (dense_of_mem_residual (hGood.1.and hGood.2)).inter_open_nonempty T hT ⟨w,hwT⟩
    exact ⟨(a,b),hsub ⟨ha,hb⟩,hB.2.mp hB.1⟩
  filter_upwards [residual_of_dense_open ho hO,hh] with x hx hx'
  exact hx'.mpr hx

end InvariantsUniversality.Chapter4.CategoryNames
#print axioms InvariantsUniversality.Chapter4.CategoryNames.comeager_of_comeager_sections

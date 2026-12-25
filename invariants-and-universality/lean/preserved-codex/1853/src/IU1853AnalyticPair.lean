import IU1853PrintedPolar

open Set Function MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

variable {N : Type*}

def gapSide (I : PrintedIdeal N) (i : Bool) : PrintedIdeal N :=
  if i then polar I else I

/-- The disjoint-pair parametrization in the binary case of Multiple gaps. -/
structure PairReader (I : PrintedIdeal N) where
  bits : Bool → BaireCode → N → Bool
  cont : ∀ i, Continuous (bits i)
  member : ∀ i z, bitSubset (bits i z) ∈ (gapSide I i).carrier
  apart : ∀ z, Disjoint (bitSubset (bits false z)) (bitSubset (bits true z))
  onto : ∀ A ∈ I.carrier, ∀ B ∈ (polar I).carrier, Disjoint A B →
    ∃ z, bitSubset (bits false z) = A ∧ bitSubset (bits true z) = B

theorem analytic_ideal_parametrization (J : PrintedIdeal N)
    (hJ : AnalyticSet (analyticIdealCodes J)) :
    ∃ f : BaireCode → N → Bool, Continuous f ∧
      (∀ z, bitSubset (f z) ∈ J.carrier) ∧
      ∀ A ∈ J.carrier, ∃ z, bitSubset (f z) = A := by
  classical
  have hne : (analyticIdealCodes J).Nonempty := by
    refine ⟨fun _ => false,?_⟩
    change bitSubset (fun _ : N => false) ∈ J.carrier
    have hz : bitSubset (fun _ : N => false) = ∅ := by ext i; simp [bitSubset]
    rw [hz]
    exact J.finite_mem finite_empty
  rw [AnalyticSet] at hJ
  obtain ⟨f,hc,hr⟩ := hJ.resolve_left hne.ne_empty
  refine ⟨f,hc,fun z => hr.subset (mem_range_self z),?_⟩
  intro A hA
  let a (x : N) := decide (x ∈ A)
  have ha : bitSubset a = A := by ext i; simp [bitSubset,a]
  have hm : a ∈ analyticIdealCodes J := by
    change bitSubset a ∈ J.carrier
    rwa [ha]
  obtain ⟨z,hz⟩ := hr.symm.subset hm
  exact ⟨z,by rw [hz,ha]⟩

theorem pairReader_of_analytic (I : PrintedIdeal N)
    (h₀ : AnalyticSet (analyticIdealCodes I))
    (h₁ : AnalyticSet (analyticIdealCodes (polar I))) : Nonempty (PairReader I) := by
  obtain ⟨f,hf,mf,of₀⟩ := analytic_ideal_parametrization I h₀
  obtain ⟨g,hg,mg,of₁⟩ := analytic_ideal_parametrization (polar I) h₁
  let D : Set (BaireCode × BaireCode) :=
    {p | Disjoint (bitSubset (f p.1)) (bitSubset (g p.2))}
  have hd : IsClosed D := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.2
    intro p hp
    have hex : ∃ k, f p.1 k = true ∧ g p.2 k = true := by
      by_contra h
      exact hp (Set.disjoint_left.2 fun k hk hk' => h ⟨k,hk,hk'⟩)
    obtain ⟨k,hk,hk'⟩ := hex
    have hcf : Continuous (fun x : BaireCode × BaireCode => f x.1 k) :=
      (continuous_apply k).comp (hf.comp continuous_fst)
    have hcg : Continuous (fun x : BaireCode × BaireCode => g x.2 k) :=
      (continuous_apply k).comp (hg.comp continuous_snd)
    have U := isOpen_discrete ({true} : Set Bool)
    refine Filter.mem_of_superset (((U.preimage hcf).inter
      (U.preimage hcg)).mem_nhds (show p ∈ _ from ⟨hk,hk'⟩)) ?_
    intro q hq hdq
    exact Set.disjoint_left.1 hdq hq.1 hq.2
  obtain ⟨x,hx⟩ := of₀ ∅ (I.finite_mem finite_empty)
  obtain ⟨y,hy⟩ := of₁ ∅ ((polar I).finite_mem finite_empty)
  let _ : Nonempty D := ⟨⟨(x,y),show Disjoint (bitSubset (f x)) (bitSubset (g y)) by
    simp [hx,hy]⟩⟩
  let _ : PolishSpace (BaireCode × BaireCode) := by constructor
  let _ : PolishSpace D := hd.polishSpace
  obtain ⟨v,hv,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective D
  let b : Bool → BaireCode → N → Bool := fun i z =>
    if i then g (v z).val.2 else f (v z).val.1
  refine ⟨⟨b,?_,?_,fun z => (v z).property,?_⟩⟩
  · intro i
    cases i
    · exact hf.comp (continuous_subtype_val.comp hv).fst
    · exact hg.comp (continuous_subtype_val.comp hv).snd
  · intro i z
    cases i
    · exact mf _
    · exact mg _
  · intro A ha B hb hab
    obtain ⟨a,ea⟩ := of₀ A ha
    obtain ⟨c,ec⟩ := of₁ B hb
    have hac : (a,c) ∈ D := by
      change Disjoint (bitSubset (f a)) (bitSubset (g c))
      rwa [ea,ec]
    obtain ⟨z,hz⟩ := hs ⟨(a,c),hac⟩
    refine ⟨z,?_⟩
    simp [b,hz,ea,ec]

#print axioms analytic_ideal_parametrization
#print axioms pairReader_of_analytic

end InvariantsUniversality.Return.CountableSeparation

import IU743NativeLaws

/-! The extension step of the recursive construction in prime.tex.
The rank of the whole input relation is taken in one Polish
presentation and enlarged to at least the successor of the stage. -/

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

noncomputable section

structure PrimeStageData where
  I : BitIdeal ℕ
  J : BitIdeal ℕ
  rank : CountableRank
  ip : I.Proper
  jp : J.Proper
  ifin : I.ContainsFinite
  jfin : J.ContainsFinite
  ib : I.Borel
  jb : J.Borel
  outer : ∀ T : BitIdeal ℕ, T.Proper → I.sets ⊆ T.sets → ¬ PrimePi rank.val T.codes

namespace PrimeStageData

variable (s : PrimeStageData)

abbrev ideal := primeCompose s.I s.J

abbrev control := primeControlRelation s.I s.J

theorem borel : s.ideal.Borel := primeCompose_borel s.ib s.jb

theorem proper : s.ideal.Proper := primeCompose_proper s.ip s.jp

def extendsAt {X : Type*} [MeasurableSpace X] (a : CountableRank) (B : X → X → Prop) : Prop :=
  (nextCountableRank a).val ≤ s.rank.val ∧
  (∃ t : TopologicalSpace X, letI := t
    PolishSpace X ∧ BorelSpace X ∧ PrimePi s.rank.val {p : X × X | B p.1 p.2}) ∧
  ∃ f : X → Cantor, Measurable f ∧ ∀ x y, B x y ↔ s.ideal.Rel (f x) (f y)

/-- The rank of the actual input, proper inner ideal, outer obstruction
and bit replication are obtained together. -/
theorem exists_extension {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (a : CountableRank) (B : X → X → Prop) (mB : MeasurableSet {p : X × X | B p.1 p.2})
    (eB : Equivalence B) : ∃ s : PrimeStageData, s.extendsAt a B := by
  let t := upgradeStandardBorel X
  obtain ⟨b,hb,hc,hPi⟩ := PrimePi.allBorel mB
  let r : CountableRank := ⟨max b (nextCountableRank a).val,max_lt hc (nextCountableRank a).property⟩
  obtain ⟨I,ip,ifin,ib,outer⟩ := outer_ideal_at_every_countable_rank r.val
    (hb.trans (le_max_left _ _)) r.property
  obtain ⟨J,g,jp,jfin,jb,mg,hg⟩ :=
    standard_borel_equivalence_reduces_to_proper_ideal B mB eB.refl
      (fun _ _ => eB.symm) (fun _ _ _ => eB.trans)
  let s : PrimeStageData := ⟨I,J,r,ip,jp,ifin,jfin,ib,jb,outer⟩
  refine ⟨s,le_max_right _ _,⟨inferInstance,inferInstance,inferInstance,
    hPi.mono (le_max_left _ _)⟩,replicateInner ∘ g,continuous_replicateInner.measurable.comp mg,?_⟩
  intro x y
  exact (hg x y).symm.trans (primeCompose_replicate_rel (J := J) ip (g x) (g y)).symm

/-- A reduction back to the chosen rank would collapse a whole copy. -/
theorem no_reduction_at_stage_rank {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {R : X → X → Prop} (eq : Equivalence R)
    (hr : PrimePi s.rank.val {p : X × X | R p.1 p.2}) :
    ¬ ∃ f : Cantor → X, Measurable f ∧ ∀ x y, s.ideal.Rel x y ↔ R (f x) (f y) := by
  rintro ⟨f,mf,hf⟩
  obtain ⟨u,hu⟩ := primeCompose_category_constancy (F := R) (J := s.J) hr eq mf s.outer
    (fun x y h => (hf x y).mp h)
  let S := {x | R (f x) u}
  have ms : MeasurableSet S := hr.measurableSet.preimage (mf.prodMk measurable_const)
  have hlarge : ¬ IsMeagre S := by
    intro h
    have hh : Sᶜ ∈ residual Cantor := h
    obtain ⟨z,hz,hn⟩ := (dense_of_mem_residual (inter_mem (show S ∈ residual Cantor from hu) hh)).nonempty
    exact hn hz
  obtain ⟨e,_,_,he,_,hrel⟩ := primeCompose_has_actual_column_copy s.I s.J ms (.inl hlarge)
  have all (x y : Cantor) : s.ideal.Rel x y :=
    (hrel x y).mp ((hf _ _).mpr (eq.trans (he ⟨x,rfl⟩) (eq.symm (he ⟨y,rfl⟩))))
  have h : bitsDiff (fun _ : ℕ => false) (fun _ => true) ∈ s.ideal.sets :=
    all (fun _ => false) (fun _ => true)
  apply s.proper
  simpa [bitsDiff] using h

end PrimeStageData
end

#print axioms PrimeStageData.borel
#print axioms PrimeStageData.proper
#print axioms PrimeStageData.exists_extension
#print axioms PrimeStageData.no_reduction_at_stage_rank
end InvariantsUniversality.PrimeExtension

import IUGregoryNativeBootstrapLowerAndTypedSuccessor
import IUGregoryAnalyticCommitmentSentence

open Set Function
open scoped Classical

universe v w z
namespace InvariantsUniversality.GregoryFragment

/-- Physical parser names need not be syntactically the external
literal countable conjunction: same-tape closed truth is enough. -/
def NamedClosedTruth (P : SubformulaFragment) (sigma : Formula 0) : Prop :=
  ∃ p∈P.formulas 0, ∀ (X : Type) (R : RelationTape X),
    p.realize R Fin.elim0 ↔ sigma.realize R Fin.elim0

namespace FragmentModelOn

/-- Relocate the initial suite model on a countable carrier by an
actual carrier equivalence, preserving the *complete* sentence bank. -/
theorem initial_countable_copy {X : Type} [Countable X] {P : SubformulaFragment}
    {W : Type v} {J : W→Type w} {K : W→Type z} {a : W→ℕ}
    {Q : ∀ i,UniformSaturationTest P (a i) (J i) (K i)}
    (R : RelationTape X) (hSat : ∀ i,(Q i).holds R) :
    ∃ M : FragmentModelOn (Set ℕ) P,
      M ∈ SaturatedModels (fun p=>p.realize R Fin.elim0) a Q := by
  obtain ⟨u⟩ := countable_iff_nonempty_embedding.mp (inferInstance : Countable X)
  let sing : ℕ↪Set ℕ := ⟨fun n=>{n},by
    intro x y h
    have hx : x∈({x} : Set ℕ) := by simp
    change ({x} : Set ℕ)={y} at h
    rw [h] at hx
    exact Set.mem_singleton_iff.mp hx⟩
  let j := u.trans sing
  let e : X ≃ range j := Equiv.ofInjective j j.injective
  let M : FragmentModelOn (Set ℕ) P := ⟨range j,fun k l t=>R k l (e.symm∘t)⟩
  have read (k l : ℕ) (t : Fin k→X) : R k l t ↔ M.tape k l (e∘t) := by
    have eq : e.symm∘(e∘t)=t := by
      funext i
      exact e.symm_apply_apply (t i)
    change R k l t ↔ R k l (e.symm∘(e∘t))
    rw [eq]
  refine ⟨M,?_,fun i=>(Q i).holds_of_lawful_equiv R M.tape e read (hSat i)⟩
  intro p _
  have eq : e∘(Fin.elim0 : Fin 0→X)=(Fin.elim0 : Fin 0→M.domain) := Subsingleton.elim _ _
  rw [←eq]
  exact (p.realize_iff_of_surjective R M.tape e e.surjective
    (fun x y=>⟨congrArg e,fun h=>e.injective h⟩) read Fin.elim0).symm

end FragmentModelOn

namespace LocalFinitePairOperations

/-- The original actual proper pair, plus actual same-carrier local
finite-language operations, produces an uncountable original tape
model. The seed of the fixed ambient Zorn class is the saturated
lower *decoded* bootstrap, not the given nonsaturated original. -/
theorem uncountable_literal_of_proper_pair
    {X : Type} [Countable X] [Infinite X] {Y : Type} [Countable Y] [Infinite Y]
    {P : SubformulaFragment} {W : Type v} {J : W→Type w} {K : W→Type z} {a : W→ℕ}
    {Q : ∀ i,UniformSaturationTest P (a i) (J i) (K i)} {Legal : Set (Formula 0)→Prop}
    (O : LocalFinitePairOperations P a Q Legal)
    (ex : ∀ i,(Q i).ExactRead.{0}) (sub : ∀ i j,(Q i).types j⊆P.formulas (a i+1))
    (atoms : ∀ k l,(Formula.relation (n:=k) (k:=k) l id)∈P.formulas k)
    (R : RelationTape X) (S : RelationTape Y) (f : X→Y) (hf : Injective f) (hn : ¬Surjective f)
    (elem : ∀ n (p : Formula n),p∈P.formulas n → ∀ t,p.realize R t ↔ p.realize S (f∘t))
    (sigma : Formula 0) (hSigma : sigma.realize R Fin.elim0)
    (namedSigma : NamedClosedTruth P sigma) (namedInf : NamedClosedTruth P infiniteDomainSentence)
    (legalPair : Legal (typedFiniteExpansionPairTheory P))
    (legalBoot : Legal (bootstrapTypedPairTheory P sigma))
    (pureBase : RelationTape X) (satPure : ∀ i,(Q i).holds pureBase) :
    ∃ (Z : Type) (T : RelationTape Z),¬Countable Z ∧ sigma.realize T Fin.elim0 := by
  obtain ⟨C,g,hGiven⟩ := finitePairSeed_exists P R S f hf hn elem
  obtain ⟨I,V,sat0⟩ := O.bootstrap_lower R C (fun x y=>g x=y) sigma pureBase hGiven hSigma legalBoot satPure
  let R0 := finitePairBaseReduct X V.outer.interpret
  let target (p : Formula 0) := p.realize R0 Fin.elim0
  have hNativePair : theoryRealizes (finiteExpansionPairTheory P)
      (V.inner.expand (R0.addEdge V.edge)) Fin.elim0 :=
    (finiteExpansionPairTheory_exact P R0 V.inner V.edge).mpr
      ⟨V.old,V.injectiveOld,V.properOld,V.graph,V.elementary⟩
  have hTypedPair := typedFiniteExpansionPairTheory_canonical P R0 V.inner V.edge hNativePair
  have unc : ¬Countable (Set ℕ) := by
    intro h
    obtain ⟨e⟩ := countable_iff_nonempty_embedding.mp h
    exact Function.cantor_injective e e.injective
  obtain ⟨M0,hM0⟩ := FragmentModelOn.initial_countable_copy (Q:=Q) R0 sat0
  obtain ⟨pi,hpi,readInf⟩ := namedInf
  obtain ⟨ps,hps,readSigma⟩ := namedSigma
  have hInf0 : infiniteDomainSentence.realize R0 Fin.elim0 :=
    (infiniteDomainSentence_exact R0).mpr (inferInstance : Infinite X)
  have hStep (M : FragmentModelOn (Set ℕ) P)
      (hM : M∈FragmentModelOn.SaturatedModels target a Q) (hCount : M.domain.Countable) :
      ∃ N∈FragmentModelOn.SaturatedModels target a Q,M≤N ∧ M.domain≠N.domain := by
    have hI : Infinite M.domain := (infiniteDomainSentence_exact M.tape).mp
      ((readInf _ M.tape).mp ((hM.1 pi hpi).mpr ((readInf _ R0).mpr hInf0)))
    let : Infinite M.domain := hI
    let : Countable M.domain := hCount.to_subtype
    have ok : AcceptableCommitment P finitePairBaseReduct M.tape
        (typedFiniteExpansionPairTheory P) Fin.elim0 := by
      apply seed_transfer_of_same_fragment_sentences P finitePairBaseReduct _ _ _ hTypedPair
      rw [finitePairBaseReduct_exact]
      exact fun p hp=>(hM.1 p hp).symm
    obtain ⟨T,j,hj,hProper,hElem,hT⟩ := O.typed_successor M.tape legalPair hM.2 ok
    exact FragmentModelOn.relocate_saturated_countable_successor unc M hM hCount T j hj hProper
      (fun k l t=>hElem k (.relation (k:=k) l id) (atoms k l) t) hElem hT
  obtain ⟨M,hM,_,hUnc⟩ := FragmentModelOn.uncountable_member_of_countable_extension ex sub M0 hM0 hStep
  refine ⟨M.domain,M.tape,fun hc=>hUnc hc.to_set,?_⟩
  exact (readSigma _ M.tape).mp ((hM.1 ps hps).mpr ((readSigma _ R0).mpr V.lowerTruth))

end LocalFinitePairOperations
end InvariantsUniversality.GregoryFragment

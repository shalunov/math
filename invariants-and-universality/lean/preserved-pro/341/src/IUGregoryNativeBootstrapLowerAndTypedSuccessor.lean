import IUGregoryBootstrapPairReadStock
import IUGregoryRelocateCountableSuccessor

open Set Function
open scoped Classical

universe v w z
namespace InvariantsUniversality.GregoryFragment

/-- The Zorn spine needs just one suite: the actual native instantiation
will index it by represented marked tests. These are the three local
operations proved by the fair expansion and exact two decoder transports.
No proper-successor statement is a field. -/
structure LocalFinitePairOperations (P : SubformulaFragment)
    {W : Type v} {J : W→Type w} {K : W→Type z} (a : W→ℕ)
    (Q : ∀ i,UniformSaturationTest P (a i) (J i) (K i))
    (Legal : Set (Formula 0)→Prop) where
  fair : ∀ {D : Type} [Countable D] [Nonempty D] (R : RelationTape D)
    (Γ : Set (Formula 0)), Legal Γ →
    (∀ i,(Q i).holds R) → AcceptableCommitment P finitePairBaseReduct R Γ Fin.elim0 →
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧ theoryRealizes Γ I Fin.elim0 ∧
      ∀ i,(Q i).holds I
  upper : ∀ {D : Type} (C : FiniteTapeCodec D) (background : RelationTape D),
    (∀ i,(Q i).holds (C.expand background)) → ∀ i,(Q i).holds C.interpret
  lower : ∀ {D : Type} (I : RelationTape D),
    (∀ i,(Q i).holds I) → ∀ i,(Q i).holds (finitePairBaseReduct D I)

namespace LocalFinitePairOperations

variable {P : SubformulaFragment} {W : Type v} {J : W→Type w} {K : W→Type z}
  {a : W→ℕ} {Q : ∀ i, UniformSaturationTest P (a i) (J i) (K i)}
  {Legal : Set (Formula 0)→Prop}
  (O : LocalFinitePairOperations P a Q Legal)
include O

/-- Build the saturated lower tape and its *actual* proper pair by
decoding the literal witnessed sigma in the outer finite language. -/
theorem bootstrap_lower {D : Type} [Countable D] [Infinite D]
    (R : RelationTape D) (C : FiniteTapeCodec D) (E : D→D→Prop)
    (sigma : Formula 0) (pureBase : RelationTape D)
    (hPair : theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0)
    (hSigma : sigma.realize R Fin.elim0) (hLegal : Legal (bootstrapTypedPairTheory P sigma))
    (hPure : ∀ i,(Q i).holds pureBase) :
    ∃ (I : RelationTape D) (V : BootstrapPairRead P sigma pureBase I),
      ∀ i,(Q i).holds (finitePairBaseReduct D V.outer.interpret) := by
  obtain ⟨C',E',hC'⟩ := bootstrapTypedPairTheory_exists P sigma R C E pureBase hPair hSigma
  have ok : AcceptableCommitment P finitePairBaseReduct pureBase (bootstrapTypedPairTheory P sigma)
      Fin.elim0 := by
    apply seed_transfer_of_same_fragment_sentences P finitePairBaseReduct _ _ _ hC'
    rw [finitePairBaseReduct_exact]
    exact fun _ _=>Iff.rfl
  obtain ⟨I,hI,hT,hSat⟩ := O.fair pureBase _ hLegal hPure ok
  obtain ⟨V⟩ := bootstrapTypedPairTheory_read P sigma pureBase I hI hT
  refine ⟨I,V,O.lower V.outer.interpret (O.upper V.outer (pureBase.addEdge V.spareEdge) ?_)⟩
  rw [V.rawOuter]
  exact hSat

/-- Read the typed expansion at a countable approximant. The
proper elementary injection comes from the actual graph clauses;
upper saturation comes from the same physical tape, not a new model. -/
theorem typed_successor {D : Type} [Countable D] [Nonempty D]
    (R : RelationTape D) (hLegal : Legal (typedFiniteExpansionPairTheory P))
    (hSat : ∀ i,(Q i).holds R)
    (ok : AcceptableCommitment P finitePairBaseReduct R (typedFiniteExpansionPairTheory P)
      Fin.elim0) :
    ∃ (S : RelationTape D) (f : D→D),Injective f ∧ ¬Surjective f ∧
      (∀ n (p : Formula n),p∈P.formulas n → ∀ t,p.realize R t ↔ p.realize S (f∘t)) ∧
      ∀ i,(Q i).holds S := by
  obtain ⟨I,hBase,hI,hAll⟩ := O.fair R _ hLegal hSat ok
  obtain ⟨C,E,hRaw,hPair⟩ := typedFiniteExpansionPairTheory_recovers P R I hBase hI
  obtain ⟨f,hf,hNot,_,hElem⟩ := (finiteExpansionPairTheory_exact P R C E).mp hPair
  refine ⟨C.interpret,f,hf,hNot,hElem,O.upper C (R.addEdge E) ?_⟩
  rw [hRaw]
  exact hAll

end LocalFinitePairOperations
end InvariantsUniversality.GregoryFragment

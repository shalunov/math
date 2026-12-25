import IUGregoryWitnessedPairBootstrapStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The pure-equality bootstrap's outer tape also obeys literal
reserved arities, so the output can be read as an actual finite
expansion without changing any asked saturation test. -/
def bootstrapTypedPairTheory (P : SubformulaFragment) (sigma : Formula 0) : Set (Formula 0) :=
  bootstrapFinitePairTheory P sigma ∪ finitePairArityTheory

theorem bootstrapTypedPairTheory_exists {D : Type u} [Countable D] [Infinite D]
    (P : SubformulaFragment) (sigma : Formula 0) (R : RelationTape D)
    (C : FiniteTapeCodec D) (E : D→D→Prop) (pureBase : RelationTape D)
    (h : theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0)
    (hSigma : sigma.realize R Fin.elim0) :
    ∃ (outer : FiniteTapeCodec D) (extraGraph : D→D→Prop),
      theoryRealizes (bootstrapTypedPairTheory P sigma) (outer.expand (pureBase.addEdge extraGraph)) Fin.elim0 := by
  let emptyEdge : D→D→Prop := fun _ _=>False
  obtain ⟨out,ho⟩ := bootstrapFinitePairTheory_exists P sigma R C E (pureBase.addEdge emptyEdge) h hSigma
  exact ⟨out,emptyEdge,fun p hp=>hp.elim (ho p) (finitePairArityTheory_canonical pureBase out emptyEdge p)⟩

/-- Exact outer and inner finite-language reads of the same raw tape.
In particular the proper pair on D satisfies the original sentence on
its new lower model, without requiring that model be the original
possibly nonsaturated seed. -/
structure BootstrapPairRead {D : Type u} (P : SubformulaFragment) (sigma : Formula 0)
    (pureBase I : RelationTape D) where
  outer : FiniteTapeCodec D
  spareEdge : D→D→Prop
  rawOuter : outer.expand (pureBase.addEdge spareEdge)=I
  inner : FiniteTapeCodec D
  edge : D→D→Prop
  rawInner : inner.expand ((finitePairBaseReduct D outer.interpret).addEdge edge)=outer.interpret
  lowerTruth : sigma.realize (finitePairBaseReduct D outer.interpret) Fin.elim0
  old : D→D
  injectiveOld : Injective old
  properOld : ¬Surjective old
  graph : ∀ a b, edge a b ↔ old a=b
  elementary : ∀ n (p : Formula n),p∈P.formulas n → ∀ t,
    p.realize (finitePairBaseReduct D outer.interpret) t ↔ p.realize inner.interpret (old∘t)

theorem bootstrapTypedPairTheory_read {D : Type u} (P : SubformulaFragment) (sigma : Formula 0)
    (pureBase I : RelationTape D) (hBase : finitePairBaseReduct D I=pureBase)
    (h : theoryRealizes (bootstrapTypedPairTheory P sigma) I Fin.elim0) :
    Nonempty (BootstrapPairRead P sigma pureBase I) := by
  have hArity : theoryRealizes finitePairArityTheory I Fin.elim0 := fun p hp=>h p (Or.inr hp)
  let outer := I.finitePairReadCodec
  let spare := I.finitePairReadEdge
  have ho : outer.expand (pureBase.addEdge spare)=I :=
    RelationTape.finitePair_expand_eq pureBase I hBase hArity
  have hh : theoryRealizes (bootstrapFinitePairTheory P sigma) I Fin.elim0 := fun p hp=>h p (Or.inl hp)
  have hW := (bootstrapFinitePairTheory_exact P sigma outer (pureBase.addEdge spare)).mp (ho.symm ▸ hh)
  obtain ⟨C,E,hC,hs,hT⟩ := witnessedFinitePairTheory_recovers P sigma outer.interpret hW
  have hT' : theoryRealizes (finiteExpansionPairTheory P)
      (C.expand ((finitePairBaseReduct D outer.interpret).addEdge E)) Fin.elim0 :=
    hC.symm ▸ hT
  obtain ⟨e,he,hN,hGraph,hElem⟩ := (finiteExpansionPairTheory_exact P _ C E).mp hT'
  exact ⟨⟨outer,spare,ho,C,E,hC,hs,e,he,hN,hGraph,hElem⟩⟩

namespace BootstrapPairRead

/-- The literal shifted formula under flat same-sorted lower semantics
is what the doubled finite bootstrap interpreter evaluates. -/
theorem realize_lower {D : Type u} {P : SubformulaFragment} {sigma : Formula 0}
    {pureBase I : RelationTape D} (V : BootstrapPairRead P sigma pureBase I)
    {n : ℕ} (p : Formula n) (t : Fin n→D) :
    ((p.changeTape (·+5)).interpretFiniteTape).realize I t ↔
      p.realize (finitePairBaseReduct D V.outer.interpret) t := by
  have h := ((p.changeTape (·+5)).realize_interpretFiniteTape V.outer (pureBase.addEdge V.spareEdge) t).trans
    (Formula.realize_changeTape _ _ (·+5) (fun _ _ _=>Iff.rfl) p t)
  have e := congrArg (fun S : RelationTape D => ((p.changeTape (·+5)).interpretFiniteTape).realize S t)
    V.rawOuter
  exact ⟨fun hI=>h.mp (Eq.mp e.symm hI),fun hR=>Eq.mp e (h.mpr hR)⟩

/-- The upper formula needs two actual codec reads, on the same tuples. -/
theorem realize_upper {D : Type u} {P : SubformulaFragment} {sigma : Formula 0}
    {pureBase I : RelationTape D} (V : BootstrapPairRead P sigma pureBase I)
    {n : ℕ} (p : Formula n) (t : Fin n→D) :
    (p.interpretFiniteTape.interpretFiniteTape).realize I t ↔ p.realize V.inner.interpret t := by
  have hInner : p.interpretFiniteTape.realize V.outer.interpret t ↔ p.realize V.inner.interpret t :=
    V.rawInner ▸ (p.realize_interpretFiniteTape V.inner
      ((finitePairBaseReduct D V.outer.interpret).addEdge V.edge) t)
  have h := ((p.interpretFiniteTape).realize_interpretFiniteTape V.outer (pureBase.addEdge V.spareEdge) t).trans hInner
  have e := congrArg (fun S : RelationTape D=>p.interpretFiniteTape.interpretFiniteTape.realize S t) V.rawOuter
  exact ⟨fun hI=>h.mp (Eq.mp e.symm hI),fun hR=>Eq.mp e (h.mpr hR)⟩

end BootstrapPairRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.bootstrapTypedPairTheory_exists
#print axioms InvariantsUniversality.GregoryFragment.bootstrapTypedPairTheory_read
#print axioms InvariantsUniversality.GregoryFragment.BootstrapPairRead.realize_lower
#print axioms InvariantsUniversality.GregoryFragment.BootstrapPairRead.realize_upper

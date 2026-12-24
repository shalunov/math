import IUEndUniversalTerminalCases

open Set Function Ordinal Order MeasureTheory Topology Cardinal
open scoped Classical Topology ENNReal Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v g

theorem endUniversal_threshold_proper_criterion {a : Ordinal.{u}}
    (L : LadderSystem.{u}) {Z : Type g} [MeasurableSpace Z] {J : Type v}
    (F : Setoid Z) (U : Set J) (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a)
    (ε : J→unitInterval) (proper : Chapter1.cut j U<a) :
    EndUniversalThresholdCriterion (a:=a) L F U j ε ↔
      Chapter1.Reduces F.r (FS L (a-Chapter1.cut j U)).rel := by
  refine ⟨And.left,fun h=>⟨h,?_,?_⟩⟩
  · intro m eq
    have low : Chapter1.cut j (EndUniversalBelowCap U ε (m+1))≤Chapter1.cut j U :=
      (Chapter1.cut_le_iff hj _).2 (fun i hi=>(Chapter1.cut_le_iff hj U).1 le_rfl i hi.1)
    exact (proper.not_ge (eq ▸ low)).elim
  · rintro ⟨i,hi,eq⟩
    exact (proper.not_ge (eq ▸ (Chapter1.cut_le_iff hj U).1 le_rfl i hi)).elim

theorem endUniversal_threshold_terminal_least_cap_criterion {a : Ordinal.{u}}
    (L : LadderSystem.{u}) {Z : Type g} [MeasurableSpace Z] {J : Type v}
    (F : Setoid Z) (mF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (U : Set J) (j : J→Ordinal.{u}) (ε : J→unitInterval) (endCut : Chapter1.cut j U=a)
    (M : ℕ) (cofinal : Chapter1.cut j (EndUniversalBelowCap U ε (M+1))=a)
    (least : ∀ N,Chapter1.cut j (EndUniversalBelowCap U ε (N+1))=a → M≤N) :
    EndUniversalThresholdCriterion (a:=a) L F U j ε ↔ Nonempty (Quotient F ↪ Fin M) := by
  constructor
  · intro h
    exact endUniversal_exists_fin_of_no_next M (h.2.1 M cofinal)
  · rintro ⟨emb⟩
    obtain ⟨f,mf,rf⟩ := endUniversal_quotientBorelCode F mF emb
    refine ⟨?_,?_,fun _=>emb.injective.countable⟩
    · rw [endCut,Ordinal.sub_self,fs_zero]
      let g (z : Z) := endUniversal_numberAtom (f z).val
      refine ⟨g,(measurable_of_countable (fun n : Fin M=>endUniversal_numberAtom n.val)).comp mf,?_⟩
      intro x y
      exact (rf x y).trans ⟨fun h=>congrArg (fun z : Fin M=>endUniversal_numberAtom z.val) h,
        fun h=>Fin.ext (endUniversal_numberAtom_injective h)⟩
    · intro N hN
      rintro ⟨i⟩
      have le := least N hN
      let into (n : Fin (M+1)) : Fin (N+1) := ⟨n.val,n.isLt.trans_le (Nat.succ_le_succ le)⟩
      have inj : Injective into := fun x y h=>Fin.ext (congrArg (fun k : Fin (N+1)=>k.val) h)
      have taboo := Fintype.card_le_of_injective (emb∘i∘into) (emb.injective.comp (i.injective.comp inj))
      simp only [Fintype.card_fin, Nat.not_succ_le_self] at taboo

theorem endUniversal_threshold_terminal_no_cap_criterion {a : Ordinal.{u}}
    (L : LadderSystem.{u}) {Z : Type g} [MeasurableSpace Z] {J : Type v}
    (F : Setoid Z) (U : Set J) (j : J→Ordinal.{u}) (ε : J→unitInterval)
    (endCut : Chapter1.cut j U=a)
    (noCofinal : ∀ M,Chapter1.cut j (EndUniversalBelowCap U ε (M+1))≠a) :
    EndUniversalThresholdCriterion (a:=a) L F U j ε ↔
      Chapter1.Reduces F.r Cantor.rel ∧ ((∃ i∈U,j i=a)→ Countable (Quotient F)) := by
  change (Chapter1.Reduces F.r (FS L (a-Chapter1.cut j U)).rel ∧ _) ↔ _
  rw [endCut,Ordinal.sub_self,fs_zero]
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,fun m hm=>(noCofinal m hm).elim,h.2⟩⟩

#print axioms endUniversal_threshold_proper_criterion
#print axioms endUniversal_threshold_terminal_least_cap_criterion
#print axioms endUniversal_threshold_terminal_no_cap_criterion
end
end InvariantsUniversality.Chapter18

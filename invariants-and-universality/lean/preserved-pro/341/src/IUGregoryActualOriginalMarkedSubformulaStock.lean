import IUGregoryActualMarkedSubformulaFragmentStock
import IUGregoryActualOriginalAddressEqualityTape

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Ordinary atomic grammar heads cannot acquire a new dependency
during the original numeral-label read. -/
def Formula.AtomicHead : {n : ℕ} → Formula n → Prop
  | _, .equal _ _ => True
  | _, .relation _ _ => True
  | _, _ => False

theorem Formula.recoverRelation_at_original_symbol (ns : ℕ→ℕ) (inj : Injective ns)
    {n k l : ℕ} (e : Fin k→Fin n) :
    Formula.recoverPhysicalRelation ns (ns (l+1)) e = Formula.relation l e := by
  have h : ∃ j,ns j=ns (l+1) := ⟨l+1,rfl⟩
  have eq : h.choose=l+1 := inj h.choose_spec
  simp only [Formula.recoverPhysicalRelation,dite_eq_left h,eq]

theorem Formula.recoverRelation_at_ground_identity (ns : ℕ→ℕ) (inj : Injective ns)
    {n : ℕ} (e : Fin 2→Fin n) :
    Formula.recoverPhysicalRelation ns (ns 0) e = Formula.equal (e 0) (e 1) := by
  have h : ∃ j,ns j=ns 0 := ⟨0,rfl⟩
  have eq : h.choose=0 := inj h.choose_spec
  simp [Formula.recoverPhysicalRelation,h,eq,Formula.recoverGroundEquality]

namespace RawBank

theorem markedTyped_relation_head
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all n k l : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (allowed : ℕ→ℕ→Prop) (e : Fin k→Fin n)
    (h : Formula.relation l e ∈ (markedTypedSubformulaFragment wf hD allowed).formulas n) :
    allowed k l := by
  obtain ⟨i,hi,ei⟩ := h
  have hc : D.Codes i (Formula.relation l e) := ei ▸ D.formulaOfWF_codes wf n i
  cases hc with
  | relation he => exact hi.2.root he

theorem recovered_marked_relation_atomic
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all n k l : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (inj : Injective ns) (e : Fin k→Fin n)
    (h : Formula.relation l e∈(markedTypedSubformulaFragment wf hD (OriginalNumeralSymbol ns)).formulas n) :
    ((Formula.relation l e).recoverPhysicalAddresses ns).AtomicHead := by
  rcases markedTyped_relation_head wf hD (OriginalNumeralSymbol ns) e h with ⟨old,ho⟩|⟨he,hk⟩
  · subst l
    change (Formula.recoverPhysicalRelation ns (ns (old+1)) e).AtomicHead
    rw [Formula.recoverRelation_at_original_symbol ns inj]
    trivial
  · subst k
    subst l
    change (Formula.recoverPhysicalRelation ns (ns 0) e).AtomicHead
    rw [Formula.recoverRelation_at_ground_identity ns inj]
    trivial

/-- Countably many formulas in the fixed original numeral-coded
language. Unlike the broad physical parser image, this fragment
contains no syntactic atom with an unrecognized raw symbol. -/
noncomputable def originalMarkedSubformulaFragment
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (inj : Injective ns) : SubformulaFragment := by
  let S := markedTypedSubformulaFragment wf hD (OriginalNumeralSymbol ns)
  refine ⟨fun n=>(fun p=>p.recoverPhysicalAddresses ns) '' S.formulas n,
    fun n=>(S.countable n).image _,?_,?_,?_⟩
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      have hh := recovered_marked_relation_atomic wf hD inj e hq
      change (Formula.relation l e).recoverPhysicalAddresses ns = _ at hEq
      rw [hEq] at hh
      exact hh.elim
    | neg q =>
      change (q.recoverPhysicalAddresses ns).neg=p.neg at hEq
      cases hEq
      exact ⟨q,S.of_neg hq,rfl⟩
    | conjunction ps => cases hEq
    | existsOne q => cases hEq
  · intro n ps hp j
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      have hh := recovered_marked_relation_atomic wf hD inj e hq
      change (Formula.relation l e).recoverPhysicalAddresses ns = _ at hEq
      rw [hEq] at hh
      exact hh.elim
    | neg q => cases hEq
    | conjunction qs =>
      change Formula.conjunction (fun j=>(qs j).recoverPhysicalAddresses ns)=Formula.conjunction ps at hEq
      cases hEq
      exact ⟨qs j,S.of_conjunction hq j,rfl⟩
    | existsOne q => cases hEq
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      have hh := recovered_marked_relation_atomic wf hD inj e hq
      change (Formula.relation l e).recoverPhysicalAddresses ns = _ at hEq
      rw [hEq] at hh
      exact hh.elim
    | neg q => cases hEq
    | conjunction ps => cases hEq
    | existsOne q =>
      change (q.recoverPhysicalAddresses ns).existsOne=p.existsOne at hEq
      cases hEq
      exact ⟨q,S.of_exists hq,rfl⟩

theorem originalMarkedSubformulaFragment_elementary
    {X Y : Type u} {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {ω : ℕ} {D : RawBank}
    (wf : WellFounded D.Depends)
    (hD : D.ValidDirectParser E ns (ns 0) (ns 1) (ns 2) (ns 3))
    (hΩ : OmegaStandard E ns ω) (hPair : ExactRawPairing (rawMem E))
    (I : RelationTape X) (J : RelationTape Y) (old : X→Y)
    (agree : ∀ base d x,
      TypedDirectSetCode (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base d x →
      ∀ (t : Fin (base+d)→X) b,
        DirectSetTruth (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base (addressEqualityTape ns I) d x t b ↔
          DirectSetTruth (E:=E) ns (ns 0) (ns 1) (ns 2) (ns 3) base (addressEqualityTape ns J) d x (old∘t) b) :
    ∀ n (p : Formula n), p∈(originalMarkedSubformulaFragment wf hD hΩ.nat_injective).formulas n →
      ∀ t : Fin n→X,p.realize I t ↔ p.realize J (old∘t) := by
  intro n p hp t
  obtain ⟨q,hq,rfl⟩ := hp
  have hOld := typedSubformulaFragment_elementary wf hD hΩ hPair
    (addressEqualityTape ns I) (addressEqualityTape ns J) old agree n q
    (markedTypedSubformulaFragment_subset wf hD (OriginalNumeralSymbol ns) n hq) t
  exact (q.realize_recoverPhysicalAddresses I ns t).trans
    (hOld.trans (q.realize_recoverPhysicalAddresses J ns (old∘t)).symm)

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalMarkedSubformulaFragment
#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalMarkedSubformulaFragment_elementary

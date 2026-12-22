module
public import StrictConstructibleCalculus14
public import StrictRationalFunction14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R J L : Type} [CommRing R] [Algebra ℂ R]

def TupleTest (R J : Type) [CommRing R] [Algebra ℂ R] (P : (R→ₐ[ℂ]ℂ)→(J→ℂ)→Prop) :=
  PlaceConstructible (MvPolynomial J R) (fun ω=>P (restrictPlace ω) (slot ω))

def renameC (k : J→L) : MvPolynomial J R→ₐ[ℂ]MvPolynomial L R := (rename k).restrictScalars ℂ

theorem base_renamed (k:J→L) (ω : MvPolynomial L R→ₐ[ℂ]ℂ) :
    restrictPlace (ω.comp (renameC k))=restrictPlace ω := by
  ext r
  simp [restrictPlace,coeffInc,renameC,algebraMap_eq]

theorem slot_renamed (k:J→L) (ω : MvPolynomial L R→ₐ[ℂ]ℂ) :
    slot (ω.comp (renameC k))=slot ω ∘ k := by
  funext i; simp [slot,renameC]

theorem tuple_eq {a b : MvPolynomial J R→ₐ[ℂ]ℂ} (base : restrictPlace a=restrictPlace b) (slots : slot a=slot b) : a=b :=
  (recover_tuple a).symm.trans (by rw [base,slots,recover_tuple])

theorem TupleTest.rename {P : (R→ₐ[ℂ]ℂ)→(J→ℂ)→Prop} (h : TupleTest R J P) (k : J→L) :
    TupleTest R L (fun τ u=>P τ (u ∘ k)) :=
  (PlaceConstructible.pull h (renameC k)).congr (fun ω=>by rw [base_renamed,slot_renamed])

theorem TupleTest.exists_right [Fintype J] [Fintype L] [Algebra.FiniteType ℂ R] [IsNoetherianRing R]
    {P : (R→ₐ[ℂ]ℂ)→((J⊕L)→ℂ)→Prop} (h : TupleTest R (J⊕L) P) :
    TupleTest R J (fun τ u=>∃v:L→ℂ,P τ (Sum.elim u v)) := by
  apply (PlaceConstructible.image h (renameC (Sum.inl : J→J⊕L))).congr
  intro ω
  constructor
  · rintro ⟨ρ,hit,eq⟩
    refine ⟨slot ρ ∘ Sum.inr,?_⟩
    have base := (base_renamed (Sum.inl : J→J⊕L) ρ).symm.trans (congrArg restrictPlace eq)
    have left := (slot_renamed (Sum.inl : J→J⊕L) ρ).symm.trans (congrArg slot eq)
    have all : Sum.elim (slot ω) (slot ρ ∘ Sum.inr)=slot ρ := by
      funext i; cases i with
      | inl j => exact (congrFun left j).symm
      | inr l => rfl
    rw [all,←base]; exact hit
  · rintro ⟨v,hit⟩
    let ρ:=tuplePlace (restrictPlace ω) (Sum.elim (slot ω) v)
    refine ⟨ρ,by simpa only [ρ,tuple_restrict,tuple_slot] using hit,tuple_eq ?_ ?_⟩
    · simp only [base_renamed,ρ,tuple_restrict]
    · simp only [slot_renamed,ρ,tuple_slot]; rfl

theorem TupleTest.unique_part [Fintype J] [Algebra.FiniteType ℂ R] [IsNoetherianRing R]
    {P : (R→ₐ[ℂ]ℂ)→(J→ℂ)→Prop} (h : TupleTest R J P) :
    TupleTest R J (fun τ c=>P τ c ∧ ∀d,P τ d→d=c) := by
  let Q : (R→ₐ[ℂ]ℂ)→((J⊕J)→ℂ)→Prop := fun τ z=>P τ (z ∘ Sum.inr) ∧ ¬∀j,z (.inr j)=z (.inl j)
  have eqs : TupleTest R (J⊕J) (fun _ z=>∀j,z (.inr j)=z (.inl j)) :=
    all_test (R:=MvPolynomial (J⊕J) R) (fun j ω=>ω (X (.inr j))=ω (X (.inl j))) (fun j=>equal_test (R:=MvPolynomial (J⊕J) R) (X (.inr j)) (X (.inl j)))
  have q : TupleTest R (J⊕J) Q := (h.rename Sum.inr).and (PlaceConstructible.not eqs)
  apply (PlaceConstructible.and h (PlaceConstructible.not (TupleTest.exists_right (J:=J) (L:=J) q))).congr
  intro ω
  simp only [Q,Function.comp_def,Sum.elim_inl,Sum.elim_inr,not_exists,not_and,not_not]
  simp [funext_iff]
end EAC.ResultI.Return14
end

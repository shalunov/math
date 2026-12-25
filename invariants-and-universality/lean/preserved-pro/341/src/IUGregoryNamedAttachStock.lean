import IUGregoryNamedEqualityStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- Keep exactly the same underlying parameters when the new theory
has an actual stronger set of commitments. No fresh witness is
fabricated at a fixed-width decision step. -/
def strengthen (A : State) (Γ : Set (Formula A.width)) (hΓ : A.theory⊆Γ)
    (hLegal : Legal A.width Γ) (hAccept : AcceptableCommitment P red R Γ A.names) : State where
  width := A.width
  names := A.names
  theory := Γ
  legal := hLegal
  acceptable := hAccept
  exactNames := fun X I s h => A.exactNames X I s (fun p hp=>h p (hΓ hp))

theorem strengthen_refines (A : State) (Γ : Set (Formula A.width)) (hΓ : A.theory⊆Γ)
    (hLegal : Legal A.width Γ) (hAccept : AcceptableCommitment P red R Γ A.names) :
    (A.strengthen Γ hΓ hLegal hAccept).Refines A :=
  ⟨id,rfl,fun _ _ _ h p hp=>h p (hΓ hp)⟩

/-- One actual new named point. Old commitments are renamed only
through the original prefix injection, including the exact actual
equality diagram, with no loss at crossing finite widths. -/
def attach (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q ∈ P.formulas (A.width+1)) : State :=
  closeEquality _ _ hAccept hLegal hImp

theorem attach_refines (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q ∈ P.formulas (A.width+1)) :
    (A.attach a Δ hAccept hLegal hImp).Refines A := by
  refine ⟨Fin.castSucc,?_,fun X I s hs p hp=>?_⟩
  · funext i
    change (@Fin.snoc A.width (fun _=>D) A.names a i.castSucc)=A.names i
    exact @Fin.snoc_castSucc A.width (fun _=>D) a A.names i
  · exact (p.realize_renameSlots I _ s).mp (hs _ (Or.inr (Or.inr ⟨p,hp,rfl⟩)))

theorem attach_contains (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q ∈ P.formulas (A.width+1)) :
    a∈range (A.attach a Δ hAccept hLegal hImp).names := by
  refine ⟨Fin.last A.width,?_⟩
  change (@Fin.snoc A.width (fun _=>D) A.names a (Fin.last A.width))=a
  exact @Fin.snoc_last A.width (fun _=>D) a A.names

theorem append_named_point (A : State) (a : D)
    (hAll : ∀ p∈P.formulas (A.width+1), p.allOne ∈ P.formulas A.width)
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory ∅)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q ∈ P.formulas (A.width+1)) :
    ∃ B : State, B.Refines A ∧ a∈range B.names := by
  have hA := acceptable_adds_arbitrary_old_name P red R A.theory A.names a A.acceptable hAll
  exact ⟨A.attach a ∅ hA hLegal hImp,
    A.attach_refines a ∅ hA hLegal hImp,A.attach_contains a ∅ hA hLegal hImp⟩

/-- Finite parameter access is derived by composing the literal
one-point append moves, preserving each earlier commitment. -/
theorem expose_tuple (live : ∀ (A : State) (a : D), ∃ B : State, B.Refines A ∧ a∈range B.names)
    (A : State) {n : ℕ} (t : Fin n→D) :
    ∃ B : State, B.Refines A ∧ ∃ j : Fin n→Fin B.width, B.names ∘ j=t := by
  induction n generalizing A with
  | zero => exact ⟨A,refines_refl A,Fin.elim0,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨B,hBA,j,hj⟩ := ih A (t ∘ Fin.castSucc)
    obtain ⟨C,hCB,q,hq⟩ := live B (t (Fin.last n))
    obtain ⟨v,hv,hV⟩ := hCB
    have he : (C.names ∘ v) ∘ j=t ∘ Fin.castSucc := hv.symm ▸ hj
    refine ⟨C,refines_trans ⟨v,hv,hV⟩ hBA,Fin.snoc (v∘j) q,?_⟩
    funext i
    refine Fin.lastCases ?_ (fun b=>?_) i
    · simpa only [Function.comp_apply,Fin.snoc_last] using hq
    · simpa only [Function.comp_apply,Fin.snoc_castSucc] using congrFun he b

theorem attach_forces_renamed (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q ∈ P.formulas (A.width+1))
    {n : ℕ} (j : Fin n→Fin A.width) {p : Formula (n+1)}
    (hp : p.renameSlots (Fin.snoc (Fin.castSucc ∘ j) (Fin.last A.width)) ∈ Δ) :
    (A.attach a Δ hAccept hLegal hImp).Forces p (Fin.snoc (A.names ∘ j) a) := by
  let v : Fin (n+1)→Fin (A.width+1) := Fin.snoc (Fin.castSucc ∘ j) (Fin.last A.width)
  refine ⟨v,?_,fun X I s h=>(p.realize_renameSlots I v s).mp (h _ (Or.inr (Or.inl hp)))⟩
  funext i
  refine Fin.lastCases ?_ (fun b=>?_) i
  · simp only [Function.comp_apply,v,attach,closeEquality,Fin.snoc_last]
  · simp only [Function.comp_apply,v,attach,closeEquality,Fin.snoc_castSucc]

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.append_named_point
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.expose_tuple
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.attach_forces_renamed

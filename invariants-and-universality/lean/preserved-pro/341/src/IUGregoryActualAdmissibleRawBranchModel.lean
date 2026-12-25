import IUGregoryActualAdmissibleRawHenkinDiagram
import IUGregoryActualAdmissibleNamedFrontierCodec

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

def HasRawSign (branch : Set SignedRawSite) (sign : Bool) {n : ℕ}
    (root : ℕ) (names : Fin n→ℕ) : Prop :=
  (sign,⟨n,root,names⟩)∈branch

/-- Positive and negative rows are two different literal rows.
The branch contains each requested sign or its opposite, and the
indicated witness/inference rows have actually been served. -/
structure RawSignedBranchLogic (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (branch : Set SignedRawSite) : Prop where
  noClash : ∀ {n root} (t : Fin n→ℕ),HasRawSign branch true root t→HasRawSign branch false root t→False
  decides : ∀ {n root} (t : Fin n→ℕ),HasRawSign branch true root t∨HasRawSign branch false root t
  negYes : ∀ {n root child} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 1) child →
    HasRawSign branch true root t→HasRawSign branch false child t
  negNo : ∀ {n root child} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 1) child →
    HasRawSign branch false root t→HasRawSign branch true child t
  allYes : ∀ {n root body} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 3) body →
    HasRawSign branch true root t→∀ child,rawMem E child body→HasRawSign branch true child t
  allNo : ∀ {n root body} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 3) body →
    HasRawSign branch false root t→∃ child,rawMem E child body∧HasRawSign branch false child t
  exYes : ∀ {n root child} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 2) child →
    HasRawSign branch true root t→∃ a,HasRawSign branch true child (Fin.snoc t a)
  exNo : ∀ {n root child} (t : Fin n→ℕ),ModelsSetPair (rawMem E) root (nums 2) child →
    HasRawSign branch false root t→∀ a,HasRawSign branch false child (Fin.snoc t a)

/-- The atomic coverage is obtained separately from the explicit
equality path and ordinary relation clash rules. It is about the
atomic branch—not assumed infinitary truth or a final model. -/
structure RawSignedBranchAtoms (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (branch : Set SignedRawSite) where
  eqv : ℕ→ℕ→Prop
  equality : Equivalence eqv
  atomic : RelationTape ℕ
  respects : ∀ k l (s t : Fin k→ℕ), (∀ i,eqv (s i) (t i)) →
    (atomic k l s ↔ atomic k l t)
  equalityAt : ∀ {n root} (e : Fin 2→Fin n) (t : Fin n→ℕ),
    TypedRawAtomTape (E:=E) nums root (nums 0) (nums 0) e →
    (HasRawSign branch true root t ↔ eqv (t (e 0)) (t (e 1)))
  relationAt : ∀ {n k root} (l : ℕ) (e : Fin k→Fin n) (t : Fin n→ℕ),
    TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) e →
    (HasRawSign branch true root t ↔ atomic k l (t ∘ e))

namespace RawSignedBranchLogic

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {branch : Set SignedRawSite}

theorem negated_yes_iff_no (L : RawSignedBranchLogic E nums branch) {n root : ℕ} (t : Fin n→ℕ) :
    (¬HasRawSign branch true root t) ↔ HasRawSign branch false root t :=
  ⟨fun no=>(L.decides t).resolve_left no,fun no yes=>L.noClash t yes no⟩

/-- Complete the genuine signed branch to a Henkin diagram whose
model is the quotient of the named equality relation. Neither
its countability nor atomic normalization is used to skip the
countable conjunction or the witnessed binder checks. -/
def namedDiagram (L : RawSignedBranchLogic E nums branch) (A : RawSignedBranchAtoms E nums branch) :
    RawHenkinNamedDiagram E nums where
  eqv := A.eqv
  equality := A.equality
  atomic := A.atomic
  respects := A.respects
  yes := fun _ root t=>HasRawSign branch true root t
  equal_at := A.equalityAt
  relation_at := A.relationAt
  neg_at := by
    intro n root child t shape
    refine ⟨fun h=>(L.negated_yes_iff_no t).mpr (L.negYes t shape h),?_⟩
    intro no
    exact (L.decides t).resolve_right (fun h=>no (L.negNo t shape h))
  all_at := by
    intro n root body t shape
    refine ⟨L.allYes t shape,?_⟩
    intro ok
    refine (L.decides t).resolve_right ?_
    intro no
    obtain ⟨p,hp,negative⟩ := L.allNo t shape no
    exact L.noClash t (ok p hp) negative
  exists_at := by
    intro n root child t shape
    refine ⟨L.exYes t shape,?_⟩
    rintro ⟨a,ha⟩
    exact (L.decides t).resolve_right (fun no=>L.noClash _ ha (L.exNo t shape no a))

end RawSignedBranchLogic
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawSignedBranchLogic.namedDiagram

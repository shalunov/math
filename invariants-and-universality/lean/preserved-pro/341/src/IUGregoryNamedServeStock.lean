import IUGregoryNamedAttachStock
import IUGregoryNamedSaturationStock

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

def liftWitnessSlots {n m : ℕ} (j : Fin n→Fin m) : Fin (n+1)→Fin (m+1) :=
  Fin.snoc (Fin.castSucc ∘ j) (Fin.last m)

theorem liftWitnessSlots_read {n m : ℕ} (j : Fin n→Fin m)
    (s : Fin m→D) (a : D) :
    Fin.snoc s a ∘ liftWitnessSlots j = Fin.snoc (s∘j) a := by
  funext i
  refine Fin.lastCases ?_ (fun x=>?_) i <;>
    simp [Function.comp_apply,liftWitnessSlots]

/-- Commit a tested formula at its actual already named tuple and
keep the identities of all previous names. -/
theorem commit_one_at (A : State) {n : ℕ} (j : Fin n→Fin A.width) (p : Formula n)
    (hAccept : AcceptableCommitment P red R (insert (p.renameSlots j) A.theory) A.names)
    (hLegal : Legal A.width (insert (p.renameSlots j) A.theory)) :
    ∃ B : State, B.Refines A ∧ B.Forces p (A.names∘j) := by
  let B := A.strengthen _ (subset_insert _ _) hLegal hAccept
  refine ⟨B,A.strengthen_refines _ _ _ _,j,rfl,fun X I s hs=>?_⟩
  exact (p.realize_renameSlots I j s).mp (hs _ (Or.inl rfl))

/-- Ordinary decision at the actual old parameters. The two branch
code receipts are independent syntax-closure premises, not truth. -/
theorem decide_one_at (A : State) {n : ℕ} (j : Fin n→Fin A.width) (p : Formula n)
    (hOr : ∀ {q s}, q∈P.formulas A.width → s∈P.formulas A.width → q.gOr s∈P.formulas A.width)
    (hYes : Legal A.width (insert (p.renameSlots j) A.theory))
    (hNo : Legal A.width (insert (p.neg.renameSlots j) A.theory)) :
    ∃ B : State, B.Refines A ∧ (B.Forces p (A.names∘j) ∨ B.Forces p.neg (A.names∘j)) := by
  rcases acceptable_decides P red R A.theory (p.renameSlots j) A.names A.acceptable hOr with h|h
  · obtain ⟨B,hB,hp⟩ := A.commit_one_at j p h hYes
    exact ⟨B,hB,Or.inl hp⟩
  · obtain ⟨B,hB,hp⟩ := A.commit_one_at j p.neg h hNo
    exact ⟨B,hB,Or.inr hp⟩

/-- Use an actual indexed consequence test on the current whole
parameter list. In the positive branch the one selected witness
serves its entire type. In the negative branch the one reflected
cut applies to all indices simultaneously on this same kept tuple. -/
theorem serve_test_at (A : State) {B : SubformulaFragment} {n : ℕ}
    {J : Type v} {K : Type w} {C : Type w'}
    (j : Fin n→Fin A.width) (Job : UniformSaturationTest B n J K)
    (Check : UniformSaturationTest P A.width J C)
    (hSat : Check.holds R)
    (hTypes : ∀ w p, p∈Check.types w ↔ p∈P.formulas (A.width+1) ∧
      BaseConsequence red
        (theoryWithFreshType A.theory ((fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.types w)) p)
    (hReflect : ∀ c, ∃ k, ∀ w p, p∈Check.slices c w →
      BaseConsequence red
        (theoryWithFreshType A.theory ((fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.slices k w)) p)
    (hLegal : ∀ w a, Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a))
        (theoryWithFreshType A.theory ((fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.types w))))
    (hImp : ∀ a q, q∈P.formulas (A.width+1) →
      (Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q∈P.formulas (A.width+1)) :
    ∃ Z : State, Z.Refines A ∧ Z.TestServed Job (A.names∘j) := by
  let trg := fun w => (fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.types w
  let slices := fun k w => (fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.slices k w
  rcases indexed_commitment_or_reflected_local_failure P red R A.theory A.names
      Check trg slices hSat hTypes hReflect with got|miss
  · obtain ⟨w,a,h⟩ := got
    let Z := A.attach a (trg w) h (hLegal w a) (hImp a)
    refine ⟨Z,A.attach_refines _ _ _ _ _,Or.inl ⟨w,a,fun p hp=>?_⟩⟩
    exact A.attach_forces_renamed a (trg w) h (hLegal w a) (hImp a) j ⟨p,hp,rfl⟩
  · obtain ⟨k,hk⟩ := miss
    refine ⟨A,refines_refl A,Or.inr ⟨k,fun I hBase hTheory ⟨w,a,loc⟩=>?_⟩⟩
    apply hk I hBase hTheory
    refine ⟨w,a,fun q hq=>?_⟩
    obtain ⟨p,hp,rfl⟩ := hq
    exact (p.realize_renameSlots I _ _).mpr ((liftWitnessSlots_read j A.names a).symm ▸ loc p hp)

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.decide_one_at
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.serve_test_at

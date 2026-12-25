import IUGregoryNamedOldAtomStock
import IUGregoryNamedClosedSeedStock

open Set Function
open scoped Classical
universe u v w w'
namespace InvariantsUniversality.GregoryFragment

/-- One actual member of the fixed fragment represents this
semantic test uniformly on every carrier and the unchanged
finite assignment. No extra formula is added to the fragment. -/
def UniformSemanticInFragment (P : SubformulaFragment) {n : ℕ} (p : Formula n) : Prop :=
  ∃ q∈P.formulas n,∀ (D : Type u) (I : RelationTape D) t,q.realize I t ↔ p.realize I t

theorem AcceptableCommitment.uniform_semantic_test
    {P : SubformulaFragment} {red : TapeReduct.{u}} {D : Type u}
    {R : RelationTape D} {n : ℕ} {Γ : Set (Formula n)} {p : Formula n} {t : Fin n→D}
    (h : AcceptableCommitment P red R Γ t) (code : UniformSemanticInFragment.{u} P p)
    (consequence : BaseConsequence red Γ p) : p.realize R t := by
  obtain ⟨q,hq,read⟩ := code
  exact (read D R t).mp (h q hq (fun X I s hs=>(read X (red X I) s).mpr (consequence X I s hs)))

theorem acceptable_exact_semantic_implication
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (t : Fin n→D)
    (p translated : Formula n) (ht : p.realize R t)
    (haccept : AcceptableCommitment P red R Γ t)
    (hImp : ∀ q∈P.formulas n,UniformSemanticInFragment.{u} P (p.gImp q))
    (read : ∀ (E : Type u) (S : RelationTape E) (s : Fin n→E),
      translated.realize S s ↔ p.realize (red E S) s) :
    AcceptableCommitment P red R (insert translated Γ) t := by
  intro q hq hcq
  refine (p.realize_gImp R q t).mp (haccept.uniform_semantic_test (hImp q hq) ?_) ht
  intro E S s hS
  refine (p.realize_gImp (red E S) q s).mpr (fun htest => hcq E S s (fun l hl => ?_))
  rcases Set.mem_insert_iff.mp hl with e|hl
  · exact e.symm ▸ (read E S s).mpr htest
  · exact hS l hl

theorem acceptable_adds_old_name_with_semantic_all
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (t : Fin n→D) (a : D)
    (haccept : AcceptableCommitment P red R Γ t)
    (hAll : ∀ p∈P.formulas (n+1),UniformSemanticInFragment.{u} P p.allOne) :
    AcceptableCommitment P red R (theoryWithFreshType Γ ∅) (Fin.snoc t a) := by
  intro p hp hc
  refine (p.realize_allOne R t).mp (haccept.uniform_semantic_test (hAll p hp) ?_) a
  intro E S s hS
  refine (p.realize_allOne (red E S) s).mpr (fun b => hc E S _ ?_)
  exact theoryWithFreshType_realizes.mpr ⟨hS,fun q hq=>False.elim hq⟩

namespace NamedCommitment

variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

theorem hasReading_of_semantic_false (A : State) (hpos : 0<A.width)
    (hFalse : UniformSemanticInFragment.{u} P (Formula.pureFalse A.width)) :
    Nonempty A.Reading := by
  by_contra no
  have hCons : BaseConsequence red A.theory (Formula.pureFalse A.width) := by
    intro X I s h
    exact (no ⟨⟨X,I,s,s ⟨0,hpos⟩,h⟩⟩).elim
  exact (Formula.realize_pureFalse R A.names).mp (A.acceptable.uniform_semantic_test hFalse hCons)

/-- Keep the exact equality diagram and the old prefix; the
admissible representation of the tested implication is selected
by meaning rather than a fixed enumeration of the connective. -/
def attachWithSemanticImp (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q)) :
    State where
  width := A.width+1
  names := Fin.snoc A.names a
  theory := insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)
  legal := hLegal
  acceptable := acceptable_exact_semantic_implication P red R _ _ _ _
    ((Formula.realize_nameEqualityDiagram (Fin.snoc A.names a) R _).mpr (fun _ _=>Iff.rfl))
    hAccept hImp (fun X I s=>
      (Formula.realize_nameEqualityDiagram (Fin.snoc A.names a) I s).trans
        (Formula.realize_nameEqualityDiagram (Fin.snoc A.names a) (red X I) s).symm)
  exactNames := fun _ I s h=>(Formula.realize_nameEqualityDiagram (Fin.snoc A.names a) I s).mp (h _ (Or.inl rfl))

theorem attach_semantic_refines (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q)) :
    (A.attachWithSemanticImp a Δ hAccept hLegal hImp).Refines A := by
  refine ⟨Fin.castSucc,?_,fun X I s hs p hp=>?_⟩
  · funext i
    change (Fin.snoc A.names a : Fin (A.width+1)→D) i.castSucc = _
    simp
  · exact (p.realize_renameSlots I _ s).mp (hs _ (Or.inr (Or.inr ⟨p,hp,rfl⟩)))

theorem attach_semantic_forces_renamed (A : State) (a : D) (Δ : Set (Formula (A.width+1)))
    (hAccept : AcceptableCommitment P red R (theoryWithFreshType A.theory Δ) (Fin.snoc A.names a))
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory Δ)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q))
    {n : ℕ} (j : Fin n→Fin A.width) {p : Formula (n+1)}
    (hp : p.renameSlots (liftWitnessSlots j) ∈ Δ) :
    (A.attachWithSemanticImp a Δ hAccept hLegal hImp).Forces p (Fin.snoc (A.names∘j) a) := by
  refine ⟨liftWitnessSlots j,?_ ,fun X I s h=>(p.realize_renameSlots I _ s).mp (h _ (Or.inr (Or.inl hp)))⟩
  exact liftWitnessSlots_read j A.names a

theorem append_named_point_semantic (A : State) (a : D)
    (hAll : ∀ p∈P.formulas (A.width+1),UniformSemanticInFragment.{u} P p.allOne)
    (hLegal : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory ∅)))
    (hImp : ∀ q∈P.formulas (A.width+1),
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q)) :
    ∃ B : State,B.Refines A ∧ a∈range B.names := by
  have hA := acceptable_adds_old_name_with_semantic_all P red R A.theory A.names a A.acceptable hAll
  refine ⟨A.attachWithSemanticImp a ∅ hA hLegal hImp,A.attach_semantic_refines a ∅ hA hLegal hImp,?_⟩
  refine ⟨Fin.last A.width,?_⟩
  change (Fin.snoc A.names a : Fin (A.width+1)→D) (Fin.last A.width) = a
  simp

theorem begin_with_one_old_name_semantic (Γ : Set (Formula 0)) (hl : Legal 0 Γ)
    (ha : AcceptableCommitment P red R Γ Fin.elim0) (a : D)
    (hAll : ∀ p∈P.formulas 1,UniformSemanticInFragment.{u} P p.allOne)
    (advance : Legal 1 (insert (Formula.nameEqualityDiagram (Fin.snoc Fin.elim0 a))
      (theoryWithFreshType Γ ∅)))
    (hImp : ∀ q∈P.formulas 1,
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc Fin.elim0 a)).gImp q)) :
    ∃ A : State,A.Refines (closedSeed Γ hl ha) ∧ 0<A.width := by
  obtain ⟨A,hA,hName⟩ := (closedSeed Γ hl ha).append_named_point_semantic a hAll advance hImp
  obtain ⟨i,_⟩ := hName
  exact ⟨A,hA,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

section OldAtom

theorem serve_old_atom_at_semantic (A : NamedCommitment P finitePairBaseReduct R Legal)
    (k l : ℕ) (j : Fin k→Fin A.width)
    (hYes : ∀ q∈P.formulas A.width,UniformSemanticInFragment.{u} P ((Formula.relation l j).gImp q))
    (hNo : ∀ q∈P.formulas A.width,UniformSemanticInFragment.{u} P ((Formula.relation l j).neg.gImp q))
    (posLegal : Legal A.width (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).renameSlots j) A.theory))
    (negLegal : Legal A.width (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).neg.renameSlots j) A.theory)) :
    ∃ B : NamedCommitment P finitePairBaseReduct R Legal,B.Refines A ∧ B.OldAtomSolved k l (A.names∘j) := by
  let old : Formula A.width := Formula.relation l j
  let atom : Formula k := Formula.relation (k:=k) (l+5) id
  have read (X : Type u) (I : RelationTape X) (s : Fin A.width→X) :
      (atom.renameSlots j).realize I s ↔ old.realize (finitePairBaseReduct X I) s := Iff.rfl
  by_cases ht : R k l (A.names∘j)
  · have h := acceptable_exact_semantic_implication P finitePairBaseReduct R A.theory A.names
      old (atom.renameSlots j) ht A.acceptable hYes read
    obtain ⟨B,hB,hp⟩ := A.commit_one_at j atom h posLegal
    exact ⟨B,hB,fun _=>hp,fun hf=>(hf ht).elim⟩
  · have h := acceptable_exact_semantic_implication P finitePairBaseReduct R A.theory A.names
      old.neg (atom.neg.renameSlots j) ht A.acceptable hNo
      (fun X I s=>not_congr (read X I s))
    obtain ⟨B,hB,hp⟩ := A.commit_one_at j atom.neg h negLegal
    exact ⟨B,hB,fun ht'=>(ht ht').elim,fun _=>hp⟩

end OldAtom

/-- Use an actual indexed consequence test on the current whole
parameter list. In the positive branch the one selected witness
serves its entire type. In the negative branch the one reflected
cut applies to all indices simultaneously on this same kept tuple. -/
theorem serve_test_at_semantic (A : State) {B : SubformulaFragment} {n : ℕ}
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
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram (Fin.snoc A.names a)).gImp q)) :
    ∃ Z : State, Z.Refines A ∧ Z.TestServed Job (A.names∘j) := by
  let trg := fun w => (fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.types w
  let slices := fun k w => (fun q=>q.renameSlots (liftWitnessSlots j)) '' Job.slices k w
  rcases indexed_commitment_or_reflected_local_failure P red R A.theory A.names
      Check trg slices hSat hTypes hReflect with got|miss
  · obtain ⟨w,a,h⟩ := got
    let Z := A.attachWithSemanticImp a (trg w) h (hLegal w a) (hImp a)
    refine ⟨Z,A.attach_semantic_refines _ _ _ _ _,Or.inl ⟨w,a,fun p hp=>?_⟩⟩
    exact A.attach_semantic_forces_renamed a (trg w) h (hLegal w a) (hImp a) j ⟨p,hp,rfl⟩
  · obtain ⟨k,hk⟩ := miss
    refine ⟨A,refines_refl A,Or.inr ⟨k,fun I hBase hTheory ⟨w,a,loc⟩=>?_⟩⟩
    apply hk I hBase hTheory
    refine ⟨w,a,fun q hq=>?_⟩
    obtain ⟨p,hp,rfl⟩ := hq
    exact (p.realize_renameSlots I _ _).mpr ((liftWitnessSlots_read j A.names a).symm ▸ loc p hp)

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.append_named_point_semantic
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.serve_old_atom_at_semantic

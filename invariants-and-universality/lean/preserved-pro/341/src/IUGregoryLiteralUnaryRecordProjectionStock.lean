import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryFragmentRecords

universe u
open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- The literal manuscript bit signature: only unary old relation
symbols. Equality and genuine logical constructors remain unchanged. -/
def Formula.UnarySyntax : {n : ℕ} → Formula n → Prop
  | _, .equal _ _ => True
  | _, @Formula.relation _ k _ _ => k=1
  | _, .neg q => q.UnarySyntax
  | _, .conjunction qs => ∀ j, (qs j).UnarySyntax
  | _, .existsOne q => q.UnarySyntax

/-- Replace all unused arities by a fixed logical false formula;
there is no additional relation symbol even at free width zero. -/
def Formula.bitProjection : {n : ℕ} → Formula n → Formula n
  | _, .equal a b => .equal a b
  | n, @Formula.relation _ k l e =>
    if k=1 then .relation l e else (RawBank.supportTruth n).neg
  | _, .neg q => q.bitProjection.neg
  | _, .conjunction qs => .conjunction (fun j=>(qs j).bitProjection)
  | _, .existsOne q => q.bitProjection.existsOne

theorem Formula.bitProjection_unary {n : ℕ} (p : Formula n) :
    p.bitProjection.UnarySyntax := by
  induction p with
  | equal a b => trivial
  | @relation n k l e =>
    by_cases hk : k=1 <;> simp [Formula.bitProjection,hk,Formula.UnarySyntax,RawBank.supportTruth]
  | neg p ih => exact ih
  | conjunction ps ih => exact ih
  | existsOne p ih => exact ih

theorem Formula.bitProjection_realize {X : Type u} (g : X→Cantor)
    {n : ℕ} (p : Formula n) (t : Fin n→X) :
    p.bitProjection.realize (bitTape g) t ↔ p.realize (bitTape g) t := by
  induction p with
  | equal a b => rfl
  | @relation n k l e =>
    by_cases hk : k=1
    · simp [Formula.bitProjection,hk]
    · simp [Formula.bitProjection,hk,Formula.realize,RawBank.supportTruth_true,bitTape]
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun j=>ih j t)
  | existsOne p ih => exact exists_congr (fun x=>ih (Fin.snoc t x))

def Fragment.unaryProjection (P : Fragment) : Fragment :=
  fun n i=>(P n i).bitProjection

/-- The external archived record code is unchanged bit-for-bit.
In particular, no analytic image argument, no new equality predicate
and no altered support or tuple coding are used to obtain true
unary-language records. -/
theorem recordRead_unaryProjection (P : Fragment) (x : ValueList) {n : ℕ}
    (t : Fin n→ℕ) (key : RecordKey) :
    recordRead P.unaryProjection x t key=recordRead P x t key := by
  cases key with
  | inl m => rfl
  | inr key =>
    cases key with
    | inl k => rfl
    | inr l =>
      simp only [recordRead, Fragment.unaryProjection]
      exact decide_eq_decide.mpr ((indexedRealize_listInto x _ t).trans
        (((P n l).bitProjection_realize Subtype.val
          (listInto x ∘ t)).trans (indexedRealize_listInto x _ t).symm))

theorem taggedRange_unaryProjection (P : Fragment) (x : ValueList) :
    taggedRange P.unaryProjection x=taggedRange P x :=
  funext (fun i=>funext (fun j=>recordRead_unaryProjection P x (assignment i).2 (recordKey j)))

theorem ElementaryOn_unaryProjection (P : Fragment) (S T : Set Cantor) :
    ElementaryOn P.unaryProjection S T ↔ ElementaryOn P S T := by
  constructor <;> rintro ⟨inc,h⟩ <;> refine ⟨inc,fun n i t=>?_⟩
  · exact ((P n i).bitProjection_realize Subtype.val t).symm.trans
      ((h n i t).trans ((P n i).bitProjection_realize Subtype.val (oldInclusion inc ∘ t)))
  · exact ((P n i).bitProjection_realize Subtype.val t).trans
      ((h n i t).trans ((P n i).bitProjection_realize Subtype.val (oldInclusion inc ∘ t)).symm)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.bitProjection_unary
#print axioms InvariantsUniversality.GregoryFragment.taggedRange_unaryProjection
#print axioms InvariantsUniversality.GregoryFragment.ElementaryOn_unaryProjection

import IUGregoryActualOmegaModelWFTarski
import IUGregoryOriginalPhysicalLabels

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- Use the *existing* raw decoder and truth-table checks. The
auxiliary readiness flags need not be guessed: they can all be true
when the ambient checker already requires total Tarski rows. -/
def as_countable_tarski_read
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (R : RelationTape ℕ) (T : RawTruth)
    (valid : B.validTruth (addressEqualityTape nums R) T) :
    RawCountableTarskiRead E nums R where
  ready := fun _ _=>True
  value := fun n x t=>T n (x+4) t=true
  atom := by
    intro n k x l args h
    refine ⟨trivial,fun t=>?_⟩
    exact (valid n (x+4) t).trans (by rw [(parser.2 n x).1 k l args h]; rfl)
  neg := by
    intro n x y h _
    refine ⟨trivial,fun t=>?_⟩
    exact (valid n (x+4) t).trans (by rw [(parser.2 n x).2.1 y h]; rfl)
  ex := by
    intro n x y h _
    refine ⟨trivial,fun t=>?_⟩
    exact (valid n (x+4) t).trans (by rw [(parser.2 n x).2.2.1 y h]; rfl)
  all := by
    intro n x C h _
    obtain ⟨root,each⟩ := (parser.2 n x).2.2.2.1 C h
    refine ⟨trivial,fun t=>(valid n (x+4) t).trans ?_⟩
    rw [root]
    change (∀ j,T n (B.conjunct n (x+4) j) t=true) ↔ _
    constructor
    · intro h' y hy
      simpa only [each y,ite_eq_left hy] using h' y
    · intro h' j
      rw [each j]
      by_cases hj : rawMem E j C
      · simpa only [ite_eq_left hj] using h' j hj
      · rw [ite_eq_right hj]
        exact parser.1.slot0_true valid n t

/-- From agreement of the literal existing Borel table rows on all
tuples, obtain elementarity for the original marked normalized
fragment. This does not assert global well-foundedness of the
ambient parser, or pick structurally equal external enumerations. -/
theorem original_fragment_elementary_from_existing_tables
    {E' E : ℕ→ℕ→Bool} {new old : ℕ→ℕ} {B C : RawBank}
    (F : RawMembershipInitialEmbedding E' E) (hN : ∀ n,F.put (new n)=old n)
    (A : ActualGammaEnvironment E' new B)
    (parser : C.ValidDirectParser E old (old 0) (old 1) (old 2) (old 3))
    (R S : RelationTape ℕ) (T U : RawTruth) (f : ℕ→ℕ)
    (hT : C.validTruth (addressEqualityTape old R) T)
    (hU : C.validTruth (addressEqualityTape old S) U)
    (hAgree : T.agrees U f) :
    ∀ n (p : Formula n),p∈A.P.formulas n → ∀ t,p.realize R t ↔ p.realize S (f∘t) := by
  exact RawCountableTarskiRead.agrees_on_original_fragment F hN A R S
    (C.as_countable_tarski_read parser R T hT) (C.as_countable_tarski_read parser S U hU) f
    (fun n x _ _ t=>Iff.of_eq (congrArg (fun b : Bool=>b=true) (hAgree n (x+4) t)))

end RawBank
end InvariantsUniversality.GregoryFragment

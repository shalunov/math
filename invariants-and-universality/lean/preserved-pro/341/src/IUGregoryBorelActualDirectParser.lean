import IUGregoryBorelActualPairAtomShapes
import IUGregoryActualDirectParserPhysicalSchema

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment
namespace RawBank
open RawBorelTest

variable {Z : Type u} [MeasurableSpace Z]

/-- The checked literal parser condition is Borel, independently
of the eventual well-founded subformula induction. This includes
all real conjunction members, unmatched rows, and all four support
rows at every width. -/
theorem validDirectParser_borel
    (E : Z→ℕ→ℕ→Bool) (nums : Z→ℕ→ℕ) (D : Z→RawBank)
    (hE : ∀ a b,Measurable (fun z=>E z a b))
    (hN : ∀ n,Measurable (fun z=>nums z n))
    (hD : ∀ n i,Measurable (fun z=>(D z).inst n i))
    (hC : ∀ n i j,Measurable (fun z=>(D z).conjunct n i j)) :
    RawBorelTest (fun z=>(D z).ValidDirectParser (E z) (nums z)
      (nums z 0) (nums z 1) (nums z 2) (nums z 3)) := by
  let instruction (n i : ℕ) (w : Instruction n) :
      RawBorelTest (fun z=>(D z).inst n i=w) :=
    (measurableSet_singleton w).preimage (hD n i)
  let pair (i k b : ℕ) :=
    raw_model_pair_borel E hE (fun _=>i) (fun z=>nums z k) (fun _=>b)
      measurable_const (hN k) measurable_const
  let atom (n i k l : ℕ) (t : Fin k→Fin n) :=
    raw_typed_atom_borel E hE nums hN (fun _=>i) (fun z=>nums z 0) (fun _=>l)
      measurable_const (hN 0) measurable_const t
  have any (n i : ℕ) :
      RawBorelTest (fun z=>anyActualDirectShape (E z) (nums z) (nums z 0) (nums z 1) (nums z 2) (nums z 3) n i) :=
    disjunction (existsTest (fun k=>existsTest (fun l=>existsTest (fun t=>atom n i k l t))))
      (disjunction (existsTest (fun b=>pair i 1 b))
        (disjunction (existsTest (fun b=>pair i 2 b)) (existsTest (fun b=>pair i 3 b))))
  have children (n i b j : ℕ) : RawBorelTest (fun z=>(D z).conjunct n (i+4) j=
      if rawMem (E z) j b then j+4 else 0) := by
    have hMem : RawBorelTest (fun z=>rawMem (E z) j b) :=
      (measurableSet_singleton true).preimage (hE j b)
    have flag (k : ℕ) : RawBorelTest (fun z=>(D z).conjunct n (i+4) j=k) :=
      (measurableSet_singleton k).preimage (hC n (i+4) j)
    exact (disjunction (conjunction hMem (flag (j+4))) (conjunction (negate hMem) (flag 0))).of_pointwise
      (fun z=>by by_cases h : rawMem (E z) j b <;> simp [h])
  refine conjunction (allTest (fun n=>allTest (fun j : Fin 4=>instruction n j.val (trueSupportInstruction n j))))
    (allTest (fun n=>allTest (fun i=>?_ )))
  have atAtom := allTest (fun k=>allTest (fun l=>allTest (fun t=>
    impliesTest (atom n i k l t) (instruction n (i+4) (.relation k l t)))))
  have atNeg := allTest (fun b=>impliesTest (pair i 1 b) (instruction n (i+4) (.neg (b+4))))
  have atEx := allTest (fun b=>impliesTest (pair i 2 b) (instruction n (i+4) (.existsOne (b+4))))
  have atAll := allTest (fun b=>impliesTest (pair i 3 b)
    (conjunction (instruction n (i+4) .conjunction) (allTest (fun j=>children n i b j))))
  have atOther := impliesTest (negate (any n i)) (instruction n (i+4) (.neg 1))
  exact conjunction atAtom (conjunction atNeg (conjunction atEx (conjunction atAll atOther)))

end RawBank
end InvariantsUniversality.GregoryFragment

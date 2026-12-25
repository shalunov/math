import IUGregoryRawAmbientAuxiliaryAxiomDefs
import IUGregoryBorelActualPairAtomShapes
import IUGregoryActualOmegaRankCoordinateRead

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment
open RawBorelTest

variable {Z : Type u} [MeasurableSpace Z]

theorem RawBorelTest.uniqueNat {P : ℕ→Z→Prop} (h : ∀ i,RawBorelTest (P i)) :
    RawBorelTest (fun z=>∃! i,P i z) :=
  existsTest (fun i=>conjunction (h i) (allTest (fun j=>impliesTest (h j) (constTest (j=i)))))

theorem raw_choice_and_countability_borel (C : Z→RawOmegaRankCode)
    (B : RawOmegaRankCode.CoordinateRead C) :
    RawBorelTest (fun z=>RawAmbientChoice (C z).R ∧ RawAmbientEverySetCountable (C z).R (C z).omega) := by
  let E (z : Z) := (C z).mem
  let mem (x y : ℕ) : RawBorelTest (fun z=>(C z).R x y) :=
    (measurableSet_singleton true).preimage (B.mem x y)
  let pair (p x y : ℕ) := raw_model_pair_borel E B.mem (fun _=>p) (fun _=>x) (fun _=>y)
    measurable_const measurable_const measurable_const
  let value (g x y : ℕ) : RawBorelTest (fun z=>RawRunValue (C z).R g x y) :=
    existsTest (fun p=>conjunction (mem p g) (pair p x y))
  have choice : RawBorelTest (fun z=>RawAmbientChoice (C z).R) :=
    allTest (fun a=>impliesTest (allTest (fun x=>impliesTest (mem x a) (existsTest (fun y=>mem y x))))
      (existsTest (fun g=>allTest (fun x=>impliesTest (mem x a)
        (uniqueNat (fun y=>conjunction (mem y x) (value g x y)))))))
  have countability : RawBorelTest (fun z=>RawAmbientEverySetCountable (C z).R (C z).omega) := by
    refine allTest (fun a=>existsTest (fun d=>existsTest (fun g=>?_ )))
    have domain := allTest (fun x=>impliesTest (mem x d)
      (measurableSet_rawMem_varying E (fun _=>x) (fun z=>(C z).omega) B.mem measurable_const B.omega))
    have noJunk := allTest (fun p=>impliesTest (mem p g)
      (existsTest (fun x=>conjunction (mem x d)
        (existsTest (fun y=>conjunction (mem y a) (pair p x y))))))
    have total := allTest (fun x=>impliesTest (mem x d) (uniqueNat (fun y=>conjunction (mem y a) (value g x y))))
    have onto := allTest (fun y=>impliesTest (mem y a)
      (existsTest (fun x=>conjunction (mem x d) (value g x y))))
    exact conjunction domain (conjunction noJunk (conjunction total onto))
  exact conjunction choice countability

end InvariantsUniversality.GregoryFragment

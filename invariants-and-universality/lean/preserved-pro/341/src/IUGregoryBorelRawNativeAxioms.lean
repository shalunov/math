import IUGregoryActualRawBorelTestSetCalculus
import IUGregoryActualOmegaRankCoordinateRead
import IUGregoryActualOmegaModelBoundedBorel
import IUGregoryCountableDeltaFormulaRosterOnly

open Set Function MeasureTheory
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment.RawOmegaRankCode
open RawBorelTest

variable {Z : Type u} [MeasurableSpace Z] (C : Z→RawOmegaRankCode)
variable (B : CoordinateRead C)
include B

private theorem memCode (a b : ℕ) : RawBorelTest (fun z=>(C z).R a b) :=
  (measurableSet_singleton true).preimage (B.mem a b)

private theorem rankLeVarying (a b : Z→ℕ) (ha : Measurable a) (hb : Measurable b) :
    RawBorelTest (fun z=>(C z).LEread (a z) (b z)) :=
  measurableSet_rawMem_varying (fun z=>(C z).rankLE) a b B.rankLE ha hb

private theorem rankLtVarying (a b : Z→ℕ) (ha : Measurable a) (hb : Measurable b) :
    RawBorelTest (fun z=>(C z).LTread (a z) (b z)) :=
  conjunction (rankLeVarying C B a b ha hb) (negate (rankLeVarying C B b a hb ha))

theorem borel_standard : RawBorelTest (fun z=>OmegaStandard (C z).mem (C z).nums (C z).omega) := by
  have zero (a : ℕ) : RawBorelTest (fun z=>(C z).mem a ((C z).nums 0)=false) :=
    (negate (measurableSet_rawMem_varying (fun z=>(C z).mem) (fun _=>a) (fun z=>(C z).nums 0)
      B.mem measurable_const (B.nums 0))).of_pointwise
      (fun z=>by
        change ¬ ((C z).mem a ((C z).nums 0)=true) ↔ (C z).mem a ((C z).nums 0)=false
        exact Bool.eq_false_iff.symm)
  have test (a b : Z→ℕ) (ha : Measurable a) (hb : Measurable b) :
      RawBorelTest (fun z=>(C z).R (a z) (b z)) :=
    measurableSet_rawMem_varying (fun z=>(C z).mem) a b B.mem ha hb
  exact conjunction (allTest zero) (conjunction
    (allTest (fun n=>allTest (fun a=>iffTest
      (test (fun _=>a) (fun z=>(C z).nums (n+1)) measurable_const (B.nums (n+1)))
      (disjunction (test (fun _=>a) (fun z=>(C z).nums n) measurable_const (B.nums n))
        (numericEq (fun _=>a) (fun z=>(C z).nums n) measurable_const (B.nums n))))))
    (allTest (fun a=>iffTest (test (fun _=>a) (fun z=>(C z).omega) measurable_const B.omega)
      (existsTest (fun n=>numericEq (fun _=>a) (fun z=>(C z).nums n) measurable_const (B.nums n))))))

theorem borel_extensional : RawBorelTest
    (fun z=>∀ a b,(∀ i,(C z).R i a↔(C z).R i b)→a=b) :=
  allTest (fun a=>allTest (fun b=>impliesTest (allTest (fun i=>iffTest (memCode C B i a) (memCode C B i b)))
    (constTest (a=b))))

theorem borel_pairing : RawBorelTest (fun z=>∀ a b,∃ p,ModelsSetPair (C z).R p a b) :=
  allTest (fun a=>allTest (fun b=>existsTest (fun p=>existsTest (fun s=>existsTest (fun t=>
    conjunction (allTest (fun x=>iffTest (memCode C B x s) (constTest (x=a))))
      (conjunction (allTest (fun x=>iffTest (memCode C B x t) (constTest (x=a ∨ x=b))))
        (allTest (fun x=>iffTest (memCode C B x p) (constTest (x=s ∨ x=t))))))))))

theorem borel_separation : RawBorelTest (fun z=>SeparatesBoundedPredicates (C z).R) :=
  allTest (fun n=>allTest (fun q : DeltaFormula (n+1)=>allTest (fun s : Fin n→ℕ=>allTest (fun a=>
    existsTest (fun b=>allTest (fun x=>iffTest (memCode C B x b)
      (conjunction (memCode C B x a)
        (q.measurableSet_raw_realize (fun z=>(C z).mem) (fun _=>Fin.snoc s x)
          B.mem (fun _=>measurable_const)))))))))

theorem borel_union : RawBorelTest (fun z=>HasInternalUnion (C z).R) :=
  allTest (fun a=>existsTest (fun b=>allTest (fun x=>iffTest (memCode C B x b)
    (existsTest (fun y=>conjunction (memCode C B y a) (memCode C B x y))))))

theorem borel_rank_order : RawBorelTest (fun z=>(C z).IsRankOrder) := by
  let le (a b : ℕ) : RawBorelTest (fun z=>(C z).LEread a b) :=
    rankLeVarying C B (fun _=>a) (fun _=>b) measurable_const measurable_const
  exact conjunction (allTest (fun a=>le a a)) (conjunction
    (allTest (fun a=>allTest (fun b=>allTest (fun d=>impliesTest (le a b) (impliesTest (le b d) (le a d))))))
    (conjunction (allTest (fun a=>allTest (fun b=>impliesTest (le a b) (impliesTest (le b a) (constTest (a=b))))))
      (allTest (fun a=>allTest (fun b=>disjunction (le a b) (le b a))))))

theorem borel_rank_up : RawBorelTest (fun z=>∀ a b,(C z).R a b→(C z).LTread ((C z).rank a) ((C z).rank b)) :=
  allTest (fun a=>allTest (fun b=>impliesTest (memCode C B a b)
    (rankLtVarying C B (fun z=>(C z).rank a) (fun z=>(C z).rank b) (B.rank a) (B.rank b))))

theorem borel_rank_cofinal : RawBorelTest (fun z=>∀ b a,(C z).LTread a ((C z).rank b) →
    ∃ x,(C z).R x b ∧ (C z).LEread a ((C z).rank x)) :=
  allTest (fun b=>allTest (fun a=>impliesTest
    (rankLtVarying C B (fun _=>a) (fun z=>(C z).rank b) measurable_const (B.rank b))
    (existsTest (fun x=>conjunction (memCode C B x b)
      (rankLeVarying C B (fun _=>a) (fun z=>(C z).rank x) measurable_const (B.rank x))))))

theorem borel_rank_minimum (n : ℕ) (q : DeltaFormula (n+2)) (s : Fin n→ℕ) (x y : ℕ) :
    RawBorelTest (fun z=>(C z).Minimum n q s x y) := by
  let d (a : ℕ) : RawBorelTest (fun z=>(C z).Datum n q s x a) :=
    q.measurableSet_raw_realize (fun z=>(C z).mem) (fun _=>Fin.append s ![x,a])
      B.mem (fun _=>measurable_const)
  exact conjunction (d y) (allTest (fun a=>impliesTest (d a)
    (rankLeVarying C B (fun z=>(C z).rank y) (fun z=>(C z).rank a) (B.rank y) (B.rank a))))

theorem borel_rank_collection : RawBorelTest
    (fun z=>∀ n q s,CollectsStrongly (C z).R ((C z).Minimum n q s)) := by
  apply allTest
  intro n
  apply allTest
  intro q
  apply allTest
  intro s
  apply allTest
  intro a
  let m (x y : ℕ) := borel_rank_minimum C B n q s x y
  exact impliesTest (allTest (fun x=>impliesTest (memCode C B x a) (existsTest (fun y=>m x y))))
    (existsTest (fun b=>conjunction
      (allTest (fun x=>impliesTest (memCode C B x a)
        (existsTest (fun y=>conjunction (memCode C B y b) (m x y)))))
      (allTest (fun y=>impliesTest (memCode C B y b)
        (existsTest (fun x=>conjunction (memCode C B x a) (m x y)))))))

/-- All exact native ambient requirements use only supplied
countable coordinates. Well-foundedness is not a Borel test. -/
theorem borel_exact_native_axioms : RawBorelTest (fun z=>(C z).ExactNativeAxioms) :=
  conjunction (borel_standard C B) (conjunction (borel_extensional C B)
    (conjunction (borel_pairing C B) (conjunction (borel_separation C B)
      (conjunction (borel_union C B) (conjunction (borel_rank_order C B)
        (conjunction (borel_rank_up C B) (conjunction (borel_rank_cofinal C B) (borel_rank_collection C B))))))))

end InvariantsUniversality.GregoryFragment.RawOmegaRankCode

import IUGregoryActualRawMembershipBorel
import IUGregoryActualRawBorelTestSetCalculus
import IUGregoryActualOmegaRankCoordinateRead
import IUGregoryActualPhysicalHCOriginalNodeReads
import IUGregoryAnalyticCommitments

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe gammaInputTreeX

/-- The book's closed-tree input is stored by the exact forbidden
cylinder bits from its fixed onto roster. A physical numeral set
contains precisely those bit addresses, with no nonnumerals.
Data in this clause live in the very same raw ambient relation. -/
def RawGammaNumeralInputTree (C : RawOmegaRankCode) (x : ℕ) (bits : ℕ→Bool) : Prop :=
  ∀ p,C.R p x↔∃ j,bits j=true ∧ C.nums j=p

theorem RawGammaNumeralInputTree.numeral_read {C : RawOmegaRankCode}
    {x : ℕ} {bits : ℕ→Bool} (h : RawGammaNumeralInputTree C x bits)
    (inj : Injective C.nums) (j : ℕ) : C.R (C.nums j) x↔bits j=true := by
  constructor
  · intro hit
    obtain ⟨k,sign,eq⟩ := (h _).mp hit
    exact inj eq ▸ sign
  · intro sign
    exact (h _).mpr ⟨j,sign,rfl⟩

theorem RawGammaNumeralInputTree.accessible {C : RawOmegaRankCode}
    {x : ℕ} {bits : ℕ→Bool} (h : RawGammaNumeralInputTree C x bits)
    (standard : OmegaStandard C.mem C.nums C.omega) : Acc C.R x := by
  refine Acc.intro x ?_
  intro y hy
  obtain ⟨k,_,rfl⟩ := (h y).mp hy
  exact standard.nat_accessible k

theorem RawGammaNumeralInputTree.originalBank_read {C : RawOmegaRankCode}
    {x : ℕ} {e : ℕ→ForbiddenCylinder} (onto : Surjective e) (F : Set ForbiddenCylinder)
    (h : RawGammaNumeralInputTree C x (fun j=>decide (e j∈F)))
    (standard : OmegaStandard C.mem C.nums C.omega) (b : ForbiddenCylinder) :
    b∈F↔∃ j,e j=b ∧ C.R (C.nums j) x := by
  constructor
  · intro hb
    obtain ⟨j,rfl⟩ := onto b
    exact ⟨j,rfl,(h.numeral_read standard.nat_injective j).mpr (decide_eq_true hb)⟩
  · rintro ⟨j,rfl,seen⟩
    exact of_decide_eq_true ((h.numeral_read standard.nat_injective j).mp seen)

theorem rawGammaNumeralInputTree_borel {X : Type gammaInputTreeX} [MeasurableSpace X]
    (C : X→RawOmegaRankCode) (mc : RawOmegaRankCode.CoordinateRead C)
    (g : X→ℕ) (mg : Measurable g) (b : X→ℕ→Bool)
    (mb : ∀ i,Measurable (fun z=>b z i)) :
    RawBorelTest (fun z=>RawGammaNumeralInputTree (C z) (g z) (b z)) := by
  refine RawBorelTest.allTest fun p=>RawBorelTest.iffTest ?_ ?_
  · exact measurableSet_rawMem_varying (fun z=>(C z).mem) (fun _=>p) g mc.mem measurable_const mg
  · exact RawBorelTest.existsTest (fun i=>RawBorelTest.conjunction
      ((measurableSet_singleton true).preimage (mb i))
      (RawBorelTest.numericEq (fun z=>(C z).nums i) (fun _=>p) (mc.nums i) measurable_const))

/-- Actual HC copy of the genuine forbidden-index subset of ω, not
merely an arbitrary real carrying a claimed program trace. -/
noncomputable def HCUniverse.gammaActualInputTree (b : ℕ→Bool) : HCUniverse.{0} :=
  HCUniverse.listed (fun i : {i : ℕ // b i=true}=>HCUniverse.numeral i.val)

theorem PhysicalHCReading.gammaActualInputTree_reads
    {A : Type*} {C : RawOmegaRankCode} (M : PhysicalHCReading (A:=A) C.mem)
    (ns : ℕ→A) (hN : ∀ n,M.val (ns n)=HCUniverse.numeral n)
    (nsExact : M.nums ns=C.nums)
    (bits : ℕ→Bool) {a : A} (val : M.val a=HCUniverse.gammaActualInputTree bits) :
    RawGammaNumeralInputTree C (M.raw a) bits := by
  let num (i : {j : ℕ // bits j=true}) := HCUniverse.numeral i.val
  have roster := M.physical_listed_of_eq num val
  intro p
  constructor
  · intro hit
    obtain ⟨i,u,atP,old⟩ := roster.2 p hit
    have eq : u=ns i.val := M.val.injective (old.trans (hN i.val).symm)
    refine ⟨i.val,i.property,?_⟩
    rw [←nsExact]
    exact (congrArg M.raw eq).symm.trans atP
  · rintro ⟨i,hi,row⟩
    obtain ⟨u,old,hit⟩ := roster.1 ⟨i,hi⟩
    have eq : u=ns i := M.val.injective (old.trans (hN i).symm)
    have applied : C.R (C.nums i) (M.raw a) := by
      rw [←nsExact]
      rw [eq] at hit
      exact hit
    exact row ▸ applied

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.RawGammaNumeralInputTree.originalBank_read
#print axioms InvariantsUniversality.GregoryFragment.rawGammaNumeralInputTree_borel
#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.gammaActualInputTree_reads

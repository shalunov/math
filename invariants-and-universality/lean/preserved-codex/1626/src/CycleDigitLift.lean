module
public import CycleTails

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates LevelDivision LevelDivision.Code BorelTensors
open IU.Root.Ch17.JointGroups
noncomputable section
set_option synthInstance.maxSize 512

/-! §16.2.6, one factorial step of the adic section. At each coordinate the
choice depends only on the two finite integer parameters and the digit.
Taking zero at zero keeps the support finite. -/

namespace DigitLift

def solve (m n t : ℕ) : ℕ :=
  if t = 0 then 0 else
  if h : ∃ c : ℕ, m • ((c : ℤ) : IntCyclic n) = ((t : ℤ) : IntCyclic n)
  then h.choose else 0

theorem solve_zero (m n : ℕ) : solve m n 0 = 0 := by simp [solve]

theorem solve_eq (m n t : ℕ)
    (h : ∃ c : ℕ, m • ((c : ℤ) : IntCyclic n) = ((t : ℤ) : IntCyclic n)) :
    m • ((solve m n t : ℤ) : IntCyclic n) = ((t : ℤ) : IntCyclic n) := by
  by_cases ht : t = 0
  · subst t
    rw [solve_zero]
    exact nsmul_zero _
  · rw [solve, ite_eq_right ht, dite_eq_left h]
    exact h.choose_spec

abbrev Axis := BIndex CantorLex

def chooseAt (m n : ℕ) (p : Axis × ℕ) : ℕ :=
  solve m (gcdOrders BOrder n p.1) p.2

def roots (m n : ℕ) : (Axis →₀ ℕ) → (Axis →₀ ℕ) :=
  indexedDigits (chooseAt m n) (fun _ => solve_zero _ _)

theorem roots_measurable (m n : ℕ) : Measurable (roots m n) :=
  indexedDigits_measurable bIndex_measurable_lt _ _
    ((measurable_of_countable (fun z : ℕ × ℕ => solve m z.1 z.2)).comp
      (((gcdOrders_measurable BOrder BOrder_measurable n).comp measurable_fst).prodMk measurable_snd))

def packDigits (a : Axis →₀ ℕ) : B CantorLex :=
  cyclicPack BOrder (a.mapRange (fun u : ℕ => (u : ℤ)) rfl)

/-- View a finite word in B as the compatible family of all its reductions.
Its order stays finite since the word is supported on finitely many summands. -/
def includeWord (b : B CantorLex) : UAxis :=
  ⟨⟨fun j => quotientMod _ (Nat.factorial j) b, fun _ _ _ => rfl⟩, by
    obtain ⟨m,hm,hb⟩ := cyclicSum_torsion BOrder BOrder_pos b
    refine ⟨m,hm,Subtype.ext ?_⟩
    funext j
    change m • quotientMod _ (Nat.factorial j) b = 0
    rw [← map_nsmul, hb, map_zero]⟩

theorem packed_measurable : Measurable (fun a => includeWord (packDigits a)) := by
  suffices h : Measurable (fun a => (includeWord (packDigits a)).val) from h.subtype_mk
  apply (completionMeasurable_iff_digits BOrder _).mpr
  intro j
  let n := Nat.factorial j
  let f (p : Axis × ℕ) := p.2 % gcdOrders BOrder n p.1
  have hf : Measurable f := (measurable_of_countable (fun t : ℕ × ℕ => t.2 % t.1)).comp
    (((gcdOrders_measurable BOrder BOrder_measurable n).comp measurable_fst).prodMk measurable_snd)
  have h := indexedDigits_measurable bIndex_measurable_lt f (fun _ => Nat.zero_mod _) hf
  have eq (a : Axis →₀ ℕ) :
      (modularStageDigits BOrder n (Nat.factorial_pos j)
        ((includeWord (packDigits a)).val.val j)).val =
      indexedDigits f (fun _ => Nat.zero_mod _) a := by
    ext i
    change (digitEquiv _ (gcdOrders_pos BOrder (Nat.factorial_pos j))
      (gcdCyclicReduction BOrder n (packDigits a))).val i = _
    rw [packDigits, gcdCyclicReduction_pack, digitEquiv_value, cyclicPack_apply,
      Finsupp.mapRange_apply, intCyclicZMod_mk, Int.cast_natCast, ZMod.val_natCast]
    rfl
  exact (show Measurable (fun a => (modularStageDigits BOrder n (Nat.factorial_pos j)
    ((includeWord (packDigits a)).val.val j)).val) from by simp_rw [eq]; exact h).subtype_mk

theorem recover (o : Axis → ℕ) (ho : ∀ i, 0 < o i) (z : CyclicSum o) (i : Axis) :
    (((digitEquiv o ho z).val i : ℤ) : IntCyclic (o i)) = z i := by
  rw [← digitEquiv_symm_value o ho, Equiv.symm_apply_apply]

theorem roots_solve (m n : ℕ) (hn : 0 < n) (y : Modulo (B CantorLex) n)
    (hz : ∃ z : Modulo (B CantorLex) n, m • z = y) :
    m • quotientMod _ n (packDigits (roots m n (modularStageDigits BOrder n hn y).val)) = y := by
  let E := gcdCyclicQuotientEquiv (BOrder (X := CantorLex)) n
  let o := gcdOrders (BOrder (X := CantorLex)) n
  let ho := gcdOrders_pos (BOrder (X := CantorLex)) hn
  let a := digitEquiv o ho (E y)
  obtain ⟨z,hz⟩ := hz
  have e : m • E z = E y := by rw [← map_nsmul, hz]
  apply E.injective
  rw [map_nsmul]
  change m • gcdCyclicReduction BOrder n (packDigits (roots m n a.val)) = E y
  rw [packDigits, gcdCyclicReduction_pack]
  apply DFinsupp.ext
  intro i
  rw [cyclicSum_nsmul_apply, cyclicPack_apply, Finsupp.mapRange_apply]
  change m • ((solve m (o i) (a.val i) : ℤ) : IntCyclic (o i)) = E y i
  refine (solve_eq m (o i) (a.val i) ?_).trans (recover o ho (E y) i)
  refine ⟨(digitEquiv o ho (E z)).val i, ?_⟩
  have h := congrArg (fun c : CyclicSum o => c i) e
  rw [cyclicSum_nsmul_apply] at h
  exact (congrArg (fun u : IntCyclic (o i) => m • u) (recover o ho (E z) i)).trans
    (h.trans (recover o ho (E y) i).symm)

end DigitLift

open DigitLift

/-- The residual at (k+2)! is divisible by (k+1)! if it vanishes one
stage earlier. The measurable choice takes values in the image of B. -/
theorem digitLift (k : ℕ) :
    ∃ f : Bhat → UAxis, Measurable f ∧ ∀ x : Bhat, x.val (k+1) = 0 →
      ((k+1).factorial • (f x).val : Bhat).val (k+2) = x.val (k+2) := by
  let m := (k+1).factorial
  let n := (k+2).factorial
  let read (x : Bhat) := (modularStageDigits BOrder n (Nat.factorial_pos (k+2)) (x.val (k+2))).val
  have mr : Measurable read :=
    ((completionMeasurable_iff_digits BOrder (id : Bhat → Bhat)).mp measurable_id (k+2)).subtype_coe
  refine ⟨fun x => includeWord (packDigits (roots m n (read x))),
    packed_measurable.comp ((roots_measurable m n).comp mr), ?_⟩
  intro x hx
  refine roots_solve m n (Nat.factorial_pos (k+2)) (x.val (k+2)) ?_
  obtain ⟨b,hb⟩ := quotientMod_surjective (B CantorLex) n (x.val (k+2))
  have e := x.property (k+1) (k+2) (Nat.le_succ (k+1))
  rw [← hb, moduloReduction_quotient, hx, ← (quotientMod (B CantorLex) m).map_zero] at e
  obtain ⟨z,hz⟩ := quotientMod_eq_iff.mp e
  rw [sub_zero] at hz
  exact ⟨quotientMod _ n z, by rw [← map_nsmul, hz, hb]⟩

#print axioms DigitLift.solve_zero
#print axioms DigitLift.solve_eq
#print axioms DigitLift.roots_measurable
#print axioms DigitLift.packed_measurable
#print axioms DigitLift.recover
#print axioms DigitLift.roots_solve
#print axioms digitLift

end
end InvariantsUniversality.BorelCycles

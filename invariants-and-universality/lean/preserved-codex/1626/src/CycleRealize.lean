module
public import CycleTails
public import CycleApprox
public import CoordinatePrimePowersExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical DirectSum Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors KunenBorel
open IU.Root.Ch17.JointGroups
noncomputable section

/-! §16.2.6, adic records. Realize the completed sum of the finite
and free generators in C = B̂ × R, with the prescribed finite
representative at each factorial level. -/

namespace Realization

def freeCompletion : ModularCompletion (CantorLex →₀ ℤ) →+ RAxis where
  toFun x := ⟨fun k => coefficientEquiv CantorLex k.factorial (Nat.factorial_pos k) (x.val k),
    fun i j h => by
      rw [coefficientEquiv_reduce (Nat.factorial_pos i) (Nat.factorial_pos j), x.property i j h]⟩
  map_zero' := Subtype.ext (funext fun k =>
    map_zero (coefficientEquiv CantorLex k.factorial (Nat.factorial_pos k)))
  map_add' x y := Subtype.ext (funext fun k =>
    map_add (coefficientEquiv CantorLex k.factorial (Nat.factorial_pos k)) (x.val k) (y.val k))

theorem freeRep (k : ℕ) (x : ModularCompletion (CantorLex →₀ ℤ)) :
    quotientMod _ k.factorial
      (freeTruncation k.factorial (Nat.factorial_pos k) (freeCompletion x)) = x.val k := by
  apply (coefficientEquiv CantorLex k.factorial (Nat.factorial_pos k)).injective
  rw [coefficientEquiv_quotient, freeTruncation_residue]
  exact (freeCompletion x).property k k.factorial (Nat.self_le_factorial k)

theorem finiteRep (k : ℕ) (x : Bhat) :
    quotientMod _ k.factorial
      (clippedCyclicTruncation BOrder BOrder_pos k.factorial (Nat.factorial_pos k) x) =
      x.val k := by
  rw [clippedCyclicTruncation_rep]
  exact x.property k k.factorial (Nat.self_le_factorial k)

/-- Project each mixed letter to the summand specified by its tag. -/
def finiteLetter : MixedLabel → B CantorLex
  | (none,_) => 0
  | (some (p,a),x) => cyclicGenerator BOrder (p,a,toLex x)

def freeLetter : MixedLabel → CantorLex →₀ ℤ
  | (none,x) => Finsupp.single (toLex x) 1
  | (some _,_) => 0

def toFinite : W →+ B CantorLex :=
  cyclicAssemble (n := labelOrder) finiteLetter (by
    rintro ⟨_|⟨p,a⟩,x⟩
    · exact nsmul_zero _
    · change BOrder (p,a,toLex x) • cyclicGenerator BOrder (p,a,toLex x) = 0
      rw [cyclicGenerator, ← map_nsmul, cyclicCoeff_killed, map_zero])

def toFree : W →+ (CantorLex →₀ ℤ) :=
  cyclicAssemble (n := labelOrder) freeLetter (by
    rintro ⟨_|_,x⟩
    · exact zero_nsmul _
    · exact nsmul_zero _)

theorem split_id : inB.comp toFinite + inFree.comp toFree = AddMonoidHom.id W := by
  let : DecidableEq MixedLabel := Classical.typeDecidableEq _
  apply cyclicSum_hom_ext labelOrder
  intro j
  change inB (toFinite (cyclicGenerator labelOrder j)) +
    inFree (toFree (cyclicGenerator labelOrder j)) = cyclicGenerator labelOrder j
  rw [toFinite, cyclicAssemble_generator, toFree, cyclicAssemble_generator]
  rcases j with ⟨_|⟨p,a⟩,x⟩
  · rw [finiteLetter, freeLetter, map_zero, zero_add, inFree_single]
    rfl
  · rw [finiteLetter, freeLetter, map_zero, add_zero, inB_generator]
    rfl

theorem split_mod (m : ℕ) (x : Modulo W m) :
    quotientOfHom m inB (quotientOfHom m toFinite x) +
      quotientOfHom m inFree (quotientOfHom m toFree x) = x := by
  obtain ⟨z,rfl⟩ := quotientMod_surjective W m x
  have he : inB (toFinite z) + inFree (toFree z) = z :=
    DFunLike.congr_fun split_id z
  simp only [quotientOfHom_quotient, ← map_add, he]

def realize : ModularCompletion W →+ Adic :=
  (completionMap toFinite).prod (freeCompletion.comp (completionMap toFree))

end Realization

open Realization

theorem realizeCompletion : ∃ e : ModularCompletion W →+ Adic,
    ∀ x (k : ℕ), quotientMod W k.factorial (approx k (e x)) = x.val k := by
  refine ⟨realize, fun x k => ?_⟩
  rw [approx_split, map_add, ← quotientOfHom_quotient, ← quotientOfHom_quotient]
  change quotientOfHom k.factorial inB (quotientMod _ k.factorial
    (clippedCyclicTruncation BOrder BOrder_pos k.factorial (Nat.factorial_pos k)
      (completionMap toFinite x))) +
    quotientOfHom k.factorial inFree (quotientMod _ k.factorial
      (freeTruncation k.factorial (Nat.factorial_pos k)
        (freeCompletion (completionMap toFree x)))) = x.val k
  rw [finiteRep, freeRep]
  exact split_mod k.factorial (x.val k)

end
end InvariantsUniversality.BorelCycles

#print axioms InvariantsUniversality.BorelCycles.Realization.freeCompletion
#print axioms InvariantsUniversality.BorelCycles.Realization.freeRep
#print axioms InvariantsUniversality.BorelCycles.Realization.finiteRep
#print axioms InvariantsUniversality.BorelCycles.Realization.split_id
#print axioms InvariantsUniversality.BorelCycles.Realization.split_mod
#print axioms InvariantsUniversality.BorelCycles.Realization.realize
#print axioms InvariantsUniversality.BorelCycles.realizeCompletion

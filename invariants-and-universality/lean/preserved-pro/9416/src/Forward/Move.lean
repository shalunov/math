import Forward.Lower
import Forward.Dense

open Function
open MeasureTheory
namespace InvariantsUniversality.SmoothFiber9416.JumpCode
local instance : MeasurableSpace (List Bool) := ⊤
theorem measurable_recursiveJumpTape {P : Type*} [MeasurableSpace P]
    (seed : P → PrefixName) (move : Fin 4 → P → P)
    (ms : Measurable seed) (mm : ∀ i, Measurable (move i)) :
    Measurable (fun x => fun k => recursiveJumpTape seed move k x) := by
  apply measurable_pi_iff.mpr
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  cases h : k.unpair.1 with
  | zero =>
    have he : (fun x => recursiveJumpTape seed move k x) = fun _ : P => false := by
      funext x
      rw [recursiveJumpTape]
      simp [h]
    rw [he]
    exact measurable_const
  | succ n =>
    have hChild := (ih (n/4) (child_address_decreases h)).comp (mm (neighborSlot n))
    have hSeed : Measurable (fun x : P => seed x n) := (measurable_pi_apply n).comp ms
    let read (p : List Bool × Bool) := columnWord p.1 p.2 k.unpair.2
    have mRead : Measurable read := measurable_of_countable read
    have he (x : P) : recursiveJumpTape seed move k x =
        read (seed x n, recursiveJumpTape seed move (n/4) (move (neighborSlot n) x)) := by
      rw [recursiveJumpTape]
      simp [h, read]
    have e : (fun x => recursiveJumpTape seed move k x) =
        read ∘ (fun x => (seed x n, recursiveJumpTape seed move (n/4) (move (neighborSlot n) x))) :=
      funext he
    rw [e]
    exact mRead.comp (hSeed.prodMk hChild)

end InvariantsUniversality.SmoothFiber9416.JumpCode
namespace InvariantsUniversality.SmoothFiber9416

def walkDeclaredGenerators {X : Type*} (move : Fin 4 → X → X) :
    List (Fin 4) → X → X
  | [], x => x
  | i :: words, x => walkDeclaredGenerators move words (move i x)

theorem neighbor_jump_recovery_iterates
    {X : Type*} (J : ConeTape → ConeTape)
    (monoJ : ∀ {x y}, nativeTapeLe x y → nativeTapeLe (J x) (J y))
    (move : Fin 4 → X → X) (f : X → ConeTape)
    (hChild : ∀ x i, nativeTapeLe (f (move i x)) (J (f x))) :
    ∀ (w : List (Fin 4)) (x : X),
      nativeTapeLe (f (walkDeclaredGenerators move w x)) ((J^[w.length]) (f x)) := by
  intro w
  induction w with
  | nil => exact fun x => nativeTapeLe_refl (f x)
  | cons i w ih =>
    intro x
    change nativeTapeLe (f (walkDeclaredGenerators move w (move i x))) ((J^[w.length+1]) (f x))
    rw [Function.iterate_succ_apply]
    exact nativeTapeLe_trans (ih (move i x))
      (nativeTapeLe_iterate_jump_mono J monoJ w.length (hChild x i))

theorem finiteJump_reduction_from_neighbor_recovery_and_distinct_seed
    {X : Type*} (J : ConeTape → ConeTape)
    (monoJ : ∀ {x y}, nativeTapeLe x y → nativeTapeLe (J x) (J y))
    (S : X → X → Prop) (hS : Equivalence S)
    (move : Fin 4 → X → X)
    (reach : ∀ x y, S x y → ∃ w : List (Fin 4), walkDeclaredGenerators move w x = y)
    (f seed : X → ConeTape)
    (hChild : ∀ x i, nativeTapeLe (f (move i x)) (J (f x)))
    (hSeed : ∀ x, nativeTapeLe (seed x) (J (f x)))
    (hSeparate : ∀ x y, ¬ S x y → ∀ n, ¬ nativeTapeLe (seed y) ((J^[n]) (f x))) :
    ∀ x y, S x y ↔ finiteJumpEq J (f x) (f y) := by
  intro x y
  constructor
  · intro hxy
    obtain ⟨w, hw⟩ := reach x y hxy
    obtain ⟨v, hv⟩ := reach y x (hS.symm hxy)
    exact ⟨⟨v.length, hv ▸ neighbor_jump_recovery_iterates J monoJ move f hChild v y⟩,
      ⟨w.length, hw ▸ neighbor_jump_recovery_iterates J monoJ move f hChild w x⟩⟩
  · intro h
    by_contra hn
    obtain ⟨n, hn'⟩ := h.2
    apply hSeparate x y hn (n+1)
    rw [Function.iterate_succ_apply']
    exact nativeTapeLe_trans (hSeed y) (monoJ hn')

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.neighbor_jump_recovery_iterates
#print axioms InvariantsUniversality.SmoothFiber9416.finiteJump_reduction_from_neighbor_recovery_and_distinct_seed
open Set Function MeasureTheory Part
open scoped Classical
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

local instance : MeasurableSpace (List Bool) := ⊤
def nativePaddedOrbitalTape {P : Type*} (bkg : Tape) (seed : P → PrefixName)
    (move : Fin 4 → P → P) (x : P) : Tape :=
  physicalInterleaveTape bkg (orbitalNodeTape seed move x)

theorem nativePaddedOrbitalTape_measurable {P : Type*} [MeasurableSpace P]
    (bkg : Tape) (seed : P → PrefixName) (move : Fin 4 → P → P)
    (hSeed : Measurable seed) (hMove : ∀ i, Measurable (move i)) :
    Measurable (nativePaddedOrbitalTape bkg seed move) := by
  have hF := measurable_recursiveJumpTape seed move hSeed hMove
  apply measurable_pi_iff.mpr
  intro k
  by_cases h : k%2=0
  · simpa only [nativePaddedOrbitalTape,physicalInterleaveTape,h,↓reduceIte] using
      (measurable_const : Measurable (fun _ : P => bkg (k/2)))
  · simpa only [nativePaddedOrbitalTape,physicalInterleaveTape,orbitalNodeTape,h,↓reduceIte,Function.comp_def] using
      (measurable_pi_apply (k/2)).comp hF

theorem nativePaddedOrbitalTape_on_cone {P : Type*} (bkg : Tape) (seed : P → PrefixName)
    (move : Fin 4 → P → P) (x : P) :
    physicalTapeReducesTo bkg (nativePaddedOrbitalTape bkg seed move x) :=
  physicalInterleaveTape_left_reduces _ _

theorem nativePaddedOrbitalTape_single_move_below_jump {P : Type*}
    (bkg : Tape) (seed : P → PrefixName) (move : Fin 4 → P → P) (x : P) (i : Fin 4) :
    physicalTapeReducesTo (nativePaddedOrbitalTape bkg seed move (move i x))
      (exactNativeJump (nativePaddedOrbitalTape bkg seed move x)) := by
  have hB := physicalTapeReducesTo_trans (nativePaddedOrbitalTape_on_cone bkg seed move x)
    (physicalTapeReducesTo_exactNativeJump (nativePaddedOrbitalTape bkg seed move x))
  have hF := physicalTapeReducesTo_trans (orbitalNode_single_move_below_jump seed move x i)
    (exactNativeJump_mono (physicalInterleaveTape_right_reduces bkg (orbitalNodeTape seed move x)))
  exact physicalInterleaveTape_least hB hF

def freeTwoFourMove (i : Fin 4) (x : FreeTwoNames) : FreeTwoNames :=
  freeTwoLeftInput (signedTwo ⟨i.val%2,Nat.mod_lt _ (by decide)⟩ (decide (i.val<2))) x

def fourSlotOfSignedTwo (i : Fin 2) (b : Bool) : Fin 4 :=
  ⟨i.val + if b then 0 else 2, by cases b <;> simp <;> omega⟩

theorem freeTwoFourMove_ofSigned (i : Fin 2) (b : Bool) (x : FreeTwoNames) :
    freeTwoFourMove (fourSlotOfSignedTwo i b) x = freeTwoLeftInput (signedTwo i b) x := by
  have hi := i.isLt
  have hm : (fourSlotOfSignedTwo i b).val % 2 = i.val := by
    unfold fourSlotOfSignedTwo
    cases b <;> simp <;> omega
  have hb : decide ((fourSlotOfSignedTwo i b).val<2) = b := by
    unfold fourSlotOfSignedTwo
    cases b <;> simp; omega
  unfold freeTwoFourMove
  rw [hb]
  congr 2
  exact Fin.ext hm

theorem freeTwoFourMove_measurable (i : Fin 4) : Measurable (freeTwoFourMove i) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem freeTwoFourMove_in_orbit (x : FreeTwoNames) (i : Fin 4) :
    freeTwoShiftOrbit x (freeTwoFourMove i x) :=
  ⟨_,rfl⟩

theorem freeTwoLeftInput_mul (g h : FreeTwo) (x : FreeTwoNames) :
    freeTwoLeftInput h (freeTwoLeftInput g x) = freeTwoLeftInput (g*h) x := by
  funext k
  simp only [freeTwoLeftInput,mul_assoc]

theorem signedFreeTwoWalk_append (u v : List (Fin 4)) (x : FreeTwoNames) :
    walkDeclaredGenerators freeTwoFourMove (u++v) x =
      walkDeclaredGenerators freeTwoFourMove v (walkDeclaredGenerators freeTwoFourMove u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => exact ih (freeTwoFourMove i x)

theorem freeTwoLeftInput_is_signedWalk (g : FreeTwo) :
    ∃ p : List (Fin 4), ∀ x, walkDeclaredGenerators freeTwoFourMove p x = freeTwoLeftInput g x := by
  induction g using FreeGroup.induction_on with
  | one =>
    refine ⟨[],fun x => ?_⟩
    funext k
    simp [walkDeclaredGenerators,freeTwoLeftInput]
  | of i =>
    exact ⟨[fourSlotOfSignedTwo i true],fun _ => freeTwoFourMove_ofSigned i true _⟩
  | inv_of i _ =>
    exact ⟨[fourSlotOfSignedTwo i false],fun _ => freeTwoFourMove_ofSigned i false _⟩
  | mul g h hg hh =>
    obtain ⟨p,hp⟩ := hg
    obtain ⟨q,hq⟩ := hh
    exact ⟨p++q,fun x => by rw [signedFreeTwoWalk_append,hp,hq,freeTwoLeftInput_mul]⟩

theorem freeTwoShiftOrbit_actualReach (x y : FreeTwoNames) (h : freeTwoShiftOrbit x y) :
    ∃ p : List (Fin 4), walkDeclaredGenerators freeTwoFourMove p x = y := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨p,hp⟩ := freeTwoLeftInput_is_signedWalk g
  exact ⟨p,(hp x).trans hg⟩

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.freeTwoShiftOrbit_actualReach

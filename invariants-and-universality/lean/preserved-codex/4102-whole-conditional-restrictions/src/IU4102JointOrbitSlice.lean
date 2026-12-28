import IU4102JointOrbitTests
import IU4102JointSlides
import IU4102LockAction
import IU4102TaggedResidual
import IU4102InternalTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w I z o u v D : V}

/-- A single finite history controls the permutation on the second tape.
The first tape is read unchanged in the very same product chart. -/
def OrbitSliceDemand (w I z o u v D h r : V) : Prop :=
  ∀ π s x, FiniteLabels w h π → val u r s → val v r x →
    ∃ y f t, DigitMotion w I z o π f ∧ ReadCoordinates w f x y ∧
      val u t s ∧ val v t y ∧ Passes w D t

def orbitSliceDemandF (w I z o u v D h r : Nat) : F :=
  .all (.all (.all (.imp (finiteLabelsF (w+3) (h+3) 2)
    (.imp (valF (u+3) (r+3) 1) (.imp (valF (v+3) (r+3) 0)
      (ex (ex (ex (both (digitMotionF (w+6) (I+6) (z+6) (o+6) 5 1)
        (both (readCoordinatesF (w+6) 1 3 2) (both (valF (u+6) 0 4)
          (both (valF (v+6) 0 2) (internalPassesF (w+6) (D+6) 0)))))))))))))

theorem orbitSliceDemandS (ρ : Nat → V) (w I z o u v D h r : Nat) :
    sat (orbitSliceDemandF w I z o u v D h r) ρ ↔
      OrbitSliceDemand (ρ w) (ρ I) (ρ z) (ρ o) (ρ u) (ρ v) (ρ D) (ρ h) (ρ r) := by
  simp only [orbitSliceDemandF,OrbitSliceDemand,finiteLabelsF,FiniteLabels,digitMotionF,
    DigitMotion,sat,exS,andS,orS,Not,iffS,valS,mapsS,permutationS,rerouteS,
    readCoordinatesS,internalPassesS,push]

/-- One list of tests works for every local permutation. The lists for
individual histories need not be chosen simultaneously. -/
theorem StreamProduct.orbitSlice (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (ad : AD w) (prod : StreamProduct w u v)
    (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ r s x, val u r s → val v r x → Passes w T r →
      ∀ π, LocalPermutation w π → ∃ y f t, DigitMotion w I z o π f ∧
        ReadCoordinates w f x y ∧ val u t s ∧ val v t y ∧ Passes w D t := by
  obtain ⟨A,ha⟩ := historyCarrier H hw
  have cnt : emb (el A) (el w) := by
    have eq : el A = history w := funext fun h => propext (ha h)
    rw [eq]
    exact historyIndex H hw ad
  obtain ⟨_,op,id'⟩ := stripId H w
  obtain ⟨T,tt,all'⟩ := taggedResidual H hw ad cnt prod
    (OrbitSliceDemand w I z o u v D) (orbitSliceDemandF 2 3 4 5 6 7 8 1 0)
    (push w (push I (push z (push o (push u (push v fun _ => D))))))
    (by intros; simp only [orbitSliceDemandS,push]) (by
      intro h _
      by_cases yes : ∃ π, FiniteLabels w h π
      · obtain ⟨π,label⟩ := yes
        obtain ⟨f,motion,fi⟩ := digitMotion H hw num label.1
        obtain ⟨_,proj,read⟩ := coordinateProjection H hw motion.1 fi
        obtain ⟨_,pair'⟩ := prod.couple H hw op proj
        obtain ⟨B,tb,pull⟩ := doubleTests H hw tests pair'.op pair'.op
        refine ⟨B,tb,?_⟩
        intro r gr pass ρ s x lb rs rx
        cases graphValUnique H label.1.1 lb.1.1 (fun m n =>
          (label.2 m n).trans (lb.2 m n).symm)
        obtain ⟨y,xy⟩ := total proj.fn (typed prod.snd rx).2
        obtain ⟨t,rt⟩ := total pair'.op.fn gr
        obtain ⟨ts,ty⟩ := pair'.run _ _ _ _ _ _ rt rs rx (id' _ (typed prod.fst rs).2) xy
        exact ⟨y,f,t,motion,((read _ _).mp xy).2,ts,ty,(pull _ _ _ rt rt pass).1⟩
      exact ⟨D,tests,fun _ _ _ π _ _ label => (yes ⟨π,label⟩).elim⟩)
  refine ⟨T,tt,?_⟩
  intro r s x rs rx pass π per
  obtain ⟨h,hh,label⟩ := per.code H hw
  exact all' r (typed prod.fst rs).1 pass h ((ha _).mpr hh) π s x label rs rx

#print axioms orbitSliceDemandS
#print axioms StreamProduct.orbitSlice
end IU4102.Native

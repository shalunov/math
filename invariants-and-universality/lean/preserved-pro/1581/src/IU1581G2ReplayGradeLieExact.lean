import IU1581G2ReplayGradeBilinearExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel

section
set_option autoImplicit false

open scoped DirectSum commutatorElement

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (G : Type u) [Group G]

/-- Put the class of a concrete lower-central element in its actual homogeneous summand. -/
def gradedClass (n : ℕ) (x : lower G n) : IntegralLowerGraded G :=
  DirectSum.of (IntegralGradePiece G) n (Additive.ofMul (gradeRead G n x))

private theorem gradedClass_mul (n : ℕ) (x y : lower G n) :
    gradedClass G n (x * y) = gradedClass G n x + gradedClass G n y := by
  exact map_add ((DirectSum.of (IntegralGradePiece G) n).comp (gradeRead G n).toAdditive)
    (Additive.ofMul x) (Additive.ofMul y)

private theorem gradedClass_one (n : ℕ) : gradedClass G n 1 = 0 :=
  map_zero ((DirectSum.of (IntegralGradePiece G) n).comp (gradeRead G n).toAdditive)

theorem gradedClass_bracket_at (m n t : ℕ) (ht : m+n+1 = t)
    (x : lower G m) (y : lower G n) :
    gradedBilinear G (gradedClass G m x) (gradedClass G n y) =
      gradedClass G t ⟨⁅x.val,y.val⁆, ht ▸ lower_commutatorElement_weight x.property y.property⟩ := by
  subst t
  unfold gradedClass
  rw [gradedBilinear_of,gradePieceBracket_apply]
  simp only [toMul_ofMul,actualGradeBracket_rep]

private theorem graded_add_left (x y z : IntegralLowerGraded G) :
    gradedBilinear G (x+y) z = gradedBilinear G x z + gradedBilinear G y z := by
  rw [map_add,LinearMap.add_apply]

private theorem graded_add_right (x y z : IntegralLowerGraded G) :
    gradedBilinear G x (y+z) = gradedBilinear G x y + gradedBilinear G x z :=
  map_add (gradedBilinear G x) y z

private theorem graded_zero_left (x : IntegralLowerGraded G) : gradedBilinear G 0 x = 0 := by
  rw [map_zero,LinearMap.zero_apply]

private theorem graded_zero_right (x : IntegralLowerGraded G) : gradedBilinear G x 0 = 0 :=
  map_zero (gradedBilinear G x)

private theorem graded_neg_left (x y : IntegralLowerGraded G) :
    gradedBilinear G (-x) y = - gradedBilinear G x y := by
  rw [map_neg,LinearMap.neg_apply]

private theorem gradedClass_bracket_skew (m n : ℕ) (x : lower G m) (y : lower G n) :
    gradedBilinear G (gradedClass G m x) (gradedClass G n y) +
      gradedBilinear G (gradedClass G n y) (gradedClass G m x) = 0 := by
  rw [gradedClass_bracket_at G m n (m+n+1) rfl,
    gradedClass_bracket_at G n m (m+n+1) (by omega)]
  rw [← gradedClass_mul]
  have h : (⟨⁅x.val,y.val⁆, lower_commutatorElement_weight x.property y.property⟩ :
      lower G (m+n+1)) *
    ⟨⁅y.val,x.val⁆, (show n+m+1 = m+n+1 by omega) ▸
      lower_commutatorElement_weight y.property x.property⟩ = 1 := by
    apply Subtype.ext
    change (⁅x.val,y.val⁆ : G) * ⁅y.val,x.val⁆ = 1
    simpa only [commutatorElement_inv] using (mul_inv_cancel (⁅x.val,y.val⁆ : G))
  rw [h,gradedClass_one]

private theorem gradedClass_bracket_self (m : ℕ) (x : lower G m) :
    gradedBilinear G (gradedClass G m x) (gradedClass G m x) = 0 := by
  rw [gradedClass_bracket_at G m m (m+m+1) rfl]
  exact (congrArg (gradedClass G (m+m+1)) (Subtype.ext (commutatorElement_self x.val))).trans
    (gradedClass_one G (m+m+1))

theorem graded_skew_sum (x y : IntegralLowerGraded G) :
    gradedBilinear G x y + gradedBilinear G y x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [graded_zero_left,graded_zero_right,add_zero]
  | of m x =>
      induction y using DirectSum.induction_on with
      | zero => simp only [graded_zero_left,graded_zero_right,add_zero]
      | of n y =>
          obtain ⟨a, ha⟩ := gradeRead_surjective G m (Additive.toMul x)
          obtain ⟨b, hb⟩ := gradeRead_surjective G n (Additive.toMul y)
          have ha' : Additive.ofMul (gradeRead G m a) = x := congrArg Additive.ofMul ha
          have hb' : Additive.ofMul (gradeRead G n b) = y := congrArg Additive.ofMul hb
          rw [← ha',← hb']
          exact gradedClass_bracket_skew G m n a b
      | add y z hy hz =>
          simp only [graded_add_left,graded_add_right]
          calc
            _ = (gradedBilinear G (DirectSum.of (IntegralGradePiece G) m x) y +
                    gradedBilinear G y (DirectSum.of (IntegralGradePiece G) m x)) +
                  (gradedBilinear G (DirectSum.of (IntegralGradePiece G) m x) z +
                    gradedBilinear G z (DirectSum.of (IntegralGradePiece G) m x)) := by abel
            _ = 0 := by rw [hy,hz,add_zero]
  | add x z hx hz =>
      simp only [graded_add_left,graded_add_right]
      calc
        _ = (gradedBilinear G x y + gradedBilinear G y x) +
            (gradedBilinear G z y + gradedBilinear G y z) := by abel
        _ = 0 := by rw [hx,hz,add_zero]

theorem graded_alternating (x : IntegralLowerGraded G) : gradedBilinear G x x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact graded_zero_left G 0
  | of m x =>
      obtain ⟨p,hp⟩ := gradeRead_surjective G m (Additive.toMul x)
      have hp' : Additive.ofMul (gradeRead G m p) = x := congrArg Additive.ofMul hp
      rw [← hp']
      exact gradedClass_bracket_self G m p
  | add x y hx hy =>
      simp only [graded_add_left,graded_add_right,hx,hy,zero_add,add_zero]
      exact graded_skew_sum G y x

private theorem gradedClass_cyclic (m n d : ℕ) (x : lower G m) (y : lower G n) (z : lower G d) :
    gradedBilinear G (gradedBilinear G (gradedClass G m x) (gradedClass G n y)) (gradedClass G d z) +
    gradedBilinear G (gradedBilinear G (gradedClass G n y) (gradedClass G d z)) (gradedClass G m x) +
    gradedBilinear G (gradedBilinear G (gradedClass G d z) (gradedClass G m x)) (gradedClass G n y) = 0 := by
  rw [gradedClass_bracket_at G m n (m+n+1) rfl,
    gradedClass_bracket_at G n d (n+d+1) rfl,gradedClass_bracket_at G d m (d+m+1) rfl,
    gradedClass_bracket_at G (m+n+1) d (m+n+d+2) (by omega),
    gradedClass_bracket_at G (n+d+1) m (m+n+d+2) (by omega),
    gradedClass_bracket_at G (d+m+1) n (m+n+d+2) (by omega),
    ← gradedClass_mul,← gradedClass_mul,← gradedClass_one G (m+n+d+2)]
  unfold gradedClass
  apply congrArg (fun a : lowerGrade G (m+n+d+2) =>
    DirectSum.of (IntegralGradePiece G) (m+n+d+2) (Additive.ofMul a))
  rw [map_mul,map_mul,map_one]
  apply Subtype.ext
  change (QuotientGroup.mk' (lower G (m+n+d+3))) ⁅⁅x.val,y.val⁆,z.val⁆ *
      (QuotientGroup.mk' (lower G (m+n+d+3))) ⁅⁅y.val,z.val⁆,x.val⁆ *
      (QuotientGroup.mk' (lower G (m+n+d+3))) ⁅⁅z.val,x.val⁆,y.val⁆ = 1
  exact lower_bracket_jacobi x.property y.property z.property

private def gradedCyclic (x y z : IntegralLowerGraded G) : IntegralLowerGraded G :=
  gradedBilinear G (gradedBilinear G x y) z +
  gradedBilinear G (gradedBilinear G y z) x +
  gradedBilinear G (gradedBilinear G z x) y

private theorem gradedCyclic_add_one (x x' y z : IntegralLowerGraded G) :
    gradedCyclic G (x+x') y z = gradedCyclic G x y z + gradedCyclic G x' y z := by
  simp only [gradedCyclic,graded_add_left,graded_add_right]
  abel

private theorem gradedCyclic_add_two (x y y' z : IntegralLowerGraded G) :
    gradedCyclic G x (y+y') z = gradedCyclic G x y z + gradedCyclic G x y' z := by
  simp only [gradedCyclic,graded_add_left,graded_add_right]
  abel

private theorem gradedCyclic_add_three (x y z z' : IntegralLowerGraded G) :
    gradedCyclic G x y (z+z') = gradedCyclic G x y z + gradedCyclic G x y z' := by
  simp only [gradedCyclic,graded_add_left,graded_add_right]
  abel

private theorem gradedCyclic_zero (x y z : IntegralLowerGraded G) : gradedCyclic G x y z = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [gradedCyclic,graded_zero_left,graded_zero_right,add_zero]
  | add x x' h h' => rw [gradedCyclic_add_one,h,h',add_zero]
  | of m x =>
      induction y using DirectSum.induction_on with
      | zero => simp only [gradedCyclic,graded_zero_left,graded_zero_right,add_zero]
      | add y y' h h' => rw [gradedCyclic_add_two,h,h',add_zero]
      | of n y =>
          induction z using DirectSum.induction_on with
          | zero => simp only [gradedCyclic,graded_zero_left,graded_zero_right,add_zero]
          | add z z' h h' => rw [gradedCyclic_add_three,h,h',add_zero]
          | of d z =>
              obtain ⟨p,hp⟩ := gradeRead_surjective G m (Additive.toMul x)
              obtain ⟨q,hq⟩ := gradeRead_surjective G n (Additive.toMul y)
              obtain ⟨r,hr⟩ := gradeRead_surjective G d (Additive.toMul z)
              have hp' : Additive.ofMul (gradeRead G m p) = x := congrArg Additive.ofMul hp
              have hq' : Additive.ofMul (gradeRead G n q) = y := congrArg Additive.ofMul hq
              have hr' : Additive.ofMul (gradeRead G d r) = z := congrArg Additive.ofMul hr
              rw [← hp',← hq',← hr']
              exact gradedClass_cyclic G m n d p q r

theorem graded_leibniz (x y z : IntegralLowerGraded G) :
    gradedBilinear G x (gradedBilinear G y z) =
    gradedBilinear G (gradedBilinear G x y) z +
      gradedBilinear G y (gradedBilinear G x z) := by
  have sk (a b : IntegralLowerGraded G) : gradedBilinear G a b = - gradedBilinear G b a :=
    eq_neg_of_add_eq_zero_left (graded_skew_sum G a b)
  have h := gradedCyclic_zero G x y z
  unfold gradedCyclic at h
  rw [sk (gradedBilinear G y z) x, sk z x, graded_neg_left,
    sk (gradedBilinear G x z) y, neg_neg] at h
  rw [← sub_eq_zero]
  calc
    _ = -(gradedBilinear G (gradedBilinear G x y) z +
      - gradedBilinear G x (gradedBilinear G y z) +
      gradedBilinear G y (gradedBilinear G x z)) := by abel
    _ = 0 := by rw [h,neg_zero]

/-- The literal integral lower-central graded group, with its actual commutator bracket. -/
instance actualLowerGraded_lieRing : LieRing (IntegralLowerGraded G) where
  toAddCommGroup := (inferInstance : AddCommGroup (IntegralLowerGraded G))
  bracket x y := gradedBilinear G x y
  add_lie := graded_add_left G
  lie_add := graded_add_right G
  lie_self := graded_alternating G
  leibniz_lie := graded_leibniz G


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped DirectSum

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (G : Type u) [Group G]

def actualHomogeneousInclusion (d : ℕ) (x : lowerGrade G d) : IntegralLowerGraded G :=
  DirectSum.of (IntegralGradePiece G) d (Additive.ofMul x)

theorem actualHomogeneousInclusion_bracket (m n : ℕ) (x : lowerGrade G m) (y : lowerGrade G n) :
    actualHomogeneousInclusion G (m+n+1) (actualGradeBracket G m n x y) =
      ⁅actualHomogeneousInclusion G m x, actualHomogeneousInclusion G n y⁆ :=
  (gradedBilinear_of G m n (Additive.ofMul x) (Additive.ofMul y)).symm

variable (I : Type u) (r : ℕ)

def actualDegreeOneFreeGenerators (i : I) : IntegralLowerGraded (FreeNil I r) :=
  actualHomogeneousInclusion (FreeNil I r) 0
    (ordinaryGradeGenerator (FreeNil I r) (nilProj I r (FreeGroup.of i)))

/-- The genuine integral universal Lie presentation maps to the literal associated graded object
of the actual free nilpotent group. No PBW or Magnus injectivity is assumed. -/
def integralFreeLieToActualLowerGraded :
    IntegralFreeLie ℤ I →ₗ⁅ℤ⁆ IntegralLowerGraded (FreeNil I r) :=
  IntegralFreeLie.lift ℤ (actualDegreeOneFreeGenerators I r)

theorem integralFreeLieToActualLowerGraded_of (i : I) :
    integralFreeLieToActualLowerGraded I r (IntegralFreeLie.of ℤ i) =
      actualDegreeOneFreeGenerators I r i :=
  IntegralFreeLie.lift_of_apply _ i


end InvariantsUniversality.LastLayer1581
end
end

#print axioms InvariantsUniversality.LastLayer1581.gradedClass_bracket_at
#print axioms InvariantsUniversality.LastLayer1581.graded_alternating
#print axioms InvariantsUniversality.LastLayer1581.graded_leibniz
#print axioms InvariantsUniversality.LastLayer1581.actualLowerGraded_lieRing
#print axioms InvariantsUniversality.LastLayer1581.integralFreeLieToActualLowerGraded_of

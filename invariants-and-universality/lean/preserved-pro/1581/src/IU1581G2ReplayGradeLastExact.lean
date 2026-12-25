import IU1581G2ReplayGradeLieExact
import Mathlib.Algebra.Module.Submodule.Map

section
set_option autoImplicit false

open scoped DirectSum

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (I : Type u) (r : ℕ)

def weightedIntegralLieSpan (d : ℕ) : Submodule ℤ (IntegralFreeLie ℤ I) :=
  Submodule.span ℤ (Set.range (fun w : WeightedLieTree I d =>
    WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w))

theorem freeLieToGrade_weighted {d : ℕ} (w : WeightedLieTree I d) :
    integralFreeLieToActualLowerGraded I r (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w) =
      actualHomogeneousInclusion (FreeNil I r) d
        (WeightedLieTree.actualGradeChange (fun i : I => nilProj I r (FreeGroup.of i)) w) := by
  induction w with
  | atom i => exact integralFreeLieToActualLowerGraded_of I r i
  | @bracket m n x y hx hy =>
      let gen : I → FreeNil I r := fun i => nilProj I r (FreeGroup.of i)
      change integralFreeLieToActualLowerGraded I r
          ⁅WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) x,
            WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) y⁆ =
        actualHomogeneousInclusion (FreeNil I r) (m+n+1)
          (actualGradeBracket (FreeNil I r) m n
            (WeightedLieTree.actualGradeChange gen x) (WeightedLieTree.actualGradeChange gen y))
      rw [LieHom.map_lie,hx,hy]
      exact (actualHomogeneousInclusion_bracket (FreeNil I r) m n _ _).symm

/-- An element of a prescribed actual homogeneous group grade has a preimage in the
same weight of the integral free Lie algebra. This is stronger than ungraded surjectivity. -/
theorem freeLieToGrade_homogeneous_onto (d : ℕ) (x : lowerGrade (FreeNil I r) d) :
    ∃ a ∈ weightedIntegralLieSpan I d,
      integralFreeLieToActualLowerGraded I r a =
        actualHomogeneousInclusion (FreeNil I r) d x := by
  let G := FreeNil I r
  let f : IntegralFreeLie ℤ I →ₗ⁅ℤ⁆ IntegralLowerGraded G := integralFreeLieToActualLowerGraded I r
  let K := (weightedIntegralLieSpan I d).map f.toLinearMap
  let emb : lowerGrade G d →* Multiplicative (IntegralLowerGraded G) :=
    (DirectSum.of (IntegralGradePiece G) d).toMultiplicativeRight
  let P := (K.toAddSubgroup.toSubgroup).comap emb
  let gen : I → G := fun i => nilProj I r (FreeGroup.of i)
  have hs : Set.range (fun w : WeightedLieTree I d => WeightedLieTree.actualGradeChange gen w) ⊆ P := by
    rintro _ ⟨w,rfl⟩
    show actualHomogeneousInclusion G d (WeightedLieTree.actualGradeChange gen w) ∈ K
    exact Submodule.mem_map.mpr ⟨WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w,
      Submodule.subset_span ⟨w,rfl⟩,freeLieToGrade_weighted I r w⟩
  have hp := (Subgroup.closure_le P).2 hs
  rw [WeightedLieTree.actualGradeChange_generates gen (freeNil_generator_closure I r) d] at hp
  have hx : actualHomogeneousInclusion G d x ∈ K := hp (Subgroup.mem_top x)
  exact Submodule.mem_map.mp hx

/-- The full group lift is onto by assembling the genuine
homogeneous preimages on each actual component of its direct sum. -/
theorem integralFreeLieToActualLowerGraded_surjective :
    Function.Surjective (integralFreeLieToActualLowerGraded I r) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | of d x =>
      obtain ⟨a,_,ha⟩ := freeLieToGrade_homogeneous_onto I r d (Additive.toMul x)
      exact ⟨a,ha⟩
  | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,(map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)⟩

/-- At the actual last layer of the free nilpotent quotient, the next lower-central
term is trivial. The grade therefore retains the original last-layer element faithfully. -/
def lastLayerActualGradeEquiv (hr : 0 < r) :
    lastLayer I r ≃* lowerGrade (FreeNil I r) (r-1) :=
  MulEquiv.ofBijective (gradeRead (FreeNil I r) (r-1)) ⟨by
    intro x y h
    have hd := (gradeRead_eq_iff (FreeNil I r) (r-1) x y).mp h
    rw [Nat.sub_add_cancel hr,freeNil_lower_eq_bot,Subgroup.mem_bot] at hd
    exact Subtype.ext (div_eq_one.mp hd),
    gradeRead_surjective (FreeNil I r) (r-1)⟩

theorem lastLayer_has_homogeneous_lie_preimage (hr : 0 < r) (x : lastLayer I r) :
    ∃ a ∈ weightedIntegralLieSpan I (r-1),
      integralFreeLieToActualLowerGraded I r a =
        gradedClass (FreeNil I r) (r-1) x :=
  freeLieToGrade_homogeneous_onto I r (r-1) (lastLayerActualGradeEquiv I r hr x)


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped commutatorElement

namespace InvariantsUniversality.LastLayer1581

universe u

/-- The original physical Magnus word and the group grading use the same
genuine word in every homogeneous component. The comparison is in the
actual image of the lower-central quotient, not in a substitute Lie ring. -/
theorem gradeRead_weightedGroupWord {I G : Type u} [Group G] (gen : I → G)
    {d : ℕ} (w : WeightedLieTree I d) :
    gradeRead G d (weightedGroupWord I gen w) = WeightedLieTree.actualGradeChange gen w := by
  induction w with
  | atom i => rfl
  | @bracket m n x y hx hy =>
      change gradeRead G (m+n+1) ⟨⁅(weightedGroupWord I gen x).val,
        (weightedGroupWord I gen y).val⁆, _⟩ =
        actualGradeBracket G m n (WeightedLieTree.actualGradeChange gen x)
          (WeightedLieTree.actualGradeChange gen y)
      rw [← actualGradeBracket_rep G m n (weightedGroupWord I gen x) (weightedGroupWord I gen y),
        hx,hy]

variable (I : Type u) {r : ℕ}

theorem integralLieToGraded_weightedGroupWord {d : ℕ} (w : WeightedLieTree I d) :
    integralFreeLieToActualLowerGraded I r (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w) =
      gradedClass (FreeNil I r) d (freeNilWeightedWord I w) := by
  let gen : I → FreeNil I r := fun i => nilProj I r (FreeGroup.of i)
  calc
    _ = actualHomogeneousInclusion (FreeNil I r) d (WeightedLieTree.actualGradeChange gen w) :=
      freeLieToGrade_weighted I r w
    _ = actualHomogeneousInclusion (FreeNil I r) d
          (gradeRead (FreeNil I r) d (weightedGroupWord I gen w)) :=
      congrArg (actualHomogeneousInclusion (FreeNil I r) d) (gradeRead_weightedGroupWord gen w).symm
    _ = _ := rfl


end InvariantsUniversality.LastLayer1581
end

#print axioms InvariantsUniversality.LastLayer1581.freeLieToGrade_homogeneous_onto
#print axioms InvariantsUniversality.LastLayer1581.lastLayerActualGradeEquiv
#print axioms InvariantsUniversality.LastLayer1581.lastLayer_has_homogeneous_lie_preimage
#print axioms InvariantsUniversality.LastLayer1581.gradeRead_weightedGroupWord
#print axioms InvariantsUniversality.LastLayer1581.integralLieToGraded_weightedGroupWord

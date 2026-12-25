import IU1581G2ReplayCommonExact

section
set_option autoImplicit false

open scoped commutatorElement

namespace InvariantsUniversality.LastLayer1581

universe u

section CyclicJacobi

variable {G : Type u} [Group G]

theorem bracketRead_skew {m n : ℕ} (x y : G) :
    (QuotientGroup.mk' (lower G (m+n+2))) ⁅y,x⁆ = (bracketRead m n x y)⁻¹ := by
  unfold bracketRead
  rw [← map_inv,commutatorElement_inv]

theorem bracketRead_alternating (m n : ℕ) (x : G) :
    bracketRead m n x x = 1 := by
  unfold bracketRead
  rw [commutatorElement_self,map_one]

theorem bracketRead_eq_of_high_conjugation {m n d : ℕ} {x y z : G}
    (hx : x ∈ lower G m) (hy : y ∈ lower G n) (hz : z ∈ lower G d) :
    bracketRead m n x (z*y*z⁻¹) = bracketRead m n x y := by
  apply bracketRead_change_right m n hx hy
  have ht : (z*y*z⁻¹)/y = ⁅z,y⁆ := by rw [div_eq_mul_inv,commutatorElement_def]
  rw [ht]
  have h := lower_commutatorElement_weight hz hy
  exact lower_antitone G (by omega : n+1 ≤ d+n+1) h

private theorem bracketMap_conjugation_removed {m n d target : ℕ} {x y z : G}
    (ht : target = m+n+2) (hx : x ∈ lower G m) (hy : y ∈ lower G n) (hz : z ∈ lower G d) :
    (QuotientGroup.mk' (lower G target)) ⁅x,z*y*z⁻¹⁆ =
      (QuotientGroup.mk' (lower G target)) ⁅x,y⁆ := by
  subst target
  exact bracketRead_eq_of_high_conjugation hx hy hz

/-- Cyclic Jacobi on the literal graded images follows from Hall–Witt after removing
only higher-degree conjugating errors. This is not an axiom about a free Lie quotient. -/
theorem lower_bracket_jacobi {m n d : ℕ} {x y z : G}
    (hx : x ∈ lower G m) (hy : y ∈ lower G n) (hz : z ∈ lower G d) :
    let q := QuotientGroup.mk' (lower G (m+n+d+3))
    q ⁅⁅x,y⁆,z⁆ * q ⁅⁅y,z⁆,x⁆ * q ⁅⁅z,x⁆,y⁆ = 1 := by
  let q := QuotientGroup.mk' (lower G (m+n+d+3))
  have h := congrArg q (commutatorElement_commutatorElement_conj_mul x y z)
  simp only [map_mul,map_one] at h
  rw [bracketMap_conjugation_removed (by omega : m+n+d+3 = (m+n+1)+d+2)
      (lower_commutatorElement_weight hx hy) hz hy,
    bracketMap_conjugation_removed (by omega : m+n+d+3 = (n+d+1)+m+2)
      (lower_commutatorElement_weight hy hz) hx hz,
    bracketMap_conjugation_removed (by omega : m+n+d+3 = (d+m+1)+n+2)
      (lower_commutatorElement_weight hz hx) hy hx] at h
  exact h

end CyclicJacobi

section ActualGradedPieces

variable (G : Type u) [Group G]

#print axioms lower_bracket_jacobi

def gradeQuotient (d : ℕ) : lower G d →* (G ⧸ lower G (d+1)) :=
  (QuotientGroup.mk' (lower G (d+1))).comp (lower G d).subtype

abbrev lowerGrade (d : ℕ) := (gradeQuotient G d).range

instance lowerGrade_commGroup (d : ℕ) : CommGroup (lowerGrade G d) where
  toGroup := (inferInstance : Group ↥(gradeQuotient G d).range)
  mul_comm x y := by
    obtain ⟨t,ht⟩ := y.property
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [← ht]
    exact (Subgroup.mem_center_iff.1 (central_after_next_layer t.property)) x.val

def gradeRead (d : ℕ) : lower G d →* lowerGrade G d := (gradeQuotient G d).rangeRestrict

theorem gradeRead_surjective (d : ℕ) : Function.Surjective (gradeRead G d) :=
  MonoidHom.rangeRestrict_surjective _

theorem gradeRead_eq_iff (d : ℕ) (x y : lower G d) :
    gradeRead G d x = gradeRead G d y ↔ x.val/y.val ∈ lower G (d+1) := by
  rw [← Subtype.val_injective.eq_iff, gradeRead,MonoidHom.coe_rangeRestrict,
    MonoidHom.coe_rangeRestrict]
  exact QuotientGroup.eq_iff_div_mem

noncomputable def gradeRepresentative (d : ℕ) : lowerGrade G d → lower G d :=
  Function.surjInv (gradeRead_surjective G d)

theorem gradeRepresentative_right (d : ℕ) : Function.RightInverse (gradeRepresentative G d)
     (gradeRead G d) :=
  Function.rightInverse_surjInv (gradeRead_surjective G d)

noncomputable def actualGradeBracket (m n : ℕ) (x : lowerGrade G m) (y : lowerGrade G n) :
    lowerGrade G (m+n+1) :=
  gradeRead G (m+n+1) ⟨⁅(gradeRepresentative G m x).val,(gradeRepresentative G n y).val⁆,
    lower_commutatorElement_weight (gradeRepresentative G m x).property
      (gradeRepresentative G n y).property⟩

theorem actualGradeBracket_rep (m n : ℕ) (x : lower G m) (y : lower G n) :
    actualGradeBracket G m n (gradeRead G m x) (gradeRead G n y) =
      gradeRead G (m+n+1) ⟨⁅x.val,y.val⁆,lower_commutatorElement_weight x.property y.property⟩ := by
  let X := gradeRepresentative G m (gradeRead G m x)
  let Y := gradeRepresentative G n (gradeRead G n y)
  have hx : X.val / x.val ∈ lower G (m+1) := (gradeRead_eq_iff G m X x).mp
    (gradeRepresentative_right G m (gradeRead G m x))
  have hy : Y.val / y.val ∈ lower G (n+1) := (gradeRead_eq_iff G n Y y).mp
    (gradeRepresentative_right G n (gradeRead G n y))
  apply Subtype.ext
  change bracketRead m n X.val Y.val = bracketRead m n x.val y.val
  rw [bracketRead_change_left m n x.property Y.property hx,
    bracketRead_change_right m n x.property y.property hy]

theorem actualGradeBracket_mul_left (m n : ℕ) (x x' : lowerGrade G m) (y : lowerGrade G n) :
    actualGradeBracket G m n (x*x') y =
      actualGradeBracket G m n x y * actualGradeBracket G m n x' y := by
  obtain ⟨p,rfl⟩ := gradeRead_surjective G m x
  obtain ⟨p',rfl⟩ := gradeRead_surjective G m x'
  obtain ⟨q,rfl⟩ := gradeRead_surjective G n y
  rw [← map_mul (gradeRead G m),actualGradeBracket_rep,actualGradeBracket_rep,actualGradeBracket_rep]
  apply Subtype.ext
  exact bracketRead_mul_left m n p'.property q.property

theorem actualGradeBracket_mul_right (m n : ℕ) (x : lowerGrade G m) (y y' : lowerGrade G n) :
    actualGradeBracket G m n x (y*y') =
      actualGradeBracket G m n x y * actualGradeBracket G m n x y' := by
  obtain ⟨p,rfl⟩ := gradeRead_surjective G m x
  obtain ⟨q,rfl⟩ := gradeRead_surjective G n y
  obtain ⟨q',rfl⟩ := gradeRead_surjective G n y'
  rw [← map_mul (gradeRead G n),actualGradeBracket_rep,actualGradeBracket_rep,actualGradeBracket_rep]
  apply Subtype.ext
  exact bracketRead_mul_right m n p.property q'.property

end ActualGradedPieces


end InvariantsUniversality.LastLayer1581
end

#print axioms InvariantsUniversality.LastLayer1581.gradeRead_surjective
#print axioms InvariantsUniversality.LastLayer1581.actualGradeBracket_rep
#print axioms InvariantsUniversality.LastLayer1581.actualGradeBracket_mul_left
#print axioms InvariantsUniversality.LastLayer1581.actualGradeBracket_mul_right

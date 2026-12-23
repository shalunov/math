module
public import LevelDivisionIntegerQuotExact

@[expose] public section
universe u

namespace InvariantsUniversality.LevelDivision
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev TorsionValues (X : Type u) := X →₀ RationalCircle
abbrev AmbientDivisible (X : Type u) := X →₀ (ℚ × RationalCircle)

theorem nsmul_zero_of_dvd_here {A : Type u} [AddMonoid A] {m n : ℕ}
    {x : A} (h : m • x = 0) (hmn : m ∣ n) : n • x = 0 := by
  obtain ⟨q, rfl⟩ := hmn
  rw [Nat.mul_comm, mul_smul, h, smul_zero]

def ambientTorsion (X : Type u) : AddSubgroup (AmbientDivisible X) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ n • a = 0}
  zero_mem' := ⟨1, Nat.one_pos, nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [nsmul_add, nsmul_zero_of_dvd_here hx (dvd_mul_right m n),
      nsmul_zero_of_dvd_here hy (dvd_mul_left n m), add_zero]
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩

theorem circle_addOrderOf_positive (x : RationalCircle) : 0 < addOrderOf x := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  have h : addOrderOf ((q : ℚ) : RationalCircle) = q.den := by
    simpa only [Rat.cast_id, mul_one] using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q))
  change 0 < addOrderOf (q : RationalCircle)
  rw [h]
  exact q.pos

theorem torsionValues_have_order {X : Type u} (f : TorsionValues X) :
    ∃ n : ℕ, 0 < n ∧ n • f = 0 := by
  classical
  let n := ∏ x ∈ f.support, addOrderOf (f x)
  have hn : 0 < n := Finset.prod_pos (fun x _ => circle_addOrderOf_positive (f x))
  refine ⟨n, hn, ?_⟩
  ext i
  rw [Finsupp.smul_apply, Finsupp.zero_apply]
  by_cases hi : i ∈ f.support
  · exact nsmul_zero_of_dvd_here (addOrderOf_nsmul_eq_zero _) (Finset.dvd_prod_of_mem _ hi)
  · rw [Finsupp.notMem_support_iff.mp hi, nsmul_zero]

def embedTorsion {X : Type u} : TorsionValues X →+ AmbientDivisible X :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.inr ℚ RationalCircle)

def projectTorsion {X : Type u} : AmbientDivisible X →+ TorsionValues X :=
  Finsupp.mapRange.addMonoidHom (AddMonoidHom.snd ℚ RationalCircle)

@[simp] theorem embedTorsion_apply {X : Type u} (f : TorsionValues X) (x : X) :
    embedTorsion f x = (0, f x) := by
  rw [embedTorsion, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply]
  rfl

@[simp] theorem projectTorsion_apply {X : Type u} (f : AmbientDivisible X) (x : X) :
    projectTorsion f x = (f x).2 := by
  rw [projectTorsion, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply]
  rfl

/-- Exact identification of the printed torsion group D_t with the
finite-support rational-circle coordinates. -/
def torsionValues_equiv_ambientTorsion (X : Type u) :
    TorsionValues X ≃+ ambientTorsion X := by
  let f := (embedTorsion (X := X)).codRestrict (ambientTorsion X) (fun a => by
    obtain ⟨n, hn, ha⟩ := torsionValues_have_order a
    exact ⟨n, hn, by rw [← map_nsmul, ha, map_zero]⟩)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hab := congrArg (fun z : ambientTorsion X => projectTorsion z.val) h
    ext i
    have hi := congrArg (fun z : TorsionValues X => z i) hab
    change projectTorsion (embedTorsion a) i = projectTorsion (embedTorsion b) i at hi
    simpa only [projectTorsion_apply, embedTorsion_apply] using hi
  · intro a
    obtain ⟨n, hn, h⟩ := a.property
    refine ⟨projectTorsion a.val, Subtype.ext ?_⟩
    apply Finsupp.ext
    intro i
    change embedTorsion (projectTorsion a.val) i = a.val i
    rw [embedTorsion_apply, projectTorsion_apply]
    refine Prod.ext ?_ rfl
    have heq := congrArg (fun f : AmbientDivisible X => (f i).1) h
    change (n • (a.val i)).1 = 0 at heq
    change (n : ℚ) * (a.val i).1 = 0 at heq
    exact ((mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hn.ne')).symm

def circleRoot (d : ℕ) (a : RationalCircle) : RationalCircle := by
  classical
  exact if a = 0 then 0 else DivisibleBy.div a (d : ℤ)

@[simp] theorem circleRoot_zero (d : ℕ) : circleRoot d 0 = 0 := by
  classical
  simp [circleRoot]

theorem circleRoot_spec {d : ℕ} (hd : 0 < d) (a : RationalCircle) : d • circleRoot d a = a := by
  classical
  by_cases h : a = 0
  · simp [h]
  · rw [show circleRoot d a = DivisibleBy.div a (d : ℤ) by simp [circleRoot, h], ← natCast_zsmul]
    exact DivisibleBy.div_cancel a (by exact_mod_cast hd.ne')

def coordinateRoot {X : Type u} (d : ℕ) (x : TorsionValues X) : TorsionValues X :=
  Finsupp.mapRange (circleRoot d) (circleRoot_zero d) x

@[simp] theorem coordinateRoot_apply {X : Type u} (d : ℕ) (a : TorsionValues X) (i : X) :
    coordinateRoot d a i = circleRoot d (a i) :=
  Finsupp.mapRange_apply

theorem coordinateRoot_spec {X : Type u} {d : ℕ} (hd : 0 < d) (a : TorsionValues X) :
    d • coordinateRoot d a = a := by
  ext i
  rw [Finsupp.smul_apply, coordinateRoot_apply, circleRoot_spec hd]

theorem coordinateRoot_level {X : Type u} {d m : ℕ} (hd : 0 < d)
    {a : TorsionValues X} (ha : m • a = 0) : (m * d) • coordinateRoot d a = 0 := by
  rw [mul_smul, coordinateRoot_spec hd, ha]

end
end InvariantsUniversality.LevelDivision

#print axioms InvariantsUniversality.LevelDivision.torsionValues_equiv_ambientTorsion
#print axioms InvariantsUniversality.LevelDivision.coordinateRoot_spec

module
public import ShkarinCircleBasisExact
public import Mathlib.Algebra.Group.Finsupp

@[expose] public section
open scoped Classical Cardinal Topology
namespace IU.Root.Ch17.JointGroups
noncomputable section

def shkRawCoord (i : ShkarinGood) : ℝ →ₗ[ℚ] ℚ :=
  (Finsupp.lapply i.val).comp shkarinBasis.repr.toLinearMap

@[simp] theorem shkRawCoord_one (i : ShkarinGood) : shkRawCoord i 1 = 0 := i.property

theorem shkRawCoord_basis (i j : ShkarinGood) :
    shkRawCoord i (shkarinBasis j.val) = if j = i then 1 else 0 := by
  change shkarinBasis.repr (shkarinBasis j.val) i.val = _
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  by_cases he : j = i
  · simp [he]
  · simp [he,show j.val ≠ i.val from fun h => he (Subtype.ext h)]

theorem shkRawCoord_basis_plus (i j : ShkarinGood) (q : ℚ) :
    shkRawCoord i (shkarinBasis j.val + (q : ℝ)) = if j = i then 1 else 0 := by
  have hq : (q : ℝ) = q • (1 : ℝ) := by simp
  rw [map_add,shkRawCoord_basis,hq,map_smul,shkRawCoord_one,smul_zero,add_zero]

def shkCircleCoord (i : ShkarinGood) : UnitAddCircle →+ ℚ :=
  QuotientAddGroup.lift _ (shkRawCoord i).toAddMonoidHom (by
    intro x hx
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change shkRawCoord i (n • (1 : ℝ)) = 0
    rw [map_zsmul,shkRawCoord_one,zsmul_zero])

theorem shkCircleCoord_on (i : ShkarinGood) (x : ℝ) :
    shkCircleCoord i (x : UnitAddCircle) = shkRawCoord i x := rfl

def shkCircleGenerator (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) (i : ShkarinGood) :
    ShkarinAmbient := (((shkarinBasis i.val + (q i : ℝ) : ℝ) : UnitAddCircle),v i)

def shkCircleFreeHom (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) :
    (ShkarinGood →₀ ℤ) →+ ShkarinAmbient :=
  (Finsupp.linearCombination ℤ (shkCircleGenerator q v)).toAddMonoidHom

theorem shkCircleFreeHom_single (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2)
    (i : ShkarinGood) (n : ℤ) :
    shkCircleFreeHom q v (Finsupp.single i n) = n • shkCircleGenerator q v i :=
  Finsupp.linearCombination_single _ n i

theorem shkCircleFreeHom_coord (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2)
    (i : ShkarinGood) (z : ShkarinGood →₀ ℤ) :
    shkCircleCoord i (shkCircleFreeHom q v z).1 = (z i : ℚ) := by
  let h := (shkCircleCoord i).comp ((AddMonoidHom.fst _ _).comp (shkCircleFreeHom q v))
  let k := (Int.castAddHom ℚ).comp (Finsupp.applyAddHom i)
  have he : h = k := by
    apply Finsupp.addHom_ext
    intro j n
    change shkCircleCoord i (shkCircleFreeHom q v (Finsupp.single j n)).1 = ((Finsupp.single j n) i : ℚ)
    rw [shkCircleFreeHom_single]
    change shkCircleCoord i (n • (shkCircleGenerator q v j).1) = _
    rw [map_zsmul]
    change n • shkCircleCoord i ((shkarinBasis j.val + (q j : ℝ) : ℝ) : UnitAddCircle) = _
    rw [shkCircleCoord_on,shkRawCoord_basis_plus,Finsupp.single_apply]
    split <;> simp_all
  exact congrArg (fun f : (ShkarinGood →₀ ℤ) →+ ℚ => f z) he

theorem shkCircleFreeHom_injective (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) :
    Function.Injective (shkCircleFreeHom q v) := by
  intro x y h
  apply Finsupp.ext
  intro i
  have hh := congrArg (fun p : ShkarinAmbient => shkCircleCoord i p.1) h
  rw [shkCircleFreeHom_coord,shkCircleFreeHom_coord] at hh
  exact Int.cast_inj.mp hh

def shkCircleGuest (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) : AddSubgroup ShkarinAmbient :=
  (shkCircleFreeHom q v).range

def shkCircleGuest_free (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) :
    (ShkarinGood →₀ ℤ) ≃+ shkCircleGuest q v :=
  AddMonoidHom.ofInjective (shkCircleFreeHom_injective q v)

theorem shkCircleGenerator_mem (q : ShkarinGood → ℚ) (v : ShkarinGood → ZMod 2) (i : ShkarinGood) :
    shkCircleGenerator q v i ∈ shkCircleGuest q v :=
  ⟨Finsupp.single i 1,(shkCircleFreeHom_single q v i 1).trans (one_zsmul _)⟩

#print axioms shkCircleGuest_free
end
end IU.Root.Ch17.JointGroups

module
public import WeightedLaurentBranch15
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
@[expose] public section
noncomputable section
open HahnSeries IsDiscreteValuationRing
namespace EAC.ResultI.Weighted15
variable {R L:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]

/-- Domination by the physical Laurent branch on a normalized height-one
local ring forces the physical parameter to be a uniformizer and identifies
the valuations on every nonzero row in that local ring. -/
theorem normalized_parameter (φ:R→+*HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) (t:R) (order:(φ t).orderTop=1) :
    Irreducible t ∧ ∀x:R,x≠0 → ∃m:ℕ,
      IsDiscreteValuationRing.addVal R x=m ∧ (φ x).orderTop=((m:ℤ):WithTop ℤ) := by
  let v : AddValuation R (WithTop ℤ) := (HahnSeries.addVal ℤ L).comap φ
  have hv (a:R) : v a=(φ a).orderTop := HahnSeries.addVal_apply
  have rv (a:R) : 0≤v a := reg a
  have vu (u:Rˣ) : v (u:R)=0 := by
    apply le_antisymm _ (rv _)
    have h : v (u:R)+v ((u⁻¹:Rˣ):R)=0 := by rw [←v.map_mul];simp
    exact (le_add_of_nonneg_right (rv _)).trans h.le
  have tn : t≠0 := by rintro rfl; simp at order
  obtain ⟨π,irr⟩:=IsDiscreteValuationRing.exists_irreducible R
  have pn : φ π ≠ 0 := fun h=>irr.ne_zero (inj (h.trans (map_zero _).symm))
  have vp : v π=((φ π).order:WithTop ℤ) := (order_eq_orderTop_of_ne_zero pn).symm
  have pr : 0≤(φ π).order := (zero_le_orderTop_iff.mp (reg π))
  obtain ⟨k,hk⟩:=Int.eq_ofNat_of_zero_le pr
  have vpk : v π=((k:ℤ):WithTop ℤ) := by rw [vp,hk]
  obtain ⟨m,u,rep⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible tn irr
  have hp : v t=m • ((k:ℤ):WithTop ℤ) := by rw [rep,v.map_mul,vu,v.map_pow,vpk,zero_add]
  have e : ((m*k:ℕ):ℤ)=1 := by
    apply WithTop.coe_inj.mp
    calc
      (((m*k:ℕ):ℤ):WithTop ℤ) = m • ((k:ℤ):WithTop ℤ) := by norm_cast
      _ = v t := hp.symm
      _ = 1 := order
  have hm : m*k=1 := by exact_mod_cast e
  have em := Nat.eq_one_of_mul_eq_one_right hm
  have it : Irreducible t := by
    rw [rep,em,pow_one,irreducible_isUnit_mul u.isUnit]; exact irr
  refine ⟨it,?_⟩
  intro x xn
  obtain ⟨j,w,ex⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible xn it
  refine ⟨j,IsDiscreteValuationRing.addVal_def x w it j ex,?_⟩
  rw [←hv,ex,v.map_mul,vu,v.map_pow,zero_add,show v t=1 from order,nsmul_one]
  norm_cast

end EAC.ResultI.Weighted15
end

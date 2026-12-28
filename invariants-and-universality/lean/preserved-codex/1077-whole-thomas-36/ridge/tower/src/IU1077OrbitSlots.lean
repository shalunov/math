import IU1077PrimeOrbit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {x y : G}

abbrev Slots (x : G) := (G ⧸ zpowers x) × {z : zpowers x // z ≠ 1}
def slot (x : G) (s : Slots x) : {z : G // z ≠ 1} :=
  ⟨MulAut.conj s.1.out s.2.val.val,fun e => s.2.property (Subtype.ext
    ((MulAut.conj s.1.out).injective (e.trans (map_one _).symm)))⟩

theorem slot_member {z : G} (nz : z ≠ 1) (m : ∃ u : G, MulAut.conj u z ∈ zpowers x) :
    (⟨z,nz⟩ : {z : G // z ≠ 1}) ∈ range (slot x) := by
  obtain ⟨u,hu⟩ := m
  let c : G ⧸ zpowers x := QuotientGroup.mk u⁻¹
  have v : c.out⁻¹*u⁻¹ ∈ zpowers x := QuotientGroup.eq.mp (Quotient.out_eq c)
  have h : MulAut.conj c.out⁻¹ z ∈ zpowers x := by
    have e : Commute (c.out⁻¹*u⁻¹) (MulAut.conj u z) := by
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp v
      obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hu
      rw [← hi,← hj]
      exact ((Commute.refl _).zpow_left i).zpow_right j
    have k : MulAut.conj (c.out⁻¹*u⁻¹) (MulAut.conj u z) = MulAut.conj u z :=
      mul_inv_eq_iff_eq_mul.mpr e
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel_right] at k
    rwa [k]
  let v' : zpowers x := ⟨_,h⟩
  have n : v' ≠ 1 := fun r => nz ((MulAut.conj c.out⁻¹).injective
    ((congrArg Subtype.val r).trans (map_one _).symm))
  refine ⟨(c,⟨v',n⟩),Subtype.ext ?_⟩
  change MulAut.conj c.out (MulAut.conj c.out⁻¹ z) = z
  rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem slot_inj (h : PrimeOrbit x) : Injective (slot x) := by
  rintro ⟨c,u⟩ ⟨d,v⟩ e
  have k : MulAut.conj c.out u.val.val = MulAut.conj d.out v.val.val := congrArg Subtype.val e
  have t : MulAut.conj (d.out⁻¹*c.out) u.val.val = v.val.val := by
    rw [map_mul,MulAut.mul_apply,k,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  have n : u.val.val ≠ 1 := fun f => u.property (Subtype.ext f)
  have m : d.out⁻¹*c.out ∈ zpowers x := by
    obtain ⟨_,eq⟩ := h.eq_power u.val.property n
    apply eq.le
    apply (h.power u.val.property n).rigid
    rw [t]
    exact eq.ge v.val.property
  have q : d = c := (Quotient.out_eq d).symm.trans ((QuotientGroup.eq.mpr m).trans
    (Quotient.out_eq c))
  subst d
  have r : u = v := Subtype.ext (Subtype.ext ((MulAut.conj c.out).injective k))
  rw [r]

end
end IU1077.Alphabet

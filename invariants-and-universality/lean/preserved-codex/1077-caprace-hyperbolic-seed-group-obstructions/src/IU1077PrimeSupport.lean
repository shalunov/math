import IU1077PrimeLog
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

local instance : Fact (P.p.val.Prime) := ⟨P.p.property⟩
variable (hr : Injective (read P.relator))
include hr

theorem log_pure {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1)) (i : P.Label) :
    P.modLog (Presentation.q P.limitMap (spell A)) i = if i = P.pure ha then 1 else 0 := by
  have e : P.intLog (Presentation.q P.limitMap (spell A)) =
      Multiplicative.ofAdd (Finsupp.single (P.pure ha) (1:ℤ)) := by
    apply hr
    rw [log_spec,read_single,zpow_one]
    exact Subtype.ext (P.pure_pow ha)
  rw [modLog,e]
  by_cases h : i = P.pure ha
  · simp [h]
  simp [h]

theorem log_axis {u : P.Ext} (h : P.out u ≠ 1) :
    ∃ i : P.Label, P.modLog u i ≠ 0 ∧ ∀ j, j ≠ i → P.modLog u j = 0 := by
  rcases P.represent (P.out u) with e|⟨k,A,ha,v,z,hv⟩
  · exact (h e).elim
  have nz : (z : P.Fr) ≠ 0 := by
    intro hz
    obtain ⟨r,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    apply h
    rw [hv,e,zpow_mul,zpow_natCast,P.exponent,one_zpow,mul_one,mul_inv_cancel]
  obtain ⟨w,rfl⟩ := proj_onto P.limitMap (QuotientGroup.mk'_surjective _) v
  let y := Presentation.q P.limitMap (spell A)
  have he : P.out u = P.out (w*y^z*w⁻¹) := by
    rw [map_mul,map_mul,map_zpow,map_inv]
    exact hv
  have formula (j) : P.modLog u j = z * (if j = P.pure ha then 1 else 0) := by
    rw [P.log_over hr he,P.log_conj hr,P.log_zpow hr]
    exact congrArg ((z : P.Fr) * ·) (P.log_pure hr ha j)
  exact ⟨P.pure ha,by rw [formula,ite_eq_left rfl,mul_one]; exact nz,
    fun j hj => by rw [formula,ite_eq_right hj,mul_zero]⟩

theorem log_kernel (u : P.Ext) : P.out u = 1 ↔ ∀ i, P.modLog u i = 0 := by
  constructor
  · intro he i
    exact (P.log_over hr (he.trans (map_one P.out).symm) i).trans (P.log_one hr i)
  intro h
  by_contra hn
  obtain ⟨i,ne,_⟩ := P.log_axis hr hn
  exact ne (h i)

theorem central_free {u : P.Ext} (h : P.out u = 1) {n : ℕ} (hn : 0 < n)
    (he : u^n = 1) : u = 1 := by
  obtain ⟨w,hw⟩ := read_onto P.relator ⟨u,MonoidHom.mem_ker.mpr h⟩
  have e : w^n = 1 := by
    apply hr
    rw [map_pow,hw,map_one]
    exact Subtype.ext he
  have hzero : w = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    have t := congrArg (fun y : Tags P.Label => y.toAdd i) e
    simp only [toAdd_pow,toAdd_one,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.zero_apply] at t ⊢
    exact (mul_eq_zero.mp t).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  rw [hzero,map_one] at hw
  exact congrArg Subtype.val hw.symm

theorem no_relator_torsion {u : P.Ext} (h : IsOfFinOrder u) : u = 1 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have t := P.central_free hr (u := u^P.p.val)
    (by rw [map_pow,P.exponent]) hn (by rw [pow_right_comm,he,one_pow])
  have ho : P.out u = 1 := by
    apply (P.log_kernel hr u).mpr
    have e : P.intLog u = 1 := hr (by rw [log_spec,map_one]; exact Subtype.ext t)
    intro i
    simp [modLog,e]
  exact P.central_free hr ho hn he

theorem lift_commute {u v : P.Ext} (h : Commute (P.out u) (P.out v)) :
    Commute u v := by
  let w := u*v*u⁻¹*v⁻¹
  have hw : P.out w = 1 := by
    unfold w
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,h.eq,mul_inv_cancel_right,mul_inv_cancel]
  have hc : Commute w v := (show Commute v w from
    mem_center_iff.mp (central P.limitMap (MonoidHom.mem_ker.mpr hw)) v).symm
  have he : (w*v)^P.p.val = v^P.p.val := by
    unfold w
    rw [inv_mul_cancel_right,conj_pow,(P.cen _ _).eq,mul_inv_cancel_right]
  rw [hc.mul_pow] at he
  have e := P.central_free hr hw P.p.property.pos (mul_right_cancel (he.trans (one_mul _).symm))
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)

end
end IU1077.Graded.Parameters

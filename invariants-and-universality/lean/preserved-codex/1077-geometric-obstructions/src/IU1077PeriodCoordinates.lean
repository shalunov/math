import IU1077GradedPerfect
set_option autoImplicit false
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Subgroup Function
variable (P : Parameters)

def pure {k : ℕ} {A : Word} (h : A ∈ periods (P.q k) (k+1)) : P.Label :=
  ⟨(A,none),k+1,by rw [catalog]; exact Or.inr ⟨h,trivial⟩⟩

theorem pure_pow {k : ℕ} {A : Word} (h : A ∈ periods (P.q k) (k+1)) :
    (Presentation.q P.limitMap (spell A))^P.p.val = (rel P.relator (P.pure h)).val := by
  rw [← map_pow,← P.first_word]
  rfl

abbrev Ext := Presentation.E P.limitMap
abbrev out := Presentation.proj P.limitMap

/-- Two lifts of the same element differ by a product of relators.
Their p-th powers therefore have equal integral coordinates modulo p
whenever the relator map is injective. -/
theorem discrepancy (u v : P.Ext) (h : P.out u = P.out v) :
    ∃ w : Tags P.Label,
      u^P.p.val = (read P.relator w).val ^ P.p.val * v^P.p.val := by
  have hz : u*v⁻¹ ∈ R P.limitMap :=
    MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv]; exact mul_inv_eq_one.mpr h)
  obtain ⟨w,hw⟩ := read_onto P.relator ⟨_,hz⟩
  have hc : Commute (u*v⁻¹) v := (mem_center_iff.mp (central P.limitMap hz) v).symm
  refine ⟨w,?_⟩
  rw [hw]
  change _ = (u*v⁻¹)^P.p.val * _
  rw [← hc.mul_pow,inv_mul_cancel_right]

theorem conjugate_coordinates {k l : ℕ} {A B : Word}
    (ha : A ∈ periods (P.q k) (k+1)) (hb : B ∈ periods (P.q l) (l+1))
    (m : ℤ) (h : IsConj (value P.limitMap A) (value P.limitMap B ^ m)) :
    ∃ w : Tags P.Label, rel P.relator (P.pure ha) =
      (read P.relator w)^P.p.val * (rel P.relator (P.pure hb))^m := by
  obtain ⟨x,hx⟩ := isConj_iff.mp h
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (N P.relator) x
  let f := Presentation.q P.limitMap
  let u := f g * f (spell A) * (f g)⁻¹
  let v := f (spell B)^m
  have he : P.out u = P.out v := by
    unfold u v
    rw [map_mul,map_mul,map_inv,map_zpow]
    exact hx
  obtain ⟨w,hw⟩ := P.discrepancy u v he
  have hu : u^P.p.val = (rel P.relator (P.pure ha)).val := by
    dsimp only [u,f]
    rw [conj_pow,P.pure_pow ha]
    have hc := mem_center_iff.mp (central P.limitMap (rel P.relator (P.pure ha)).property) (f g)
    rw [hc,mul_inv_cancel_right]
  have hv : v^P.p.val = (rel P.relator (P.pure hb)).val^m := by
    dsimp only [v,f]
    rw [← zpow_natCast,zpow_comm,zpow_natCast,P.pure_pow hb]
  rw [hu,hv] at hw
  exact ⟨w,Subtype.ext hw⟩

theorem coordinate_constraint {i j : P.Label} {m : ℤ}
    (hr : Injective (read P.relator)) {w : Tags P.Label}
    (he : rel P.relator i = (read P.relator w)^P.p.val * (rel P.relator j)^m) :
    i = j ∧ (P.p.val:ℤ) ∣ 1-m := by
  classical
  have hh : Multiplicative.ofAdd (Finsupp.single i (1:ℤ)) =
      w^P.p.val * Multiplicative.ofAdd (Finsupp.single j m) :=
    hr (by rw [read_single,zpow_one,map_mul,map_pow,read_single]; exact he)
  have hc := congrArg (fun z : Tags P.Label => z.toAdd i) hh
  simp only [toAdd_ofAdd,Finsupp.single_eq_same,toAdd_mul,toAdd_pow,Finsupp.add_apply,
    Finsupp.smul_apply,nsmul_eq_mul] at hc
  have hij : i = j := by
    by_contra hn
    rw [Finsupp.single_eq_of_ne hn,add_zero] at hc
    have hd : (P.p.val:ℤ) ∣ 1 := ⟨_,hc⟩
    exact P.p.property.not_dvd_one ((Int.natCast_dvd).mp hd)
  subst j
  rw [Finsupp.single_eq_same] at hc
  exact ⟨rfl,_,sub_eq_of_eq_add hc⟩

end
end IU1077.Graded.Parameters

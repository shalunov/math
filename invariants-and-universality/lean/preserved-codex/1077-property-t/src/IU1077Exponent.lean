import IU1077RankOmega
import Mathlib.GroupTheory.Abelianization.Defs

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Presentation
noncomputable section
open Function Subgroup Integral
abbrev x : F₂ := FreeGroup.of 0
abbrev y : F₂ := FreeGroup.of 1

def weight : F₂ →* Plane := FreeGroup.lift fun i =>
  if i = (0 : Fin 2) then Multiplicative.ofAdd (1,0) else Multiplicative.ofAdd (0,1)

theorem weight_x : weight x = Multiplicative.ofAdd (1,0) :=
  FreeGroup.lift_apply_of.trans (ite_eq_left rfl)

theorem weight_y : weight y = Multiplicative.ofAdd (0,1) :=
  FreeGroup.lift_apply_of.trans (ite_eq_right (by decide))

def fromPlane : Plane →* Abelianization F₂ where
  toFun z := Abelianization.of x ^ z.toAdd.1 * Abelianization.of y ^ z.toAdd.2
  map_one' := by simp
  map_mul' a b := by simp [zpow_add,mul_mul_mul_comm]

theorem read_weight : fromPlane.comp weight = Abelianization.of := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change fromPlane (weight x) = _
    rw [weight_x]
    simp [fromPlane,x]
  change fromPlane (weight y) = _
  rw [weight_y]
  simp [fromPlane,y]

theorem weight_ker : weight.ker = _root_.commutator F₂ := by
  apply le_antisymm
  · intro a ha
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,← read_weight,
      MonoidHom.comp_apply,MonoidHom.mem_ker.mp ha,map_one]
  apply commutator_le.mpr
  intro a _ b _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

theorem weight_onto : Surjective weight := by
  intro z
  refine ⟨x ^ z.toAdd.1 * y ^ z.toAdd.2,?_⟩
  rw [map_mul,map_zpow,map_zpow,weight_x,weight_y]
  apply Multiplicative.toAdd.injective
  ext <;> simp

variable {J : Type} [Group J] (p : F₂ →* J)
def C := ⁅(⊤ : Subgroup F₂),p.ker⁆
instance c_normal : (C p).Normal := by unfold C; infer_instance
theorem c_le : C p ≤ p.ker := commutator_le_right _ _
theorem c_le_weight : C p ≤ weight.ker := by
  rw [weight_ker]
  exact commutator_mono le_top le_top

abbrev E := F₂ ⧸ C p
def proj : E p →* J := QuotientGroup.lift _ p (c_le p)
abbrev q : F₂ →* E p := QuotientGroup.mk' (C p)
abbrev R := (proj p).ker
def exponent : E p →* Plane := QuotientGroup.lift _ weight (c_le_weight p)
def restricted : R p →* Plane := (exponent p).comp (R p).subtype

theorem central : R p ≤ center (E p) := by
  intro z hz
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (C p) z
  have ha : a ∈ p.ker := MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz)
  apply mem_center_iff.mpr
  intro g
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (C p) g
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator (mem_top _) ha)

theorem derived_image {A B : Type} [Group A] [Group B] {f : A →* B}
    (hf : Surjective f) : (_root_.commutator A).map f = _root_.commutator B := by
  unfold _root_.commutator
  rw [map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr hf]

theorem exp_ker : (exponent p).ker = _root_.commutator (E p) := by
  rw [← derived_image (QuotientGroup.mk'_surjective (C p)),← weight_ker]
  ext z
  constructor
  · obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (C p) z
    intro hz
    exact mem_map.mpr ⟨w,MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz),rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hw)

theorem restricted_onto [Group.IsPerfect J] (hp : Surjective p) :
    Surjective (restricted p) := by
  intro z
  obtain ⟨a,ha⟩ := weight_onto z
  have hd : p a ∈ (_root_.commutator F₂).map p := by
    rw [derived_image hp]
    exact Group.IsPerfect.mem_commutator
  obtain ⟨b,hb,he⟩ := mem_map.mp hd
  have h : q p (a * b⁻¹) ∈ R p := by
    apply MonoidHom.mem_ker.mpr
    change p (a * b⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨⟨_,h⟩,?_⟩
  change weight (a*b⁻¹) = z
  rw [← weight_ker] at hb
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp hb,inv_one,mul_one,ha]

end
end IU1077.Presentation

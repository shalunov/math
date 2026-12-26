module
public import IU156Conjugation
public import IU157Glue
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-! A central quotient of three copies of a group. It identifies the two
copies of each central increment with the same increment in the third
coordinate, and is injective in each coordinate separately. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

theorem group_models_prod {E : Set (GroupWord × GroupWord)} {G H : Type u}
    [Group G] [Group H] (hG : GroupModels E G) (hH : GroupModels E H) :
    GroupModels E (G × H) := by
  intro e he v
  have hp {A : Type u} [Group A] (m : G × H →* A) (h : GroupModels E A) :
      m (e.1.eval v) = m (e.2.eval v) := by
    rw [GroupWord.eval_map,GroupWord.eval_map]
    exact h e he _
  exact Prod.ext (hp (MonoidHom.fst _ _) hG) (hp (MonoidHom.snd _ _) hH)

namespace GroupGlue

def kernel (G : Type u) [Group G] : Subgroup (G × G × G) where
  carrier := {x | x.1 ∈ Subgroup.center G ∧ x.2.1 ∈ Subgroup.center G ∧ x.1 * x.2.1 = x.2.2}
  one_mem' := ⟨Subgroup.one_mem _,Subgroup.one_mem _,one_mul _⟩
  mul_mem' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ ⟨ha,hb,hc⟩ ⟨hd,he,hf⟩
    change a * b = c at hc
    change d * e = f at hf
    subst c f
    exact ⟨Subgroup.mul_mem _ ha hd,Subgroup.mul_mem _ hb he,
      (show Commute d b from Subgroup.mem_center_iff.mp hb d).mul_mul_mul_comm a e⟩
  inv_mem' := by
    rintro ⟨a,b,c⟩ ⟨ha,hb,hc⟩
    change a * b = c at hc
    subst c
    have h : Commute a b := Subgroup.mem_center_iff.mp hb a
    refine ⟨Subgroup.inv_mem _ ha,Subgroup.inv_mem _ hb,?_⟩
    change a⁻¹ * b⁻¹ = (a * b)⁻¹
    rw [mul_inv_rev,h.inv_left.inv_right.eq]

instance kernel_normal (G : Type u) [Group G] : (kernel G).Normal := by
  apply Subgroup.normal_of_le_center
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc⟩
  change a * b = c at hc
  subst c
  rw [Subgroup.center_prod,Subgroup.center_prod]
  exact ⟨ha,hb,Subgroup.mul_mem _ ha hb⟩

abbrev Q (G : Type u) [Group G] := (G × G × G) ⧸ kernel G

variable {G : Type u} [Group G]

def mk : G × G × G →* Q G := QuotientGroup.mk' _

theorem models {E : Set (GroupWord × GroupWord)} (h : GroupModels E G) :
    GroupModels E (Q G) := by
  intro e he v
  choose w hw using fun i => QuotientGroup.mk'_surjective (kernel G) (v i)
  have hv : v = mk ∘ w := (funext hw).symm
  rw [hv,← GroupWord.eval_map,← GroupWord.eval_map]
  exact congrArg mk (group_models_prod h (group_models_prod h h) e he w)

theorem mk_eq_iff (x y z a b c : G) :
    mk (x,y,z) = mk (a,b,c) ↔ x / a ∈ Subgroup.center G ∧ y / b ∈ Subgroup.center G ∧
      (x / a) * (y / b) = z / c :=
  QuotientGroup.eq_iff_div_mem (N := kernel G)

/-- A class-two group has commutative quotient by its center. -/
theorem central_comm (h3 : ∀ x y z : G, ⁅⁅x,y⁆,z⁆ = 1)
    (a b : G ⧸ Subgroup.center G) : a * b = b * a := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ b
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement,
    QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,Subgroup.mem_center_iff]
  exact fun z => (commutatorElement_eq_one_iff_mul_comm.mp (h3 x y z)).symm

end GroupGlue

open GroupGlue in
theorem group_patch {E : Set (GroupWord × GroupWord)} {G : Type u} [Group G]
    (h : GroupModels E G) (h3 : ∀ x y z : G, ⁅⁅x,y⁆,z⁆ = 1) :
    ∃ (B : Type u) (_ : Group B) (R : G → G → G → G → Prop) (q : G → G → G → B),
      GroupModels E B ∧ Patch R q ∧
      (∀ x y z w, R x y z w → R x⁻¹ y⁻¹ z⁻¹ w⁻¹) ∧
      (∀ x y z w x' y' z' w', R x y z w → R x' y' z' w' →
        R (x*x') (y*y') (z*z') (w*w')) ∧ q 1 1 1 = 1 ∧
      (∀ x y z, q (x⁻¹) (y⁻¹) (z⁻¹) = (q x y z)⁻¹) ∧
      ∀ x y z x' y' z', q (x*x') (y*y') (z*z') = q x y z * q x' y' z' := by
  let : CommGroup (G ⧸ Subgroup.center G) := ⟨central_comm h3⟩
  let π := QuotientGroup.mk' (Subgroup.center G)
  let R (x y z w : G) : Prop := π x / π y = π z / π w
  refine ⟨Q G,inferInstance,R,fun x y z => mk (x,y,z),models h,?_,?_,?_,
    map_one mk,fun x y z => map_inv mk (x,y,z),
    fun x y z a b c => map_mul mk (x,y,z) (a,b,c)⟩
  · constructor
    · exact fun _ _ => rfl
    · intro x y
      dsimp only [R]
      rw [div_self',div_self']
    · intro x y z w t a h₁ h₂
      have he : π x = π t := div_left_inj.mp (h₁.trans h₂.symm)
      have hxt : x / t ∈ Subgroup.center G := QuotientGroup.eq_iff_div_mem.mp he
      constructor <;> rw [mk_eq_iff,div_self'] <;> simp [hxt]
    · intro x t a b
      constructor <;> intro he <;> have he' := ((mk_eq_iff _ _ _ _ _ _).mp he).2.2 <;>
        simpa [div_eq_one] using he'
  · intro x y z w he
    dsimp only [R] at he ⊢
    rw [map_inv,map_inv,map_inv,map_inv,inv_div_inv,inv_div_inv,← inv_div,he,inv_div]
  · intro x y z w a b c d he hf
    dsimp only [R] at he hf ⊢
    rw [map_mul,map_mul,map_mul,map_mul,← div_mul_div_comm,← div_mul_div_comm,he,hf]

#print axioms group_models_prod
#print axioms group_patch
end IU.Root.Ch17.JointGroups.Boundary.Olive

import IU1077Algebra

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077
noncomputable section
open Subgroup Function

variable {A B J : Type} [Group A] [Group B] [Group J]

theorem simple_perfect [Infinite J] [IsSimpleGroup J] : Group.IsPerfect J := by
  apply Group.isPerfect_def.mpr
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator J) with h|h
  · have he : center J = ⊤ := by
      refine (center J).eq_top_iff'.mpr (fun z => mem_center_iff.mpr fun x => ?_)
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have hg : ⁅x,z⁆ ∈ _root_.commutator J :=
        Subgroup.commutator_mem_commutator (mem_top x) (mem_top z)
      rw [h,mem_bot] at hg
      exact hg
    exact (bot_ne_top (α := Subgroup J) ((simple_center J).symm.trans he)).elim
  exact h

/-- Commutators do not depend on the choice of lifts through a central extension. -/
theorem same_bracket (p : A →* B) (hc : p.ker ≤ center A)
    {x y a b : A} (ha : p x = p a) (hb : p y = p b) : ⁅x,y⁆ = ⁅a,b⁆ := by
  have h₁ : a⁻¹*x ∈ center A := hc (MonoidHom.mem_ker.mpr (by
    rw [map_mul, map_inv, ha, inv_mul_cancel]))
  have h₂ : b⁻¹*y ∈ center A := hc (MonoidHom.mem_ker.mpr (by
    rw [map_mul, map_inv, hb, inv_mul_cancel]))
  calc
    _ = ⁅a * (a⁻¹*x), b * (b⁻¹*y)⁆ := by rw [mul_inv_cancel_left, mul_inv_cancel_left]
    _ = _ := by
      rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp h₁ _).symm,
        mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp h₂ _),
        mul_one, mul_inv_cancel_right]

namespace Cover

def eval (J : Type) [Group J] : FreeGroup J →* J := FreeGroup.lift id

def relations (J : Type) [Group J] : Subgroup (FreeGroup J) :=
  ⁅(⊤ : Subgroup (FreeGroup J)),(eval J).ker⁆

instance (J : Type) [Group J] : (relations J).Normal := by unfold relations; infer_instance

abbrev E (J : Type) [Group J] := FreeGroup J ⧸ relations J

theorem rel_le (J : Type) [Group J] : relations J ≤ (eval J).ker := by
  apply commutator_le.mpr
  intro x _ y hy
  rw [MonoidHom.mem_ker, map_commutatorElement, MonoidHom.mem_ker.mp hy,
    commutatorElement_def]
  simp

def toBase (J : Type) [Group J] : E J →* J :=
  QuotientGroup.lift _ _ (rel_le J)

theorem toBase_onto : Surjective (toBase J) :=
  fun j => ⟨QuotientGroup.mk' _ (FreeGroup.of j), FreeGroup.lift_apply_of (f := id)⟩

theorem toBase_central : (toBase J).ker ≤ center (E J) := by
  intro z hz
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (relations J) z
  apply mem_center_iff.mpr
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (relations J) x
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (commutator_mem_commutator (mem_top u)
      (show w ∈ (eval J).ker from MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz)))

abbrev U (J : Type) [Group J] := ↥(_root_.commutator (E J))

def π (J : Type) [Group J] : U J →* J :=
  (toBase J).comp (_root_.commutator (E J)).subtype

theorem central : (π J).ker ≤ center (U J) := by
  intro z hz
  apply mem_center_iff.mpr
  intro u
  have h : z.val ∈ center (E J) := toBase_central
    (MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz))
  exact Subtype.ext (mem_center_iff.mp h u.val)

theorem onto [Group.IsPerfect J] : Surjective (π J) := by
  have hm : (_root_.commutator (E J)).map (toBase J) = ⊤ := by
    change Subgroup.map (toBase J) ⁅(⊤ : Subgroup (E J)),(⊤ : Subgroup (E J))⁆ = ⊤
    rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr toBase_onto]
    exact Group.isPerfect_def.mp inferInstance
  intro j
  have hj : j ∈ (_root_.commutator (E J)).map (toBase J) := by rw [hm]; trivial
  obtain ⟨u,hu,he⟩ := mem_map.mp hj
  exact ⟨⟨u,hu⟩,he⟩

theorem perfect [Group.IsPerfect J] : Group.IsPerfect (U J) := by
  apply Subgroup.isPerfect_iff.mpr
  refine le_antisymm (commutator_mono le_top le_top) ?_
  apply commutator_le.mpr
  intro a _ b _
  obtain ⟨x,hx⟩ := onto (toBase J a)
  obtain ⟨y,hy⟩ := onto (toBase J b)
  rw [same_bracket (toBase J) toBase_central (a := x.val) (b := y.val) hx.symm hy.symm]
  exact commutator_mem_commutator x.property y.property

theorem kernel [Group.IsPerfect J] (hc : center J = ⊥) :
    (π J).ker = center (U J) := by
  refine le_antisymm central ?_
  intro x hx
  have h : π J x ∈ center J := map_center_le_center onto (mem_map.mpr ⟨x,hx,rfl⟩)
  rw [hc,mem_bot] at h
  exact MonoidHom.mem_ker.mpr h

theorem fg [Group.IsPerfect J] [Group.FG J] : Group.FG (U J) := by
  have : Group.IsPerfect (U J) := perfect
  exact perfect_lifts (π J) onto central

/-- The derived group of F/[F,R] is the universal perfect central extension. -/
theorem universal [Group.IsPerfect J] (p : B →* J) (hp : Surjective p)
    (hc : p.ker ≤ center B) : ∃! f : U J →* B, p.comp f = π J := by
  let k : FreeGroup J →* B := FreeGroup.lift (surjInv hp)
  have hk : p.comp k = eval J := by
    apply FreeGroup.ext_hom
    intro j
    simp only [k, eval, MonoidHom.comp_apply, FreeGroup.lift_apply_of, surjInv_eq, id_eq]
  have hr : relations J ≤ k.ker := by
    apply commutator_le.mpr
    intro x _ y hy
    have hy' : k y ∈ p.ker := by
      rw [← hk] at hy
      exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hy)
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (hc hy') _
  let f := (QuotientGroup.lift _ k hr).comp (_root_.commutator (E J)).subtype
  have hf : p.comp f = π J := by
    apply MonoidHom.ext
    intro z
    change p ((QuotientGroup.lift _ k hr) z.val) = toBase J z.val
    obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective (relations J) z.val
    rw [← hw]
    exact DFunLike.congr_fun hk w
  refine ⟨f,hf,?_⟩
  intro g hg
  have he (z : U J) : p (g z) = p (f z) := DFunLike.congr_fun (hg.trans hf.symm) z
  have h : _root_.commutator (U J) ≤ g.eqLocus f := by
    apply commutator_le.mpr
    intro a _ b _
    change g ⁅a,b⁆ = f ⁅a,b⁆
    rw [map_commutatorElement,map_commutatorElement]
    exact same_bracket p hc (he a) (he b)
  have : Group.IsPerfect (U J) := perfect
  exact MonoidHom.ext fun _ => h Group.IsPerfect.mem_commutator

end Cover
end
end IU1077

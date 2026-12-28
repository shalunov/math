import IU1077RelationGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable (D : Ledger L) (x : Seed) (z : FreeCentre)
def enlarge := (normalClosure ({liftRecord D (x,z)} : Set (Extension D))).comap (liftRecord D)

theorem earlier : D.K ≤ enlarge D x z := by
  intro a ha
  apply Subgroup.mem_comap.mpr
  have e : liftRecord D a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  rw [e]
  exact one_mem _

theorem enlarge_domain (y : Seed) :
    y ∈ (L.add {L.π x}).N ↔ ∃ w, (y,w) ∈ enlarge D x z := by
  let T := normalClosure ({liftRecord D (x,z)} : Set (Extension D))
  have eq : T.map (forget D) = normalClosure ({L.π x} : Set L.Q) := by
    unfold T
    rw [Subgroup.map_normalClosure _ _ (forget_onto D),Set.image_singleton]
    rfl
  change L.π y ∈ normalClosure ({L.π x} : Set L.Q) ↔ _
  rw [← eq]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨⟨b,k⟩,rfl⟩ := QuotientGroup.mk'_surjective D.K a
    change L.π b = L.π y at e
    obtain ⟨w,hw⟩ := (D.domain _).mp (QuotientGroup.eq.mp e)
    have g : (b,k) ∈ enlarge D x z := ha
    have u := mul_mem g (earlier D x z hw)
    rw [Prod.mk_mul_mk,mul_inv_cancel_left] at u
    exact ⟨_,u⟩
  rintro ⟨w,h⟩
  exact ⟨liftRecord D (y,w),h,rfl⟩

theorem extend_record {w : L.Q} {n : ℕ} (F : Spin.Rotation (metric L) w n)
    (hx : L.π x = w^n) :
    ∃ D' : Ledger (L.add {L.π x}), D.K ≤ D'.K ∧ (x,z) ∈ D'.K := by
  have v : ∀ k, (1,k) ∈ enlarge D x z → k = 1 := by
    intro k hk
    have e := Spin.lift_independent F (forget D) (forget_onto D) (central_forget D)
      (r := liftRecord D (x,z)) hx (x := liftRecord D (1,k)) hk (map_one L.π)
    exact D.vertical k ((QuotientGroup.eq_one_iff _).mp e)
  refine ⟨⟨enlarge D x z,by unfold enlarge; infer_instance,enlarge_domain D x z,v⟩,
    earlier D x z,?_⟩
  exact Subgroup.mem_comap.mpr (subset_normalClosure (Set.mem_singleton _))

end
end IU1077.Cap.Filling

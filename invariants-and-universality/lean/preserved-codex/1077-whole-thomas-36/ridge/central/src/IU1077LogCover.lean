import IU1077RecordCentre
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open scoped commutatorElement
variable (D : Ledger L) [Group.IsPerfect L.Q]

theorem log_perfect (g : FullLog D) : Group.IsPerfect (Extension D) := by
  let p := forget D
  let H := _root_.commutator (Extension D)
  have onto : H.map p = ⊤ := by
    unfold H _root_.commutator
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr (forget_onto D)]
    exact Group.isPerfect_def.mp inferInstance
  apply Group.isPerfect_def.mpr
  apply H.eq_top_iff'.mpr
  intro x
  obtain ⟨y,hy,e⟩ := mem_map.mp (show p x ∈ H.map p by rw [onto]; trivial)
  have k : y⁻¹*x ∈ p.ker := MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using H.mul_mem hy (coordinates_derived D g k)

theorem cover_onto_log (g : FullLog D) :
    ∃ f : Cover.U L.Q →* Extension D, Surjective f ∧ (forget D).comp f = Cover.π L.Q := by
  let p := forget D
  obtain ⟨f,eq,_⟩ := Cover.universal p (forget_onto D) (central_forget D)
  have sub : _root_.commutator (Extension D) ≤ f.range := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    obtain ⟨x,hx⟩ := Cover.onto (p a)
    obtain ⟨y,hy⟩ := Cover.onto (p b)
    have u : p (f x) = p a := (DFunLike.congr_fun eq x).trans hx
    have v : p (f y) = p b := (DFunLike.congr_fun eq y).trans hy
    exact ⟨⁅x,y⁆,by rw [map_commutatorElement,same_bracket p (central_forget D) u v]⟩
  rw [Group.isPerfect_def.mp (log_perfect D g)] at sub
  exact ⟨f,MonoidHom.range_eq_top.mp (top_unique sub),eq⟩

theorem log_multiplier_onto (g : FullLog D) (hc : Subgroup.center L.Q = ⊥) :
    ∃ p : Cover.Multiplier L.Q →* FreeCentre, Surjective p := by
  obtain ⟨f,s,eq⟩ := cover_onto_log D g
  let h := (f.comp (Cover.π L.Q).ker.subtype).codRestrict (Subgroup.center (Extension D))
    (by
      intro x
      rw [← centre_kernel D hc]
      exact MonoidHom.mem_ker.mpr ((DFunLike.congr_fun eq x.val).trans
        (MonoidHom.mem_ker.mp x.property)))
  have onto : Surjective h := by
    intro x
    obtain ⟨y,hy⟩ := s x.val
    have v : y ∈ (Cover.π L.Q).ker := by
      rw [← eq,MonoidHom.mem_ker,MonoidHom.comp_apply,hy,← MonoidHom.mem_ker,centre_kernel D hc]
      exact x.property
    exact ⟨⟨y,v⟩,Subtype.ext hy⟩
  exact ⟨(centre_equiv D hc).toMonoidHom.comp (h.comp (Cover.hopf L.Q).toMonoidHom),
    (centre_equiv D hc).surjective.comp (onto.comp (Cover.hopf L.Q).surjective)⟩

end
end IU1077.Cap.Filling

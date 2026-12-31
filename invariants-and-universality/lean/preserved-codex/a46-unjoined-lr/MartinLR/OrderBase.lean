import MartinLR.Cones

/-! A fixed hierarchy or family of orderings may only be invariant above
the codes for its address data. Move the base into the predicate to apply
determinacy. This does not require a globally invariant coding convention. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump cofinal_cone)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {F : Real M → M.obj} {R H : Real M → Real M → Prop}
set_option maxHeartbeats 1800000

theorem ranks_above (ad : AD M) (f : DegreeMap F) (b : Real M)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M},
      RV C s → RV C t → D C (fun v => R (s v) (t v)))
    (inv : ∀ x y r : Real M, TLe b x → degree x = degree y → R x r → R y r)
    (p : Cofinal (RankedAt R F)) :
    OnCone (fun x => TLe b x ∧ RankedAt R F x) := by
  have q : Cofinal (RankedAt (fun x r => TLe b x ∧ R x r) F) := by
    apply often_map (cofinal_cone p (show OnCone (TLe b) from ⟨b,fun _ => id⟩))
    rintro x ⟨⟨a,r,e,l,h,z⟩,k⟩
    exact ⟨a,r,e,l,h,k,z⟩
  apply cone_map (ranked_cone ad f (fun u v => (D.TLe (RV.const b) u).and (d u v)) _ q)
  · rintro x ⟨a,r,e,l,h,k,z⟩
    exact ⟨k,a,r,e,l,h,z⟩
  rintro x y r e ⟨k,z⟩
  exact ⟨k.trans ((degree_eq x y).mp e).1,inv x y r k e z⟩

theorem bounds_above (ad : AD M) (f : DegreeMap F) (b : Real M)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {s t : Γ → Real M},
      RV C s → RV C t → D C (fun v => H (s v) (t v)))
    (inv : ∀ x y z : Real M, TLe b x → degree x = degree y → H x z → H y z)
    (p : Cofinal (BoundedAt H F)) :
    OnCone (fun x => TLe b x ∧ BoundedAt H F x) := by
  have q : Cofinal (BoundedAt (fun x r => TLe b x ∧ H x r) F) := by
    apply often_map (cofinal_cone p (show OnCone (TLe b) from ⟨b,fun _ => id⟩))
    rintro x ⟨⟨a,r,e,z,l⟩,k⟩
    exact ⟨a,r,e,⟨k,z⟩,l⟩
  apply cone_map (bound_cone ad f (fun u v => (D.TLe (RV.const b) u).and (d u v)) _ q)
  · rintro x ⟨a,r,e,⟨k,z⟩,l⟩
    exact ⟨k,a,r,e,z,l⟩
  rintro x y r e ⟨k,z⟩
  exact ⟨k.trans ((degree_eq x y).mp e).1,inv x y r k e z⟩

end MartinLR

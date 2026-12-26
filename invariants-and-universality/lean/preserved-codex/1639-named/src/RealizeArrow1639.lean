import RealizeGroup1639

/-! Exactly the injective group maps, with both directions on the original
ordinal presentations and no chosen enumeration of the input group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {G H : Type u} [Group G] [Group H]

theorem read_arrow (A H : Table κ Prop) (F : Arrow κ Prop) :
    arrowTest A H F ↔
      (∀ x a, F x a → A.1 x ∧ H.1 a) ∧
      (∀ x, A.1 x → ∃ a, F x a) ∧
      (∀ x a b, F x a ∧ F x b → a = b) ∧
      (∀ x y a, F x a ∧ F y a → x = y) ∧
      (∀ x y z a b c, A.2 (x,y,z) ∧ F x a ∧ F y b ∧ F z c → H.2 (a,b,c)) := by
  simp only [arrowTest, iInf_Prop_eq, iSup_Prop_eq, bit_prop, inf_Prop_eq, himp_p, and_assoc]

theorem realize_arrow (s : G ↪ Slot κ) (t : H ↪ Slot κ) :
    (∃ F, arrowTest (guestCode s) (guestCode t) F) ↔
      ∃ f : G →* H, Function.Injective f := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨supp,tot,uniq,inj,prod⟩ := (read_arrow _ _ _).mp hF
    have pick (x : G) : ∃ y : H, F (s x) (t y) := by
      obtain ⟨a,ha⟩ := tot (s x) ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (supp _ _ ha).2
      exact ⟨y,ha⟩
    choose f hf using pick
    have mul (x y : G) : f (x*y) = f x * f y :=
      t.injective ((graph_mul t (f x) (f y) _).mp
        (prod _ _ _ _ _ _ ⟨(graph_mul s x y _).mpr rfl,hf x,hf y,hf (x*y)⟩))
    refine ⟨MonoidHom.mk' f mul,?_⟩
    intro x y h
    change f x = f y at h
    exact s.injective (inj _ _ _ ⟨hf x,h.symm ▸ hf y⟩)
  · rintro ⟨f,hf⟩
    let F : Arrow κ Prop := fun x a => ∃ g : G, s g = x ∧ t (f g) = a
    refine ⟨F,(read_arrow _ _ _).mpr ⟨?_,?_,?_,?_,?_⟩⟩
    · rintro _ _ ⟨g,rfl,rfl⟩
      exact ⟨⟨g,rfl⟩,⟨f g,rfl⟩⟩
    · rintro _ ⟨g,rfl⟩
      exact ⟨_,g,rfl,rfl⟩
    · rintro _ _ _ ⟨⟨g,rfl,rfl⟩,⟨g',h,rfl⟩⟩
      rw [s.injective h]
    · rintro _ _ _ ⟨⟨g,rfl,rfl⟩,⟨g',rfl,h⟩⟩
      rw [hf (t.injective h)]
    · rintro _ _ _ _ _ _ ⟨h,⟨x,rfl,rfl⟩,⟨y,rfl,rfl⟩,⟨z,rfl,rfl⟩⟩
      apply (graph_mul t _ _ _).mpr
      rw [s.injective ((graph_mul s _ _ _).mp h),map_mul]

def equations (R : ℕ → Prop) : Equations := {e | R (equationCode e)}

theorem code_model (R : ℕ → Prop) (s : G ↪ Slot κ) :
    modelTest R (guestCode s) ↔ GroupModels (equations R) G := by
  change (groupTest (guestCode s) ∧ modelsTruth R (guestCode s).1 (guestCode s).2) ↔ _
  rw [and_iff_right (code_group s), modelsTruth_prop R (guestCode s), ← codedModels_iff (equations R) s]
  simp only [codedModels, equationCode_mem]
  rfl

theorem equations_encode (E : Equations) : equations (encode E) = E :=
  Set.ext (equationCode_mem E)

end IU1639.NamedGroup

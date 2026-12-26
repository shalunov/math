import IU863Games
import IU863Selection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

def MapCode (M : Model.{u}) (F : M.obj) :=
  IsField M F ∧ ∀ r s, degree r = degree s → AtField M F r = AtField M F s

theorem map_code (f : Real M → M.obj) :
    DMap f ↔ ∃ F, MapCode M F ∧ f = AtField M F := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨F,u,rfl⟩ := (field_iff _).mp h
    exact ⟨F,⟨u,k⟩,rfl⟩
  · rintro ⟨F,⟨u,k⟩,rfl⟩
    exact ⟨⟨_,u⟩,k⟩

def Assertion (M : Model.{u}) (F : M.obj) :=
  let f := AtField M F
  MapCode M F → DegreeValued f → Push f →
    ∃ a : Real M, ∀ b, TLe a b →
      (∃ c, AE (fun r => ∀ y, TLe (join c r) y → ∃ x, Fiber f b r y x)) ∧
      ∀ c, ¬ ∃ H, MapCode M H ∧ AE (Success f (AtField M H) b c)

theorem printed_iff (M : Model.{u}) :
    IU863.Printed M ↔ (AD M → ∀ F, Assertion M F) := by
  constructor
  · intro p ad F h t u
    obtain ⟨a,ha⟩ := p ad (AtField M F) ((map_code _).mpr ⟨F,h,rfl⟩) t u
    refine ⟨a,fun b hb => ⟨(ha _ hb).1,?_⟩⟩
    rintro c ⟨H,v,w⟩
    exact (ha _ hb).2 c ⟨_,(map_code _).mpr ⟨H,v,rfl⟩,w⟩
  · intro p ad f hf t u
    obtain ⟨F,h,rfl⟩ := (map_code _).mp hf
    obtain ⟨a,ha⟩ := p ad F h t u
    refine ⟨a,fun b hb => ⟨(ha _ hb).1,?_⟩⟩
    rintro c ⟨g,v,w⟩
    obtain ⟨H,k,rfl⟩ := (map_code _).mp v
    exact (ha _ hb).2 c ⟨H,k,w⟩

variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj}
theorem map_def (d : V A a) : D A (fun z => MapCode M (a z)) := by
  unfold MapCode IsField AtField; f863

theorem assertion_def (d : V A a) : D A (fun z => Assertion M (a z)) := by
  unfold Assertion DegreeValued Push Cone Success Fiber AtField
  repeat' first | with_reducible apply map_def | with_reducible apply ae_bind |
    with_reducible apply finite_def | with_reducible apply D.allR |
    with_reducible apply RV.join | with_reducible apply V.degree | fo5

theorem assertion_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ F,
      φ.holds M.mem (push F s) ↔ Assertion M F :=
  D.formula (assertion_def (V.root M))

/-- The equivalence concerns the type, and makes no claim of a proof of
    either side. The parameter assignment may refer to the model's sets. -/
theorem printed_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj),
      φ.holds M.mem s ↔ IU863.Printed M := by
  have d : D (base M) (fun _ => (∀ W, GameAD M W) → ∀ F, Assertion M F) := by
    apply D.imp
    · apply D.all; exact D.game (V.last _)
    · apply D.all; exact assertion_def (V.last _)
  obtain ⟨φ,s,h⟩ := D.formula d
  exact ⟨φ,push M.empty s,(h _).trans (printed_iff M).symm⟩

end
end IU863

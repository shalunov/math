import SiteCodes
import IU1772Display

/-! Ground separation in the actual membership language. The inverse
needs only an internal collection of the isolated ladders' ranges. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}


def LadderChoice (M : ZFSet.{u}) (δ : Ordinal.{u}) : Prop :=
  ∀ C : Set (Iic δ), closedSet C ∈ M → Admissible C →
    ∃ F : System C, bundle F ∈ M

theorem through_mem (U : Space M) (hd : D ∈ M) : through D ∈ M := by
  have hs := U.double hd hd
  rw [ZFSet.pair_eq_singleton] at hs
  exact U.union hd hs

theorem forward_mem (U : Space M) (hd : ord δ ∈ M) {A : Set δ.ToType}
    (ha : siteSet A ∈ M) : closedSet (accumulation A) ∈ M := by
  have par : Params M (fun _ => siteSet A) := fun _ => ha
  have test : Test (root M (fun _ => siteSet A)) (Approaches (siteSet A)) :=
    (Test.Nonvoid U input).and (Test.every U input (Test.someIn U input.up
      ((Test.mem Slot.new (parameter par 0).up.up).and (Test.mem Slot.new.up Slot.new))))
  obtain ⟨Y,hY,eq⟩ := select U (through_mem U hd) par test
  have e : closedSet (accumulation A) = Y := by
    ext z
    rw [eq]
    constructor
    · intro h
      obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp h
      exact ⟨through_iff.mpr ⟨j.val,rfl⟩,(approaches_iff _ _).mpr j.property⟩
    · rintro ⟨h,k⟩
      obtain ⟨i,rfl⟩ := through_iff.mp h
      exact (set_decode _ _).mpr ((approaches_iff _ _).mp k)
  exact e.symm ▸ hY

theorem inverse_mem (U : Space M) (hd : ord δ ∈ M) {C : Set (Iic δ)}
    {F : System C} (hb : bundle F ∈ M) : siteSet (unionSites F) ∈ M := by
  have par : Params M (fun _ => bundle F) := fun _ => hb
  obtain ⟨Y,hY,eq⟩ := select U hd par
    (Test.someIn U (parameter par 0) (Test.mem input.up Slot.new))
  have e : siteSet (unionSites F) = Y :=
    ZFSet.ext fun z => (rung_iff F z).trans (eq z).symm
  exact e.symm ▸ hY

def allowed (M : ZFSet.{u}) (δ : Ordinal.{u}) := {A : Set δ.ToType // siteSet A ∈ M}

def realize (U : Space M) (hd : ord δ ∈ M) (choice : LadderChoice M δ)
    {C : Set (Iic δ)} (hc : closedSet C ∈ M) (h : Admissible C) : allowed M δ :=
  ⟨unionSites (choice C hc h).choose,inverse_mem U hd (choice C hc h).choose_spec⟩

theorem realized (U : Space M) (hd : ord δ ∈ M) (choice : LadderChoice M δ)
    {C : Set (Iic δ)} (hc : closedSet C ∈ M) (h : Admissible C) :
    accumulation (realize U hd choice hc h).val = C :=
  reconstruct h (choice C hc h).choose

theorem ground_range (U : Space M) (hd : ord δ ∈ M) (choice : LadderChoice M δ)
    (C : Set (Iic δ)) :
    (∃ A : allowed M δ, accumulation A.val = C) ↔ closedSet C ∈ M ∧ Admissible C := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨forward_mem U hd A.property,forward A.val⟩
  · exact fun ⟨hc,h⟩ => ⟨_,realized U hd choice hc h⟩

end ClosedSites.Model
end

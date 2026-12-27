import QOEquivalent
import QOExpansion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

open IU823FO IU622F
variable {B : Model.{u}} {mode : IU622.Mode} {L : IU622.Data (native B) mode}
  {P T V W d p : B.obj}

open IU622Join

def Positive (B : Model.{u}) :=
  Formula.holds B.mem (IU611.F.params (native B)) IU611.F.positiveDeterminacy

/-- The independently owned forward implication, on its original telescope. -/
def HCProvider : Prop :=
  ∀ (M : Sets.{u}) [IU611.ZF M],
    Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy → HCForward M

namespace Expansion

theorem perfect_same (w : B.obj) :
    IU622F.Perfect B L.C T ↔ IU622F.Perfect (interpret B w) (data L w).C T := by
  constructor
  · rintro ⟨s,n,c,a⟩
    exact ⟨s,n,fun x h r => c x h (fun i => r ⟨i.v,i.ok⟩),fun x h i => a x h ⟨i.v,i.ok⟩⟩
  · rintro ⟨s,n,c,a⟩
    exact ⟨s,n,fun x h r => c x h (fun i => r ⟨i.v,i.ok⟩),fun x h i => a x h ⟨i.v,i.ok⟩⟩

theorem all_same (L : IU622.Data (native B) mode) (w : B.obj) :
    AllRestrictions L ↔ AllRestrictions (data L w) :=
  ⟨fun h T pt => h T ((perfect_same (L := L) w).mpr pt),
   fun h T pt => h T ((perfect_same (L := L) w).mp pt)⟩

theorem five_same (L : IU622.Data (native B) mode) (w : B.obj) :
    AnyCondition L ↔ AnyCondition (data L w) :=
  or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr (all_same L w) Iff.rfl)))

end Expansion

open Expansion

theorem selector_moves (sel : Recipient.GraphSelector L) : Moving L := by
  obtain ⟨w,hw⟩ := omega_one B
  letI := interpreted hw
  have h := from611 (native (interpret B w))
  obtain ⟨U,pU⟩ := product_exists B L.κ L.C
  obtain ⟨f,m,i,_⟩ := Recipient.selectedInjection (M := native (interpret B w)) (data L w) h sel (fun _ hx => hx)
    (data L w).tagged (U := U) pU
  exact ⟨U,pU,f,m,i⟩

theorem perfect_moves (all : AllRestrictions L) : Moving L := by
  obtain ⟨U,f,p,m,i,_⟩ := all _ (cantor_perfect L.cantor) _ L.tagged
  exact ⟨U,p,f,m,i⟩

/-- These three alternatives need no input from the HC theorem. -/
def Direct (L : IU622.Data (native B) mode) :=
  Recipient.GraphSelector L ∨ AllRestrictions L ∨ Moving L

theorem direct_moves (v : Direct L) : Moving L :=
  v.elim selector_moves (fun t => t.elim perfect_moves id)

theorem positive_moves (provider : HCProvider.{u}) (ad : Positive B)
    (v : AnyCondition L) : Moving L := by
  obtain ⟨w,hw⟩ := omega_one B
  letI := interpreted hw
  exact any_to_moving (L := data L w) ad (provider (native (interpret B w)) ad)
    ((five_same L w).mp v)

def Sizes (L : IU622.Data (native B) mode) (X Y : B.obj) :=
  (native B).Equinum X L.D ∧ (L.κ ≠ B.empty → (native B).Equinum Y L.D)

/-- The original selector receiver also works for arbitrary prescribed
perfect restrictions, independently of any omission argument. -/
theorem selector_sizes (sel : Recipient.GraphSelector L) (ad : Positive B)
    (pp : IU622F.Perfect B L.C P) (pt : IU622F.Perfect B L.C T)
    (pV : IU622.Restriction (native B) L.E L.C L.κ P V)
    (tW : IU622.Restriction (native B) L.E L.C L.κ T W) : Sizes L V W := by
  obtain ⟨w,hw⟩ := omega_one B
  letI := interpreted hw
  have a := ((IU611.F.adPlusH (native (interpret B w))).mp ad).ad
  exact Recipient.transfer (data L w) a sel ((perfect_same (L := L) w).mp pp)
    ((perfect_same (L := L) w).mp pt) pV tW

end IU622Bind

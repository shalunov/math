import ModCenter1639
import Tails1639

/-! Class, power and derived bounds pass to the full section group and its countable power. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}

theorem point_bounds (R : Roster κ B H) (h : Bounds m n H) :
    Bounds m n (fib R ⊤).Point := by
  let L := fib R ⊤
  constructor
  · intro x y z
    apply (L.eq_iff _ _).mp
    refine cases_pt R x fun _ _ a ha => cases_pt R y fun _ hs b hb =>
      cases_pt R z fun q hq c hc => ?_
    rw [← project_eq,map_mul,map_mul,map_commutatorElement,
      (project_eq q L.congruence _ _).mpr (hq.trans (hs.trans ha)),
      (project_eq q L.congruence _ _).mpr (hq.trans hb),
      (project_eq q L.congruence _ _).mpr hc,← map_commutatorElement,
      ← map_mul,← map_mul,← map_commutatorElement,← map_mul,← map_mul,(h.two a b c).eq]
  · intro x
    apply (L.eq_iff _ _).mp
    refine cases_pt R x fun q _ a ha => ?_
    rw [← project_eq,map_pow,(project_eq q L.congruence _ _).mpr ha,
      ← map_pow,← map_pow,h.powers,map_one]
  intro x y
  apply (L.eq_iff _ _).mp
  refine cases_pt R x fun _ _ a ha => cases_pt R y fun q hq b hb => ?_
  rw [← project_eq,map_pow,map_commutatorElement,
    (project_eq q L.congruence _ _).mpr (hq.trans ha),
    (project_eq q L.congruence _ _).mpr hb,← map_commutatorElement,← map_pow,
    ← map_commutatorElement,← map_pow,h.derived,map_one]

theorem sequence_size (hk : κ ^ ℵ₀ = κ) (hc : #(Index B (Slot κ)) ≤ κ)
    (R : Roster κ B H) : #(ℕ → (fib R ⊤).Point) ≤ κ := by
  rw [mk_arrow,lift_uzero,mk_nat,lift_aleph0]
  exact (power_le_power_right ((fib R ⊤).bounded hc)).trans_eq hk

end IU1639.NamedGroup.Middle

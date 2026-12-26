import IU1772Site
import IU1772Internal
/-! A condition-weighted W-name for each hereditary name in the ground.
All weights live in the regular open algebra of the original preorder. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)

abbrev Slot (τ : ZFSet.{u}) :=
  {a : ↥(ZFSet.sUnion (ZFSet.sUnion τ)) × P //
    ZFSet.pair a.1.val (S.code.tag a.2) ∈ τ}

abbrev Ind (τ : ZFSet.{u}) := Shrink.{u} (S.Slot τ)
def unpack (τ : ZFSet.{u}) : S.Ind τ ≃ S.Slot τ := (equivShrink.{u} _).symm

def decode (τ : ZFSet.{u}) : N :=
  .sup (S.Ind τ) (fun i => decode (S.unpack τ i).val.1.val)
    (fun i => condition (S.unpack τ i).val.2)
termination_by τ.rank
decreasing_by exact child_rank (S.unpack τ i).property

theorem dense_le {p : P} {a : B}
    (h : ∀ q ≤ p, ∃ r ≤ q, condition r ≤ a) : condition p ≤ a := by
  apply (condition_le_iff _ _).mpr
  apply (regularize_roSet _ _).mp
  intro q hq
  obtain ⟨r,hr,he⟩ := h q hq
  exact ⟨r,hr,(condition_le_iff _ _).mp he⟩

theorem below_two {p t : P} {a : B} :
    condition p ⊓ condition t ≤ a ↔
      ∀ r ≤ p, r ≤ t → condition r ≤ a := by
  refine ⟨fun h r rp rt => (le_inf (condition_mono rp) (condition_mono rt)).trans h,?_⟩
  intro h z hz
  have sp : z ∈ roSet (condition p) := (roSet_inf _ _ _).mp hz |>.1
  have st : z ∈ roSet (condition t) := (roSet_inf _ _ _).mp hz |>.2
  apply (regularize_roSet _ _).mp
  intro q hq
  obtain ⟨v,hv,vp⟩ := (lower_mem_double (principalDown P p) z).mp sp q hq
  obtain ⟨s,hs,st'⟩ := (lower_mem_double (principalDown P t) z).mp st v (hv.trans hq)
  exact ⟨s,hs.trans hv,(condition_le_iff _ _).mp (h s (hs.trans vp) st')⟩

def Entry (τ σ : ZFSet.{u}) (t : P) := ZFSet.pair σ (S.code.tag t) ∈ τ

theorem mem_decode (x : N) (τ : ZFSet.{u}) (p : P) :
    condition p ≤ mem x (S.decode τ) ↔
      ∀ q ≤ p, ∃ s ≤ q, ∃ σ t, S.Entry τ σ t ∧ s ≤ t ∧ condition s ≤ beq x (S.decode σ) := by
  rw [decode]
  change condition p ≤ (⨆ i : S.Ind τ, condition (S.unpack τ i).val.2 ⊓
    beq x (S.decode (S.unpack τ i).val.1.val)) ↔ _
  constructor
  · intro h q hq
    obtain ⟨r,hr,i,hi⟩ := condition_choose ((condition_mono hq).trans h)
    let u := S.unpack τ i
    have sub : r ∈ roSet (condition u.val.2) :=
      (condition_le_iff _ _).mp (hi.trans inf_le_left)
    obtain ⟨s,hs,st⟩ := (lower_mem_double (principalDown P u.val.2) r).mp sub r le_rfl
    exact ⟨s,hs.trans hr,u.val.1.val,u.val.2,u.property,st,
      (condition_mono hs).trans (hi.trans inf_le_right)⟩
  · intro h
    apply dense_le
    intro q hq
    obtain ⟨s,hs,σ,t,he,st,eq⟩ := h q hq
    let v : S.Slot τ := ⟨(⟨σ,child_bound he⟩,t),he⟩
    refine ⟨s,hs,le_iSup_of_le ((S.unpack τ).symm v) ?_⟩
    rw [Equiv.apply_symm_apply]
    exact le_inf (condition_mono st) eq

theorem sub_decode (σ : ZFSet.{u}) (y : N) (p : P) :
    condition p ≤ sub (S.decode σ) y ↔
    ∀ x r, S.Entry σ x r → ∀ q ≤ p, q ≤ r → condition q ≤ mem (S.decode x) y := by
  rw [decode]
  change condition p ≤ (⨅ i : S.Ind σ, condition (S.unpack σ i).val.2 ⇨
    mem (S.decode (S.unpack σ i).val.1.val) y) ↔ _
  constructor
  · intro h x r he
    let v : S.Slot σ := ⟨(⟨x,child_bound he⟩,r),he⟩
    have ht := (le_iInf_iff.mp h) ((S.unpack σ).symm v)
    rw [Equiv.apply_symm_apply] at ht
    exact below_two.mp (le_himp_iff.mp ht)
  · intro h
    exact le_iInf fun i => le_himp_iff.mpr
      (below_two.mpr (h _ _ (S.unpack σ i).property))
end Stage
end MixedBV.Ground
end

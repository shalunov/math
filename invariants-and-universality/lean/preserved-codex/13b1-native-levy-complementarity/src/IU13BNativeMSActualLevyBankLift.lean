import IU13BNativeMSMakeReceivingRankBank
import IU13BNativeMSIndexedSupportLift
import IU13BNativeMSOriginalPowerLift
import IU13BNativeMSPackedMassFromStage

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_small_forcing_frozen_weak_bank_lifts
    {P : Order M.toSets} (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    {κ J F d π i q T H θ Ω V VH VR VO Project DP DE VEF : M.obj}
    (old : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ) (θord : M.Ordinal θ)
    (sm : Small M κ A.carrier)
    (key : M.Map old.rawKey old.keys old.orig.keys)
    (hm : M.Map old.height M.omega VH)
    (ar : M.Map old.raw old.keys VR) (ao : M.Map old.ord old.keys VO)
    (edge : M.Map old.edge DE VEF)
    (dom : ∀ j k, M.mem j M.omega → M.mem k M.omega →
      EarlierWeakCandidate M (M.app old.numeral j) (M.app old.numeral k) →
      M.mem (M.ordered j k) DP)
    (fac : ∀ j k, M.mem (M.ordered j k) DP → M.mem (M.ordered j k) DE →
      ∀ F T L F' T' L',
      M.app old.op (M.app old.numeral j) = M.ordered F (M.ordered T L) →
      M.app old.op (M.app old.numeral k) = M.ordered F' (M.ordered T' L') →
      let p := M.app Project (M.ordered j k)
      let Y := M.app old.label (M.app old.numeral k)
      M.Map p Y (M.app old.label (M.app old.numeral j)) ∧
      (∀ h, M.mem h Y → M.sub (M.app p h) h) ∧
      MeasuresBy M Y (M.app old.label (M.app old.numeral j))
        (M.app old.mass (M.app old.numeral k)) (M.app old.mass (M.app old.numeral j)) p ∧
      NativeOrdinalFactorRecord M Y T T' L L' p (M.app old.edge (M.ordered j k)))
    (hMap : M.Map H M.omega M.omega) (jm : M.Map J M.omega V)
    (pow : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      ∃ X, SupportStock M n κ X ∧ PowerFilter M X (M.app J n))
    (word : words M F) (grid : Grid M π) (pair : Pairing M q) :
    let E := extension A g
    let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
    ∀ {J' V' : E.obj},
    E.Map J' E.omega V' →
    ∀ (_new : SourceRawBank E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T)),
    words E (e.j F) →
    WeakRawRosterLocality E (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T) (e.j H) →
    (∀ n, E.mem n E.omega → PowerScope E n (e.j κ) (E.app J' n) ∧
      ∃ X, SupportStock E n (e.j κ) X ∧ PowerFilter E X (E.app J' n)) →
    (∀ n X, M.mem n M.omega → SupportStock M n κ X →
      NativeSupportLift e X (M.app J n) (E.app J' (e.j n))) →
    ∃ b : WeakRankBankOnOriginal E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q)
      (e.j T) (e.j H) (e.j θ) (e.j Ω), b.tree = e.j old.tree := by
  intro E e J' V' jm' new eword eloc newPow coh
  have basis s (ss : M.mem s old.keys) :
      PowerFilter M (M.app old.label s) (M.app old.mass s) ∧
      PowerDecision M (M.app old.label s) (M.app old.mass s) ∧
      CompleteOn M κ (M.app old.mass s) ∧
      (∀ D, M.mem D (M.app old.mass s) → M.sub D (M.app old.label s)) := by
    obtain ⟨_,y,n⟩ := old.prepared _ ss
    rw [y,n]
    obtain ⟨_,_,fi,de,co,sc,_⟩ := old.orig.fields _ (key.2 _ ss).1
    exact ⟨fi,de,co,sc⟩
  obtain ⟨VM,VP,Mass,Pack,mm,pm,packRead⟩ :=
    native_small_lift_of_original_ordinal_bank A g ok wk θord sm old.labelMap old.measureMap old.packMap
      (fun s ss => ⟨(basis _ ss).1,(basis _ ss).2.1,(basis _ ss).2.2.1,(basis _ ss).2.2.2,old.ordinalPack _ ss⟩)
  obtain ⟨V,Mass',mm',power⟩ :=
    native_actual_small_forcing_support_bank A g ok wk sm old.labelMap old.measureMap basis
  have eq s (ss : M.mem s old.keys) : E.app Mass (e.j s) = E.app Mass' (e.j s) :=
    actual_two_support_lifts_are_equal e (packRead _ ss).1 (power _ ss).1
  exact actual_receiving_rank_bank_is_same_original_tree e old new key hm ar ao edge dom fac word grid pair
    eword eloc hMap jm jm' pow newPow coh mm pm (fun s F T L ss h => (packRead s ss).2 F T L h)
    (fun s ss => (packRead _ ss).1) (fun s ss => (eq _ ss).symm ▸ (power _ ss).2.1)
    (fun s ss => (eq _ ss).symm ▸ (power _ ss).2.2.2)

end IU13B1.NativeProjection

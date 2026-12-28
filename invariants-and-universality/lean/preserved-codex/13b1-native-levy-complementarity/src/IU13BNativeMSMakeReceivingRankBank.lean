import IU13BNativeMSReceivingBankRows
import IU13BNativeMSReceivingActualFactor
import IU13BNativeMSPackedTreeLift

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_receiving_rank_bank_is_same_original_tree
    (e : Inclusion M E) {κ J F d π i q T H θ Ω V Vht RawStock OrdStock Project DomProj DomEdge VE : M.obj}
    (old : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    {J' V' Mass Pack VM VP : E.obj}
    (new : SourceRawBank E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T))
    (key : M.Map old.rawKey old.keys old.orig.keys) (ht : M.Map old.height M.omega Vht)
    (rawMap : M.Map old.raw old.keys RawStock) (ordMap : M.Map old.ord old.keys OrdStock)
    (edge : M.Map old.edge DomEdge VE)
    (dom : ∀ j k, M.mem j M.omega → M.mem k M.omega →
      EarlierWeakCandidate M (M.app old.numeral j) (M.app old.numeral k) →
      M.mem (M.ordered j k) DomProj)
    (fac : ∀ j k, M.mem (M.ordered j k) DomProj → M.mem (M.ordered j k) DomEdge →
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
    (word : words M F) (grid : Grid M π) (pair : Pairing M q)
    (eword : words E (e.j F))
    (eloc : WeakRawRosterLocality E (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T) (e.j H))
    (hMap : M.Map H M.omega M.omega) (jm : M.Map J M.omega V) (jm' : E.Map J' E.omega V')
    (pow : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      ∃ X, SupportStock M n κ X ∧ PowerFilter M X (M.app J n))
    (newPow : ∀ n, E.mem n E.omega → PowerScope E n (e.j κ) (E.app J' n) ∧
      ∃ X, SupportStock E n (e.j κ) X ∧ PowerFilter E X (E.app J' n))
    (coh : ∀ n X, M.mem n M.omega → SupportStock M n κ X →
      NativeSupportLift e X (M.app J n) (E.app J' (e.j n)))
    (MassMap : E.Map Mass (e.j old.keys) VM) (PackMap : E.Map Pack (e.j old.keys) VP)
    (newOrd : ∀ s F T L, M.mem s old.keys → M.app old.op s = M.ordered F (M.ordered T L) →
      ∃ F' L', E.app Pack (e.j s) = E.ordered F' (E.ordered (e.j T) L') ∧
        OrdPowerPresentation E (e.j (M.app old.label s)) (E.app Mass (e.j s)) (e.j θ) F' (e.j T) L' ∧
        ∀ f, M.mem f F → E.app L' (e.j f) = e.j (M.app L f))
    (lift : ∀ s, M.mem s old.keys → NativeSupportLift e (M.app old.label s)
      (M.app old.mass s) (E.app Mass (e.j s)))
    (fil : ∀ s, M.mem s old.keys → PowerFilter E (e.j (M.app old.label s)) (E.app Mass (e.j s)))
    (complete : ∀ s, M.mem s old.keys → CompleteOn E (e.j κ) (E.app Mass (e.j s))) :
    ∃ b : WeakRankBankOnOriginal E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q)
      (e.j T) (e.j H) (e.j θ) (e.j Ω), b.tree = e.j old.tree := by
  have rows s (ss : M.mem s old.keys) := actual_original_receiving_bank_row_agrees e old new word
    grid pair eword eloc hMap jm jm' pow newPow coh (lift _ ss) ss
  have sc s A (ss : M.mem s old.keys) (a : E.mem A (E.app Mass (e.j s))) := ((lift _ ss A).mp a).1
  have newRec s F T L (ss : M.mem s old.keys) (h : M.app old.op s = M.ordered F (M.ordered T L)) :
      ∃ F' L', E.app Pack (e.j s) = E.ordered F' (E.ordered (e.j T) L') ∧
        NativeOrdinalPowerRecord E (e.j (M.app old.label s)) (E.app Mass (e.j s)) (e.j θ) F' (e.j T) L' := by
    obtain ⟨F',L',ep,ord,_⟩ := newOrd _ _ _ _ ss h
    exact ⟨F',L',ep,(native_ordinal_power_record_exact (fun A h => sc _ A ss h)).mpr ord⟩
  have ofil s (ss : M.mem s old.keys) : PowerFilter M (M.app old.label s) (M.app old.mass s) := by
    obtain ⟨p,y,n⟩ := old.prepared _ ss
    rw [y,n]
    exact (old.orig.fields _ (key.2 _ ss).1).2.2.1
  have rank := actual_receiving_ordinal_heights_stay_original e old ht PackMap MassMap newRec sc
  have facts := actual_original_numeric_factor_in_receiving_model e old edge dom fac ofil newOrd lift fil
  have newKey : E.Map (e.j old.numeral) E.omega (e.j old.keys) := e.natural ▸ map_image e old.keyMap
  have keyShape s (ss : M.mem s old.keys) : ∃ j n z a, WeakStageKey M s j n z a := by
    obtain ⟨j,n,z,a,sk,_,_,_,_,_,_⟩ := (old.shape _).mp ss
    exact ⟨j,n,z,a,sk⟩
  let b : WeakRankBankOnOriginal E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q)
      (e.j T) (e.j H) (e.j θ) (e.j Ω) := {
    orig := new, keys := e.j old.keys, numeral := e.j old.numeral, rawKey := e.j old.rawKey,
    raw := e.j old.raw, ord := e.j old.ord, label := e.j old.label, mass := Mass, op := Pack,
    dl := e.j old.dl, dn := VM, dop := VP, height := e.j old.height, edge := e.j old.edge,
    tree := e.j old.tree, keyMap := newKey, labelMap := map_image e old.labelMap,
    measureMap := MassMap, packMap := PackMap,
    shape := actual_eligible_weak_key_stock_is_check e hMap old.shape,
    rawRead := by
      intro s j n z a ss sk
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      obtain ⟨j',n',z',a',k⟩ := keyShape _ hOld
      obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique sk (weak_stage_key_image e k)
      subst j; subst n; subst z; subst a
      rw [app_image e rawMap hOld,app_image e ordMap hOld]
      exact actual_native_weak_raw_row_is_check e word grid pair (old.rawRead _ _ _ _ _ hOld k)
    prepared := by
      intro s ss
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      obtain ⟨p,_,_⟩ := old.prepared _ hOld
      obtain ⟨_,yl,nl,_⟩ := rows _ hOld
      rw [app_image e old.labelMap hOld,app_image e key hOld]
      exact ⟨actual_prepared_raw_key_image e p,yl,nl⟩
    stage := by
      intro s ss
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      obtain ⟨_,_,_,r,X,p,iw,row⟩ := rows _ hOld
      rw [app_image e rawMap hOld,app_image e ordMap hOld,app_image e old.labelMap hOld]
      exact ⟨r,X,p,iw,row⟩
    scope := by
      intro s A ss am
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      rw [app_image e old.labelMap hOld]
      exact sc _ _ hOld am
    complete := by
      intro s ss
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      exact complete _ hOld
    ordinalPack := by
      intro s ss
      obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
      subst s
      obtain ⟨F,T,L,_,rfl,p,_⟩ := old.ordinalPack _ hOld
      obtain ⟨F',L',ep,rec⟩ := newRec _ _ _ _ hOld p
      rw [app_image e old.labelMap hOld]
      exact ⟨F',e.j T,L',_,rfl,ep,rec⟩
    rankScope := rank.1, heights := rank.2, factors := facts,
    code := actual_weak_packed_tree_is_same_check e old.keyMap keyShape old.code
  }
  exact ⟨b,rfl⟩

end IU13B1.NativeProjection

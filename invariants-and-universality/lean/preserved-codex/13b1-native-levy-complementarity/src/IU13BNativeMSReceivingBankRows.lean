import IU13BNativeMSReceivingSortedStage
import IU13BNativeMSNumericForwardAssembly

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_original_receiving_bank_row_agrees
    (e : Inclusion M E) {κ J F d π i q T H θ Ω s V : M.obj} {J' V' Mass : E.obj}
    (old : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (new : SourceRawBank E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T))
    (word : words M F) (grid : Grid M π) (pair : Pairing M q)
    (eword : words E (e.j F))
    (eloc : WeakRawRosterLocality E (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T) (e.j H))
    (hMap : M.Map H M.omega M.omega) (_jm : M.Map J M.omega V)
    (jm' : E.Map J' E.omega V')
    (pow : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      ∃ X, SupportStock M n κ X ∧ PowerFilter M X (M.app J n))
    (newPow : ∀ n, E.mem n E.omega → PowerScope E n (e.j κ) (E.app J' n) ∧
      ∃ X, SupportStock E n (e.j κ) X ∧ PowerFilter E X (E.app J' n))
    (coh : ∀ n X, M.mem n M.omega → SupportStock M n κ X →
      NativeSupportLift e X (M.app J n) (E.app J' (e.j n)))
    (lift : NativeSupportLift e (M.app old.label s) (M.app old.mass s) Mass)
    (ss : M.mem s old.keys) :
    let k := e.j (M.app old.rawKey s)
    E.mem k new.keys ∧ e.j (M.app old.label s) = E.app new.labels k ∧
      Mass = E.app new.measure k ∧ ∃ j X p, E.mem j E.omega ∧
        SortedLabelStage E (e.j κ) J' j (e.j (M.app old.raw s)) (e.j (M.app old.ord s))
          X (e.j (M.app old.label s)) p Mass := by
  obtain ⟨j,n,z,a,key,jw,_,_,_,_,_⟩ := (old.shape _).mp ss
  obtain ⟨slot,_,_⟩ := old.prepared _ ss
  obtain ⟨k,aa,bb,pkt⟩ := actual_receiving_original_raw_stage_reads e new word grid pair eword eloc hMap
    jw key slot (old.rawRead _ _ _ _ _ ss key)
  obtain ⟨r,X,p,rw,S⟩ := old.stage _ ss
  obtain ⟨sc,X',xs,fil⟩ := pow _ rw
  have eqX : X' = X := M.laws.ext _ _ (fun t => (xs t).trans (supportMap_iff.trans (S.words t).symm))
  have oldScope : ∀ A, M.mem A (M.app J r) → M.sub A X :=
    fun A h a ha => (S.words _).mpr (sc _ _ h ha)
  have newLift := coh _ _ rw (fun t => (S.words t).trans supportMap_iff.symm)
  have fields := new.fields _ k
  obtain ⟨yl,ml,stage⟩ := actual_receiving_sorted_prefix_bank_is_original e rw S
    (eqX ▸ fil) oldScope newLift lift jm' newPow aa bb (aa ▸ bb ▸ pkt) fields.1 fields.2.1
  exact ⟨k,yl.symm,ml.symm,e.j r,e.j X,e.j p,e.natural ▸ (e.mem _ _).mpr rw,
    aa.symm ▸ bb.symm ▸ yl ▸ ml ▸ stage⟩

end IU13B1.NativeProjection

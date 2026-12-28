import IU13BNativeMSReceivingEdgeRead
import IU13BNativeMSNumericForwardAssembly

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_receiving_ordinal_heights_stay_original (e : Inclusion M E)
    {κ J F d π i q T H θ Ω VHT : M.obj}
    (old : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (ht : M.Map old.height M.omega VHT)
    {Pack Mu VPack VMu : E.obj}
    (_pack : E.Map Pack (e.j old.keys) VPack) (_nm : E.Map Mu (e.j old.keys) VMu)
    (lift : ∀ s F T L, M.mem s old.keys → M.app old.op s = M.ordered F (M.ordered T L) →
      ∃ F' L', E.app Pack (e.j s) = E.ordered F' (E.ordered (e.j T) L') ∧
        NativeOrdinalPowerRecord E (e.j (M.app old.label s)) (E.app Mu (e.j s)) (e.j θ) F' (e.j T) L')
    (scope : ∀ s A, M.mem s old.keys → E.mem A (E.app Mu (e.j s)) → E.sub A (e.j (M.app old.label s))) :
    (∀ s D T L, E.mem s (e.j old.keys) →
      NativeOrdinalPowerRecord E (E.app (e.j old.label) s) (E.app Mu s) (e.j θ) D T L → E.sub T (e.j Ω)) ∧
    ∀ a s A D T L, E.atPair (e.j old.numeral) a s → E.atPair (e.j old.height) a A →
      E.app Pack s = E.ordered D (E.ordered T L) → A = T := by
  constructor
  · intro s D T L ss rec
    obtain ⟨sOld,hOld,hs⟩ := (e.members _ _).mp ss
    subst s
    obtain ⟨F₀,T₀,L₀,_,rfl,e₀,p₀⟩ := old.ordinalPack _ hOld
    obtain ⟨F',L',ep,p⟩ := lift _ _ _ _ hOld e₀
    rw [app_image e old.labelMap hOld] at rec
    have l := native_ordinal_power_pack_unique (fun A h => scope sOld A hOld h)
      (show NativeOrdinalPowerPack E (e.j (M.app old.label sOld)) (E.app Mu (e.j sOld))
        (e.j θ) (E.app Pack (e.j sOld)) from ⟨_,_,_,_,rfl,ep,p⟩)
      (show NativeOrdinalPowerPack E (e.j (M.app old.label sOld)) (E.app Mu (e.j sOld))
        (e.j θ) (E.ordered D (E.ordered T L)) from ⟨_,_,_,_,rfl,rfl,rec⟩)
    have eq := (ordered_inj (M := E) ((ordered_inj (M := E) (ep.symm.trans l)).2)).1
    exact eq ▸ sub_image e (old.rankScope _ _ _ _ hOld p₀)
  · intro a s A D T L as ah hs
    obtain ⟨ax,sx⟩ := pair_domain (map_image e old.keyMap) as
    obtain ⟨_,Ax⟩ := pair_domain (map_image e ht) ah
    obtain ⟨j,jw,ej⟩ := (e.members _ _).mp ax
    obtain ⟨s₀,sk,es⟩ := (e.members _ _).mp sx
    obtain ⟨A₀,Aw,eA⟩ := (e.members _ _).mp Ax
    subst a; subst s; subst A
    obtain ⟨F₀,T₀,L₀,_,rfl,e₀,_⟩ := old.ordinalPack _ sk
    obtain ⟨F',L',ep,p⟩ := lift _ _ _ _ sk e₀
    have ht₀ := old.heights _ _ _ _ _ _ ((e.graph _ _ _).mp as) ((e.graph _ _ _).mp ah) e₀
    have eq := (ordered_inj (M := E) ((ordered_inj (M := E) (ep.symm.trans hs)).2)).1
    exact (congrArg e.j ht₀).trans eq

end IU13B1.NativeProjection

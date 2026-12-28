import SpectrumRead1773

/-! The test on isolated points has the same value in the ground and any preserving extension. Ambient cofinalities are never substituted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

open Ordinal
local notation "Ω" => ord ω

theorem unique_cofinality (h : Cof M p i) (k : Cof M p r) : i = r := by
  by_contra ne
  rcases comparable h.1 k.1 with sub|sub
  · exact k.2.2 _ (ord_cut h.1 k.1 sub ne) h.2.1
  exact h.2.2 _ (ord_cut k.1 h.1 sub (Ne.symm ne)) k.2.1

theorem cofinality_absolute (W : Space M) (pr : Preserves M N)
    (pm : p ∈ M) (o : OrdinalSet p) (im : i ∈ M) :
    Cof M p i ↔ Cof N p i := by
  refine ⟨pr.2 _ pm o _ im,?_⟩
  intro c
  obtain ⟨d,dm,_,k⟩ := W.cofinality pm o
  have e := unique_cofinality (pr.2 _ pm o _ dm k) c
  exact e ▸ k

theorem closed_absolute (W : Space M) (h : Hyp M D L) (pr : Preserves M N) :
    ClosedCode M D c ↔ ClosedCode N D c := by
  have wm : Ω ∈ M := by
    by_cases e : Ω = D
    · exact e.symm ▸ h.index
    exact W.down h.index (ord_cut (ordinal_code _) h.cf.1 (index_infinite W h) e)
  unfold ClosedCode
  refine and_congr_right fun sub => and_congr_right fun _ =>
    forall_congr' fun p => forall_congr' fun pc => imp_congr Iff.rfl ?_
  have op : OrdinalSet p := by
    rcases ZFSet.mem_union.mp (sub pc) with pd|eq
    · exact h.cf.1.sub pd
    exact (ZFSet.mem_singleton.mp eq).symm ▸ h.cf.1
  exact cofinality_absolute W pr (W.down (through_mem W h.index) (sub pc)) op wm

theorem points_iff (C : Set (Set.Iic δ)) :
    closedSet C ∈ M ∧ ClosedCode M (ord δ) (closedSet C) ↔
      closedSet C ∈ M ∧ IsClosed C ∧
      ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) Ω := by
  rw [← ground_code]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i hi iso => h ⟨i,hi,iso⟩,fun h p => h _ p.property.1 p.property.2⟩

theorem limits_only (W : Space M) (h : Hyp M D L)
    (cc : ClosedCode M D c) (pc : p ∈ c) : Limit p := by
  by_cases acc : Approaches c p
  · exact ⟨acc.1,fun x xp => by
      obtain ⟨w,wp,_,xw⟩ := acc.2 _ xp
      exact ⟨w,wp,xw⟩⟩
  have cf := cc.2.2 _ pc acc
  have pm := W.down (through_mem W h.index) (cc.1 pc)
  have op : OrdinalSet p := by
    rcases ZFSet.mem_union.mp (cc.1 pc) with pd|eq
    · exact h.cf.1.sub pd
    exact (ZFSet.mem_singleton.mp eq).symm ▸ h.cf.1
  have wm : Ω ∈ M := by
    by_cases e : Ω = D
    · exact e.symm ▸ h.index
    exact W.down h.index (ord_cut (ordinal_code _) h.cf.1 (index_infinite W h) e)
  rw [← rank_code op] at pm cf ⊢
  exact limit_code.mpr (countable_limit W wm pm cf).1

end ClosedSites.Model.Preparation
end

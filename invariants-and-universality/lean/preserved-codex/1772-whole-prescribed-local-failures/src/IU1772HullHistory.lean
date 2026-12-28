import IU1772HullStructure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


/- This necessary part of Shelah's initial-sequence clause even allows
   extra entries in each earlier graph. -/
def History (t U F : ZFSet.{u}) :=
  (∀ i ∈ t, ∃ h, pair i h ∈ F) ∧
  (∀ i ∈ t, ∀ h, pair i h ∈ F → h ⊆ U) ∧
  ∀ i ∈ t, ∀ s ∈ t, Step i s → ∀ h, pair s h ∈ F →
    ∃ r ∈ h, ∀ j ∈ s, ∀ x, pair j x ∈ F → pair j x ∈ r

theorem histories_above (ot : OrdinalSet t) (high : High t t) (h : History t U F)
    (it : i ∈ t) (p : pair i x ∈ F) : ∃ r ∈ U, pair i x ∈ r := by
  obtain ⟨s,st,k⟩ := ordinal_step ot it (high _ it)
  obtain ⟨v,q⟩ := h.1 _ st
  obtain ⟨r,l,m⟩ := h.2.2 _ it _ st k _ q
  exact ⟨_,h.2.1 _ st _ q l,m _ k.1 _ p⟩

theorem pair_not_ordinal (o : OrdinalSet L) : pair x y ∉ L := by
  intro p
  have c : ({x} : ZFSet.{u}) ∈ pair x y := mem_pair.mpr (.inl rfl)
  have h := o.2.1 _ p _ c _ (mem_singleton.mpr rfl)
  rcases mem_pair.mp h with k|k
  · have e : x ∈ x := Eq.mpr (congrArg (fun a => x ∈ a) k) (mem_singleton.mpr rfl)
    exact mem_asymm e e
  have e : x ∈ x := Eq.mpr (congrArg (fun a => x ∈ a) k) (mem_pair.mpr (.inl rfl))
  exact mem_asymm e e

theorem tower_transitive (W : Space N) (o : OrdinalSet L) (lm : L ∈ N)
    {m : Nat} (h : Tower N L m U) : U ∈ N ∧ Transitive U := by
  induction m generalizing U with
  | zero =>
    have e : U = L := h
    exact e.symm ▸ (show L ∈ N ∧ Transitive L from ⟨lm,fun _ k _ p => o.1 _ k _ p⟩)
  | succ m ih =>
    obtain ⟨V,l,p⟩ := h
    obtain ⟨v,r⟩ := ih l
    refine ⟨p.1,?_⟩
    intro x k y u
    have yv := ((p.2 _).mp k).2 u
    exact (p.2 _).mpr ⟨W.down v yv,r _ yv⟩

theorem no_tower_history (W : Space N) (o : OrdinalSet L) (lm : L ∈ N)
    (ot : OrdinalSet t) (high : High t t) (nt : n ∈ t)
    {m : Nat} (h : Tower N L m U) : ¬History t U F := by
  intro chain
  induction m generalizing U with
  | zero =>
    obtain ⟨x,p⟩ := chain.1 _ nt
    obtain ⟨r,k,w⟩ := histories_above ot high chain nt p
    have e : U = L := h
    exact pair_not_ordinal o (o.1 _ (e ▸ k) _ w)
  | succ m ih =>
    obtain ⟨V,l,p⟩ := h
    have tr := (tower_transitive W o lm l).2
    refine ih l ⟨chain.1,?_,chain.2.2⟩
    intro i it x q
    obtain ⟨r,k,w⟩ := histories_above ot high chain it q
    have v := ((p.2 _).mp k).2 w
    have a : ({i,x} : ZFSet.{u}) ∈ pair i x := mem_pair.mpr (.inr rfl)
    have xv := tr _ (tr _ v a) (show x ∈ ({i,x} : ZFSet.{u}) from mem_pair.mpr (.inr rfl))
    exact tr _ xv

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end

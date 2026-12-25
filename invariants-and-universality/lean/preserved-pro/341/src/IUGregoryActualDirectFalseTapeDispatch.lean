import IUGregoryActualDirectFalseTapePhysicalProfile

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem RawFalseTapeLocalCheck.at_key {D : Type u} {R : D→D→Prop}
    {om z o b a key root pack n env dom graph out : D}
    (first : ModelsSetPair R key root pack) (second : ModelsSetPair R pack n env) :
    RawFalseTapeLocalCheck R om z o b a key dom graph out ↔
      RawFalseTapeNodeCheck R om z o b a root pack n env dom graph out := by
  constructor
  · rintro ⟨r,pk,w,e,hP,hE,hQ⟩
    obtain ⟨rfl,rfl⟩ := first.components_unique hP
    obtain ⟨rfl,rfl⟩ := second.components_unique hE
    exact hQ
  · exact fun h=>⟨root,pack,n,env,first,second,h⟩

theorem RawFalseTapeAtomicRead.tag {D : Type u} {R : D→D→Prop} {z o b p env out : D}
    (h : RawFalseTapeAtomicRead R z o b p env out) : ∃ x,ModelsSetPair R p z x := by
  obtain ⟨_,_,_,⟨a,_,hP,_,_⟩,_⟩ := h
  exact ⟨a,hP⟩

theorem RawFalseTapeNodeCheck.at_atom {D : Type u} {R : D→D→Prop}
    {om z o b a p frame pack w env dom graph out : D}
    (hP : ModelsSetPair R p z frame) (zo : z≠o) (zb : z≠b) (za : z≠a)
    (h : RawFalseTapeNodeCheck R om z o b a p pack w env dom graph out) :
    RawFalseTapeAtomicRead R z o b p env out := by
  rcases h with h|⟨t,i,ht,hN|hB|hA⟩
  · exact h.2
  · exact (zo ((hP.components_unique ht).1.trans hN.1)).elim
  · exact (zb ((hP.components_unique ht).1.trans hB.1)).elim
  · exact (za ((hP.components_unique ht).1.trans hA.1)).elim

theorem RawFalseTapeNodeCheck.at_neg {D : Type u} {R : D→D→Prop}
    {om z o b a p child pack w env dom graph out : D}
    (hP : ModelsSetPair R p o child) (oz : o≠z) (ob : o≠b) (oa : o≠a)
    (h : RawFalseTapeNodeCheck R om z o b a p pack w env dom graph out) :
    RawNegAssignmentKeyBank R child pack dom ∧ RawFalseTapeFlip R dom graph z o out := by
  rcases h with ⟨_,h⟩|⟨t,i,ht,hN|hB|hA⟩
  · obtain ⟨_,hFrame⟩ := h.tag
    exact (oz (hP.components_unique hFrame).1).elim
  · have ei := (hP.components_unique ht).2
    exact ei.symm ▸ hN.2
  · exact (ob ((hP.components_unique ht).1.trans hB.1)).elim
  · exact (oa ((hP.components_unique ht).1.trans hA.1)).elim

theorem RawFalseTapeNodeCheck.at_binder {D : Type u} {R : D→D→Prop}
    {om z o b a p child pack w env dom graph out : D}
    (hP : ModelsSetPair R p b child) (bz : b≠z) (bo : b≠o) (ba : b≠a)
    (h : RawFalseTapeNodeCheck R om z o b a p pack w env dom graph out) :
    ∃ next,R next om ∧ (∀ x,R x next ↔ R x w ∨ x=w) ∧
      RawExtendedAssignmentKeyBank R child w next env dom ∧ RawRunBooleanFold R false dom graph z o out := by
  rcases h with ⟨_,h⟩|⟨t,i,ht,hN|hB|hA⟩
  · obtain ⟨_,hFrame⟩ := h.tag
    exact (bz (hP.components_unique hFrame).1).elim
  · exact (bo ((hP.components_unique ht).1.trans hN.1)).elim
  · exact (hP.components_unique ht).2.symm ▸ hB.2
  · exact (ba ((hP.components_unique ht).1.trans hA.1)).elim

theorem RawFalseTapeNodeCheck.at_all {D : Type u} {R : D→D→Prop}
    {om z o b a p roster pack w env dom graph out : D}
    (hP : ModelsSetPair R p a roster) (az : a≠z) (ao : a≠o) (ab : a≠b)
    (h : RawFalseTapeNodeCheck R om z o b a p pack w env dom graph out) :
    RawSameAssignmentKeyBank R roster pack dom ∧ RawRunBooleanFold R true dom graph z o out := by
  rcases h with ⟨_,h⟩|⟨t,i,ht,hN|hB|hA⟩
  · obtain ⟨_,hFrame⟩ := h.tag
    exact (az (hP.components_unique hFrame).1).elim
  · exact (ao ((hP.components_unique ht).1.trans hN.1)).elim
  · exact (ab ((hP.components_unique ht).1.trans hB.1)).elim
  · exact (hP.components_unique ht).2.symm ▸ hA.2

theorem RawFalseTapeLocalCheck.range {D : Type u} {R : D→D→Prop}
    {om z o b a key dom graph out : D}
    (h : RawFalseTapeLocalCheck R om z o b a key dom graph out) : out=z ∨ out=o := by
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  rcases h with ⟨_,_,_,_,_,hEq|hOther⟩|⟨tag,child,hP,hNeg|hBinder|hAll⟩
  · obtain ⟨_,_,_,_,_,_,_,_,hEqSign|hNeSign⟩ := hEq.2.2
    · exact Or.inr hEqSign.2
    · exact Or.inl hNeSign.2
  · exact Or.inl hOther.2
  · rcases hNeg.2.2 with ⟨e,_⟩|⟨e,_⟩
    · exact Or.inr e
    · exact Or.inl e
  · obtain ⟨_,_,_,_,g⟩ := hBinder.2
    exact g.range
  · exact hAll.2.2.range

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawFalseTapeLocalCheck.range

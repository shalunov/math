module
public import JointGroupsCyclicAtomExact
public import JointGroupsDivisibleExtendExact
public import JointGroupsEssentialSpanExact
public import Mathlib.Data.Finsupp.ToDFinsupp

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem embeds_small_divisible (A : Type u) [AddCommGroup A] {b : Cardinal.{u}} (hA : Cardinal.mk A ≤ b) :
    ∃ f : A →+ SmallDivisible b, Function.Injective f := by
  classical
  obtain ⟨S,hS,hcyc,hess⟩ := exists_essential_cyclic_sum A
  let F (i : S) : AddSubgroup A := i.val.toAddSubgroup
  have hF : iSupIndep F := (iSupIndep_map_orderIso_iff
    (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o Submodule ℤ A)).mp
      ((sSupIndep_iff S).mp hS)
  have hidx : Cardinal.mk S ≤ b :=
    (Cardinal.mk_le_of_injective (fun (i j : S) he => Subtype.ext
      (((hcyc i.val i.property).choose_spec.symm.trans
        (congrArg (fun x : A => AddSubgroup.toIntSubmodule (AddSubgroup.zmultiples x)) he)).trans
          (hcyc j.val j.property).choose_spec))).trans hA
  let eI : S ↪ b.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
    (hidx.trans_eq (Cardinal.mk_ord_toType b).symm))
  let P : (⨁ i : S, F i) →+ A := DFinsupp.sumAddHom fun i => (F i).subtype
  have hp : Function.Injective P := hF.dfinsuppSumAddHom_injective
  have hrange : P.range = (sSup S).toAddSubgroup := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      induction v using DirectSum.induction_on with
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | of i x =>
        change (DFinsupp.sumAddHom (fun i => (F i).subtype) (DFinsupp.single i x)) ∈ _
        rw [DFinsupp.sumAddHom_single]
        exact le_sSup i.property x.property
      | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    · change sSup S ≤ AddSubgroup.toIntSubmodule P.range
      refine sSup_le (fun i hi x hx => ?_)
      exact ⟨DFinsupp.single ⟨i,hi⟩ (⟨x,hx⟩ : F ⟨i,hi⟩),DFinsupp.sumAddHom_single _ _ _⟩
  have hc (i : S) : IsAddCyclic (F i) := by
    obtain ⟨x,hx⟩ := hcyc i i.property
    have hFi : F i = AddSubgroup.zmultiples x :=
      (congrArg Submodule.toAddSubgroup hx).symm
    rw [hFi]
    apply isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    refine ⟨⟨x,AddSubgroup.mem_zmultiples x⟩,eq_top_iff.mpr ?_⟩
    rintro ⟨y,hy⟩ _
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,Subtype.ext hk⟩
  choose f hf using fun i => cyclic_embeds_atom (F i) (hc i)
  let J : (⨁ i : S, F i) →+ SmallDivisible b :=
    (Finsupp.embDomain.addMonoidHom eI).comp
      (finsuppAddEquivDFinsupp.symm.toAddMonoidHom.comp (DirectSum.map f))
  have hJ : Function.Injective J := (Finsupp.embDomain_injective eI).comp
    (finsuppAddEquivDFinsupp.symm.injective.comp ((DirectSum.map_injective f).mpr hf))
  let eP := AddEquiv.ofBijective P.rangeRestrict
    ⟨fun _ _ h => hp (congrArg Subtype.val h),P.rangeRestrict_surjective⟩
  let fP : P.range →+ SmallDivisible b := J.comp eP.symm.toAddMonoidHom
  have hfP : Function.Injective fP := hJ.comp eP.symm.injective
  obtain ⟨g,hg⟩ := divisible_extend_subgroup P.range fP
  refine ⟨g,(injective_iff_map_eq_zero g).mpr ?_⟩
  have hd : Disjoint (AddSubgroup.toIntSubmodule g.ker) (sSup S) := by
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hk : g x = 0 := AddMonoidHom.mem_ker.mp hx.1
    have hR : x ∈ P.range := hrange.symm ▸ hx.2
    let y : P.range := ⟨x,hR⟩
    have hy : y = 0 := hfP (by rw [← hg y,hk,map_zero])
    exact (congrArg Subtype.val hy : x = 0)
  intro x hx
  have he := hess (AddSubgroup.toIntSubmodule g.ker) hd
  have hmem : x ∈ AddSubgroup.toIntSubmodule g.ker := AddMonoidHom.mem_ker.mpr hx
  simpa only [Submodule.mem_bot] using (he ▸ hmem : x ∈ (⊥ : Submodule ℤ A))

#print axioms embeds_small_divisible
end
end IU.Root.Ch17.JointGroups

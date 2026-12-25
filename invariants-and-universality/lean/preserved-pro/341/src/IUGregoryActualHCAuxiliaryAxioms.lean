import IUGregoryActualHCHullNativeAxioms
import IUGregoryRawAmbientAuxiliaryAxiomDefs

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

namespace CountableActualHCPresentation
variable {H : Set ActualHC} (N : CountableActualHCPresentation H)

theorem actual_pair_value_eq {p x y : ℕ} (h : ModelsSetPair (rawMem N.memBits) p x y) :
    N.value p=HCUniverse.orderedPair (N.value x) (N.value y) := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  have hs' : N.value s=HCUniverse.singleton (N.value x) := by
    apply HCUniverse.extensional
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := N.down s z hz
      exact (HCUniverse.mem_singleton _ _).mpr
        (congrArg N.value ((hs i).mp ((N.raw_mem i s).mpr hz)))
    · intro hz
      have e := (HCUniverse.mem_singleton _ _).mp hz
      rw [e]
      exact (N.raw_mem x s).mp ((hs x).mpr rfl)
  have ht' : N.value t=HCUniverse.unorderedPair (N.value x) (N.value y) := by
    apply HCUniverse.extensional
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := N.down t z hz
      exact (HCUniverse.mem_unorderedPair _ _ _).mpr
        (((ht i).mp ((N.raw_mem i t).mpr hz)).elim (fun e=>Or.inl (congrArg N.value e))
          (fun e=>Or.inr (congrArg N.value e)))
    · intro hz
      rcases (HCUniverse.mem_unorderedPair _ _ _).mp hz with e|e
      · exact e.symm ▸ (N.raw_mem x t).mp ((ht x).mpr (Or.inl rfl))
      · exact e.symm ▸ (N.raw_mem y t).mp ((ht y).mpr (Or.inr rfl))
  apply HCUniverse.extensional
  intro z
  rw [HCUniverse.mem_orderedPair,←hs',←ht']
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := N.down p z hz
    exact (((hp i).mp ((N.raw_mem i p).mpr hz)).elim (fun e=>Or.inl (congrArg N.value e))
      (fun e=>Or.inr (congrArg N.value e)))
  · rintro (rfl|rfl)
    · exact (N.raw_mem s p).mp ((hp s).mpr (Or.inl rfl))
    · exact (N.raw_mem t p).mp ((hp t).mpr (Or.inr rfl))

theorem actual_run_value_iff_HC (g x y : ℕ) :
    RawRunValue (rawMem N.memBits) g x y ↔
      hcMem (HCUniverse.orderedPair (N.value x) (N.value y)) (N.value g) := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact (N.actual_pair_value_eq h) ▸ (N.raw_mem p g).mp hp
  · intro h
    obtain ⟨p,hp⟩ := N.down g _ h
    have hh := N.physical.orderedPair_of_eq (i:=p) (x:=x) (y:=y) hp
    exact ⟨p,(N.raw_mem p g).mpr (hp.symm ▸ h),hh⟩

theorem printed_choice : RawAmbientChoice (rawMem N.memBits) := by
  intro a h
  have hC (x : ActualHC) (hx : hcMem x (N.value a)) : ∃ y,hcMem y x := by
    obtain ⟨i,rfl⟩ := N.down a x hx
    obtain ⟨j,hj⟩ := h i ((N.raw_mem i a).mpr hx)
    exact ⟨N.value j,(N.raw_mem j i).mp hj⟩
  have op := N.closed.operation (.inl 2) (fun _=>N.value a) (fun _=>(N.address a).property)
  have belongs : hcChoiceOn (N.value a)∈H := by simpa [HCHullOperation.run] using op
  obtain ⟨g,hg⟩ := N.covers belongs
  have hg' : N.value g=Classical.choose (HCUniverse.choice (N.value a) hC) := by
    simpa only [hcChoiceOn,dite_eq_left hC] using hg
  have spec := Classical.choose_spec (HCUniverse.choice (N.value a) hC)
  refine ⟨g,fun x hx=>?_⟩
  obtain ⟨y,⟨hy,hP⟩,unique⟩ := spec (N.value x) ((N.raw_mem x a).mp hx)
  obtain ⟨i,rfl⟩ := N.down x y hy
  have hP' : hcMem (HCUniverse.orderedPair (N.value x) (N.value i)) (N.value g) := hg'.symm ▸ hP
  refine ⟨i,⟨(N.raw_mem i x).mpr hy,(N.actual_run_value_iff_HC g x i).mpr hP'⟩,?_⟩
  rintro j ⟨hj,hR⟩
  apply N.value.injective
  exact unique _ ⟨(N.raw_mem j x).mp hj,hg' ▸ (N.actual_run_value_iff_HC g x j).mp hR⟩

theorem printed_every_set_countable : RawAmbientEverySetCountable (rawMem N.memBits) N.omegaAddress := by
  intro a
  let d := Classical.choose (HCUniverse.internally_countable (N.value a))
  let g := Classical.choose (Classical.choose_spec (HCUniverse.internally_countable (N.value a)))
  have spec := Classical.choose_spec (Classical.choose_spec (HCUniverse.internally_countable (N.value a)))
  have op := N.closed.operation (.inl 3) (fun _=>N.value a) (fun _=>(N.address a).property)
  have belongs : HCUniverse.orderedPair d g∈H := op
  obtain ⟨p,hp⟩ := N.covers belongs
  obtain ⟨i,j,hi,hj,_⟩ := N.physical.decoded_pair_fields (i:=p) (x:=d) (y:=g) hp
  change N.value i=d at hi
  change N.value j=g at hj
  change (d.val ⊆ HCUniverse.omega.val ∧
      (∀ p ∈ g.val, ∃ x∈d.val, ∃ y∈(N.value a).val, p=ZFSet.pair x y) ∧
      (∀ x ∈ d.val, ∃! y, y∈(N.value a).val ∧ ZFSet.pair x y ∈ g.val) ∧
      ∀ y ∈ (N.value a).val, ∃ x∈d.val, ZFSet.pair x y∈g.val) at spec
  rw [← hi,← hj] at spec
  refine ⟨i,j,?_,?_,?_,?_⟩
  · intro x hx
    rw [N.raw_mem,N.omega_read]
    exact spec.1 ((N.raw_mem _ _).mp hx)
  · intro r hr
    obtain ⟨x,hx,y,hy,he⟩ := spec.2.1 (N.value r).val ((N.raw_mem _ _).mp hr)
    let X : ActualHC := ⟨x,(N.value i).property.child hx⟩
    let Y : ActualHC := ⟨y,(N.value a).property.child hy⟩
    have hp' : N.value r=HCUniverse.orderedPair X Y := Subtype.ext he
    obtain ⟨u,v,hu,hv,hPair⟩ := N.physical.decoded_pair_fields (i:=r) (x:=X) (y:=Y) hp'
    change N.value u=X at hu
    change N.value v=Y at hv
    exact ⟨u,(N.raw_mem u i).mpr (by rw [hu]; exact hx),
      v,(N.raw_mem v a).mpr (by rw [hv]; exact hy),hPair⟩
  · intro x hx
    obtain ⟨y,⟨hy,hP⟩,unique⟩ := spec.2.2.1 (N.value x).val ((N.raw_mem _ _).mp hx)
    let Y : ActualHC := ⟨y,(N.value a).property.child hy⟩
    obtain ⟨v,hv⟩ := N.down a Y hy
    refine ⟨v,⟨(N.raw_mem v a).mpr ?_,(N.actual_run_value_iff_HC j x v).mpr ?_⟩,?_⟩
    · rw [hv]
      exact hy
    · rw [hv]
      exact hP
    · rintro y' ⟨hy',read⟩
      apply N.value.injective
      rw [hv]
      exact Subtype.ext (unique (N.value y').val
        ⟨(N.raw_mem y' a).mp hy',(N.actual_run_value_iff_HC j x y').mp read⟩)
  · intro y hy
    obtain ⟨x,hx,hP⟩ := spec.2.2.2 (N.value y).val ((N.raw_mem y a).mp hy)
    let X : ActualHC := ⟨x,(N.value i).property.child hx⟩
    obtain ⟨u,hu⟩ := N.down i X hx
    refine ⟨u,(N.raw_mem u i).mpr ?_,(N.actual_run_value_iff_HC j u y).mpr ?_⟩
    · rw [hu]
      exact hx
    · rw [hu]
      exact hP

end CountableActualHCPresentation
end InvariantsUniversality.GregoryFragment

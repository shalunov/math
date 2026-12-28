import IU13BNativeMSIndexedSupportLift
import IU13BNativeMSRankLift
import IU13BNativeMSOrdinalPowerBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- Strict order already determines the equality clause of this actual
ordinal quotient. In the equal/strict conflict use one original
measure-one set meeting both exact tests. -/
theorem native_ordinal_presentation_of_strict {κ B U α F T L : M.obj}
    (hk : M.Ordinal κ) (wk : M.mem M.omega κ) (oa : M.Ordinal α) (ot : M.Ordinal T)
    (fil : PowerFilter M B U) (di : PowerDecision M B U) (co : CompleteOn M κ U)
    (sc : ∀ D, M.mem D U → M.sub D B)
    (fs : ∀ f, M.mem f F ↔ M.Map f B α)
    (lm : M.Map L F T) (lo : M.Onto L F T)
    (lt : ∀ f g, M.mem f F → M.mem g F →
      (M.mem (M.app L f) (M.app L g) ↔ MeasureLess M U f g)) :
    OrdPowerPresentation M B U α F T L := by
  refine ⟨fs,ot,lm,lo,lt,fun f g fF gF => ⟨?_,?_⟩⟩
  · intro eq
    rcases support_measure_compare hk wk oa di co sc ((fs _).mp fF) ((fs _).mp gF) with h|h|h
    · exact h
    · exact (not_self M _ (eq ▸ (lt _ _ fF gF).mpr h)).elim
    · exact (not_self M _ (eq.symm ▸ (lt _ _ gF fF).mpr h)).elim
  · intro eq
    have no {x y : M.obj} (q : MeasureEq M U x y) (s : MeasureLess M U x y) : False := by
      obtain ⟨D,d,r⟩ := support_large_both hk wk co q s
      obtain ⟨a,ad⟩ := fil.2.1 _ d
      exact not_self M _ ((r _ ad).1 ▸ (r _ ad).2)
    rcases ot.2.2 _ _ (lm.2 _ fF).1 (lm.2 _ gF).1 with e|l|r
    · exact e
    · exact (no eq ((lt _ _ fF gF).mp l)).elim
    · exact (no (largePred_mono eq (fun a h => h.symm)) ((lt _ _ gF fF).mp r)).elim

/-- Preserve the very originally supplied nominal ordinal quotient,
rather than some freshly and independently chosen old witness. -/
theorem native_small_lift_of_given_original_power
    {P : Order M.toSets} (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    {κ B U α F T L : M.obj}
    (hk : M.Ordinal κ) (wk : M.mem M.omega κ) (oa : M.Ordinal α)
    (small : Small M κ A.carrier) (fil : PowerFilter M B U) (di : PowerDecision M B U)
    (co : CompleteOn M κ U) (sc : ∀ D, M.mem D U → M.sub D B)
    (old : OrdPowerPresentation M B U α F T L) :
    let E := extension A g
    let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
    ∀ ν : E.obj, NativeSupportLift e B U ν →
      PowerFilter E (e.j B) ν → PowerDecision E (e.j B) ν → CompleteOn E (e.j κ) ν →
      ∃ F' L', OrdPowerPresentation E (e.j B) ν (e.j α) F' (e.j T) L' ∧
        ∀ f, M.mem f F → E.app L' (e.j f) = e.j (M.app L f) := by
  intro E e ν n vf vd vc
  have eh : E.mem E.omega (e.j κ) := e.natural ▸ (e.mem _ _).mpr wk
  obtain ⟨F₀,T₀,L₀,v,F',L',fs,ot,lm,lo,vr,f',l',o',a,z⟩ :=
    small_extension_preserves_support_ordinal_ultrapower A g hk wk oa small fil di co sc
  have q : v = ν := E.laws.ext _ _ (fun d => (vr d).trans (n d).symm)
  subst v
  have a' (f : M.obj) (hf : M.mem f F₀) :
      E.app L' (e.j f) = e.j (M.app L₀ f) := a _ hf
  have incl f (hf : M.mem f F₀) : E.mem (e.j f) F' :=
    (f' _).mpr (map_image e ((fs _).mp hf))
  have olt f h (hf : M.mem f F₀) (hh : M.mem h F₀) :
      M.mem (M.app L₀ f) (M.app L₀ h) ↔ MeasureLess M U f h := by
    refine ((e.mem _ _).symm).trans ?_
    rw [←a' _ hf,←a' _ hh]
    exact (z _ _ (incl _ hf) (incl _ hh)).trans
      (support_lift_comparison e sc n ((fs _).mp hf) ((fs _).mp hh) (fun x y => (e.mem x y).symm)).symm
  have release := native_ordinal_presentation_of_strict hk wk oa ot fil di co sc fs lm lo olt
  have eot := ord_image e ot
  obtain ⟨rfl,rfl,rfl⟩ := native_ordinal_power_presentation_unique release old
  exact ⟨F',L',native_ordinal_presentation_of_strict (ord_image e hk) eh (ord_image e oa) eot vf vd vc
    (fun D h => ((n D).mp h).1) f' l' o' z,a'⟩

/-- On the actual shared banks, all receiving ordinal supports are
formed over the exact checked original supports and lifted measures.
Their literal ordinal types and all old representative rank values are
preserved at every original indexed key. -/
theorem native_small_lift_of_original_ordinal_bank
    {P : Order M.toSets} (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    {κ I X U DX DU H DH α : M.obj}
    (hk : M.Ordinal κ) (wk : M.mem M.omega κ) (oa : M.Ordinal α)
    (small : Small M κ A.carrier) (xm : M.Map X I DX) (um : M.Map U I DU)
    (_hm : M.Map H I DH)
    (rows : ∀ i, M.mem i I →
      PowerFilter M (M.app X i) (M.app U i) ∧ PowerDecision M (M.app X i) (M.app U i) ∧
      CompleteOn M κ (M.app U i) ∧ (∀ B, M.mem B (M.app U i) → M.sub B (M.app X i)) ∧
      NativeOrdinalPowerPack M (M.app X i) (M.app U i) α (M.app H i)) :
    let E := extension A g
    let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
    ∃ W DE N H', E.Map N (e.j I) W ∧ E.Map H' (e.j I) DE ∧
      ∀ i, M.mem i I →
        NativeSupportLift e (M.app X i) (M.app U i) (E.app N (e.j i)) ∧
        ∀ F T L, M.app H i = M.ordered F (M.ordered T L) →
          ∃ F' L', E.app H' (e.j i) = E.ordered F' (E.ordered (e.j T) L') ∧
            OrdPowerPresentation E (e.j (M.app X i)) (E.app N (e.j i)) (e.j α) F' (e.j T) L' ∧
            ∀ f, M.mem f F → E.app L' (e.j f) = e.j (M.app L f) := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ h => check_injective A g h,old_members A g⟩
  have eh : E.mem E.omega (e.j κ) := e.natural ▸ (e.mem _ _).mpr wk
  have xe := map_image e xm
  obtain ⟨W,N,nm,n⟩ := native_actual_small_forcing_support_bank A g hk wk small xm um
    (fun i ii => ⟨(rows _ ii).1,(rows _ ii).2.1,(rows _ ii).2.2.1,(rows _ ii).2.2.2.1⟩)
  have rowsE (i : E.obj) (ii : E.mem i (e.j I)) :
      PowerFilter E (E.app (e.j X) i) (E.app N i) ∧
      PowerDecision E (E.app (e.j X) i) (E.app N i) ∧
      CompleteOn E (e.j κ) (E.app N i) ∧
      ∀ D, E.mem D (E.app N i) → E.sub D (E.app (e.j X) i) := by
    obtain ⟨j,jI,rfl⟩ := (e.members _ _).mp ii
    rw [app_image e xm jI]
    obtain ⟨lift,f,d,c⟩ := n _ jI
    exact ⟨f,d,c,fun D h => ((lift D).mp h).1⟩
  obtain ⟨DE,H',hm',r'⟩ := native_ordinal_power_bank (ord_image e hk) eh (ord_image e oa) xe nm rowsE
  refine ⟨W,DE,N,H',nm,hm',fun i ii => ⟨(n _ ii).1,?_⟩⟩
  intro F T L he
  obtain ⟨f,d,c,sc,p⟩ := rows _ ii
  obtain ⟨F₀,T₀,L₀,_,rfl,hh,rec⟩ := p
  obtain ⟨rfl,ht⟩ := ordered_inj (M := M) (he.symm.trans hh)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ht
  obtain ⟨lift,vf,vd,vc⟩ := n _ ii
  obtain ⟨F',L',q,a⟩ := native_small_lift_of_given_original_power A g hk wk oa small f d c sc
    ((native_ordinal_power_record_exact sc).mp rec) _ lift vf vd vc
  have iE := (e.mem _ _).mpr ii
  have scope : ∀ D, E.mem D (E.app N (e.j i)) → E.sub D (e.j (M.app X i)) :=
    fun D h => ((lift D).mp h).1
  have v := r' _ iE
  rw [app_image e xm ii] at v
  have replace := native_ordinal_power_pack_unique scope v
    ⟨F',e.j T,L',_,rfl,rfl,(native_ordinal_power_record_exact scope).mpr q⟩
  exact ⟨F',L',replace,q,a⟩

end IU13B1.Large

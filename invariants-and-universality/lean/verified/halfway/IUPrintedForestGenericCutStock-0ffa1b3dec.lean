import IUIndependentPairTests
import Mathlib.Topology.Homeomorph.Lemmas

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

structure PrintedForestDiagramSpec (M : Type v) where
  height : M→Ordinal.{u}
  ladder : M→LadderSystem.{u}
  schedule : ∀ m, PrintedSchedule (ladder m) (height m)
  count : ∀ m, Countable (Rank (height m))
  positive : ∀ m, 0<height m

namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def diagram (m : M) : DiagramSpec (F.height m) := printedDiagramSpec (F.schedule m)

abbrev Space := ∀ m : M,Diagram (F.diagram m)
abbrev Cut (_F : PrintedForestDiagramSpec.{u,v} M) := M→Ordinal.{u}
abbrev Independent (k : F.Cut) := ∀ m : M,IndependentPairData (F.diagram m) (k m)
abbrev Suffix (k : F.Cut) := ∀ m : M,RawSuffix (F.diagram m) (k m)

def Prefix (k : F.Cut) (x y : F.Space) : Prop :=
  ∀ m, Interval.Prefix (F.diagram m) (k m) (x m) (y m)

def genericSpace : Set F.Space := {x | ∀ m, x m∈printedGenericDiagrams (F.diagram m)}

def GenericCut (E : F.Space→F.Space→Prop) (k : F.Cut) : Prop :=
  ∃ C : Set F.Space,C∈residual _ ∧ ∀ x∈C,∀ y∈C,F.Prefix k x y → E x y

theorem genericCut_mono {E : F.Space→F.Space→Prop} {a b : F.Cut}
    (h : a≤b) (hA : F.GenericCut E a) : F.GenericCut E b := by
  obtain ⟨C,hC,hi⟩ := hA
  exact ⟨C,hC,fun x hx y hy hp=>hi x hx y hy (fun m r hr=>hp m r (hr.trans_le (h m)))⟩

def left (k : F.Cut) (p : F.Independent k) : F.Space := fun m=>(p m).left
def right (k : F.Cut) (p : F.Independent k) : F.Space := fun m=>(p m).right

theorem left_openQuotientMap (k : F.Cut) : IsOpenQuotientMap (F.left k) :=
  IsOpenQuotientMap.piMap fun _m=>IndependentPairData.left_openQuotientMap _ _
theorem right_openQuotientMap (k : F.Cut) : IsOpenQuotientMap (F.right k) :=
  IsOpenQuotientMap.piMap fun _m=>IndependentPairData.right_openQuotientMap _ _

theorem left_right_prefix (k : F.Cut) (p : F.Independent k) :
    F.Prefix k (F.left k p) (F.right k p) :=
  fun m => (p m).prefix (F.ladder m) (F.count m)

theorem space_polish [Countable M] : PolishSpace F.Space := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (m : M) : PolishSpace (Diagram (F.diagram m)) := diagramPolish (F.diagram m)
  exact inferInstanceAs (PolishSpace (∀ m : M,Diagram (F.diagram m)))

theorem suffix_polish [Countable M] (k : F.Cut) : PolishSpace (F.Suffix k) := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (m : M) : PolishSpace (RawSuffix (F.diagram m) (k m)) := rawSuffixPolish _ _
  exact inferInstanceAs (PolishSpace (∀ m : M,RawSuffix (F.diagram m) (k m)))

theorem independent_polish [Countable M] (k : F.Cut) : PolishSpace (F.Independent k) := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (m : M) : PolishSpace (RawPrefix (F.diagram m) (k m)) := rawPrefixPolish _ _
  let _ (m : M) : PolishSpace (RawSuffix (F.diagram m) (k m)) := rawSuffixPolish _ _
  exact inferInstanceAs (PolishSpace (∀ m : M,IndependentPairData (F.diagram m) (k m)))

theorem suffix_nonempty (k : F.Cut) : Nonempty (F.Suffix k) :=
  ⟨fun m r=>distinctEntry ((F.diagram m).shape r.1)⟩

theorem genericSpace_residual [Countable M] : F.genericSpace∈residual F.Space := by
  apply eventually_countable_forall.mpr
  intro m
  let _ : Countable (Rank (F.height m)) := F.count m
  exact (tendsto_residual_of_isOpenMap (continuous_apply m) (isOpenMap_eval m)).eventually
    (genericDistinctEntries id (F.diagram m).shape)

def appendTail (k : F.Cut) (x : F.Space) (s : F.Suffix k) : F.Space :=
  fun m=>((rawTailSuffix (F.diagram m) (k m) (x m)).symm (s m)).1

def independentSplit (k : F.Cut) : F.Space×F.Suffix k ≃ₜ F.Independent k where
  toFun q m := ((rawPrefixSuffix (F.diagram m) (k m) (q.1 m)).1,
    (rawPrefixSuffix (F.diagram m) (k m) (q.1 m)).2,q.2 m)
  invFun p := (F.left k p,fun m=>(p m).2.2)
  left_inv q := Prod.ext
    (funext fun m=>(rawPrefixSuffix (F.diagram m) (k m)).symm_apply_apply (q.1 m)) rfl
  right_inv p := by
    funext m
    let H := rawPrefixSuffix (F.diagram m) (k m)
    change ((H (H.symm ((p m).1,(p m).2.1))).1,(H (H.symm ((p m).1,(p m).2.1))).2,
      (p m).2.2)=p m
    rw [H.apply_symm_apply]
  continuous_toFun := continuous_pi fun m =>
    let h := (rawPrefixSuffix (F.diagram m) (k m)).continuous.comp ((continuous_apply m).comp continuous_fst)
    h.fst.prodMk (h.snd.prodMk ((continuous_apply m).comp continuous_snd))
  continuous_invFun :=
    (F.left_openQuotientMap k).continuous.prodMk (continuous_pi fun m=>(continuous_apply m).snd.snd)

theorem independentSplit_left (k : F.Cut) (q : F.Space×F.Suffix k) :
    F.left k (F.independentSplit k q)=q.1 :=
  funext fun m=>(rawPrefixSuffix (F.diagram m) (k m)).symm_apply_apply (q.1 m)

theorem independentSplit_right (k : F.Cut) (q : F.Space×F.Suffix k) :
    F.right k (F.independentSplit k q)=F.appendTail k q.1 q.2 := rfl

theorem independentAgreement_iff_genericCut [Countable M] (k : F.Cut)
    (E : F.Space→F.Space→Prop) (hE : Equivalence E)
    (hExt : ∀ {x y},F.Prefix F.height x y→E x y) :
    {p : F.Independent k | E (F.left k p) (F.right k p)}∈residual _ ↔ F.GenericCut E k := by
  have : PolishSpace F.Space := F.space_polish
  have : PolishSpace (F.Suffix k) := F.suffix_polish k
  have : Nonempty (F.Suffix k) := F.suffix_nonempty k
  constructor
  · intro hA
    have hT : ∀ᶠ q : F.Space×F.Suffix k in residual _,E q.1 (F.appendTail k q.1 q.2) := by
      have h := (tendsto_residual_of_isOpenMap (F.independentSplit k).continuous
        (F.independentSplit k).isOpenMap).eventually hA
      exact h.mono fun q hq=>by
        change E (F.left k (F.independentSplit k q)) (F.right k (F.independentSplit k q)) at hq
        simpa only [independentSplit_left,independentSplit_right] using hq
    have hS := eventually_comeager_sections hT
    let C := {x : F.Space | x∈F.genericSpace ∧
      {t : F.Suffix k | E x (F.appendTail k x t)}∈residual _}
    have hG : ∀ᶠ x : F.Space in residual _, x∈F.genericSpace := F.genericSpace_residual
    refine ⟨C,hG.and hS,?_⟩
    intro x hx y hy hxy
    obtain ⟨H,hH⟩ : ∃ H : ∀ m, RawTail (F.diagram m) (k m) (x m) ≃ₜ
        RawTail (F.diagram m) (k m) (y m),
        ∀ m t, Interval.Prefix (F.diagram m) (F.height m) t.1 ((H m) t).1 := by
      choose e hp _ using fun m => printedInjectivePrefixTailHomeomorphism (F.count m)
        (F.schedule m) (x m) (y m)
        (printedGenericDiagrams_injective _ _ (hx.1 m))
        (printedGenericDiagrams_injective _ _ (hy.1 m)) (hxy m)
      exact ⟨e,hp⟩
    let U (m : M) := ((rawTailSuffix (F.diagram m) (k m) (x m)).symm.trans (H m)).trans
      (rawTailSuffix (F.diagram m) (k m) (y m))
    let G : F.Suffix k ≃ₜ F.Suffix k := Homeomorph.piCongrRight U
    have hP : ∀ᶠ s : F.Suffix k in residual _,E y (F.appendTail k y (G s)) :=
      (tendsto_residual_of_isOpenMap G.continuous G.isOpenMap).eventually hy.2
    have hxS : ∀ᶠ s : F.Suffix k in residual _, E x (F.appendTail k x s) := hx.2
    obtain ⟨s,hs,hs'⟩ := (dense_of_mem_residual (hxS.and hP)).nonempty
    refine hE.trans hs (hE.trans (hExt (fun m=>?_)) (hE.symm hs'))
    have he :
        (F.appendTail k y (G s)) m =
          ((H m) ((rawTailSuffix (F.diagram m) (k m) (x m)).symm (s m))).1 := by
      simp [appendTail,G,U]
    rw [he]
    exact hH m _
  · rintro ⟨C,hC,hi⟩
    have hL := (tendsto_residual_of_isOpenMap (F.left_openQuotientMap k).continuous
      (F.left_openQuotientMap k).isOpenMap).eventually hC
    have hR := (tendsto_residual_of_isOpenMap (F.right_openQuotientMap k).continuous
      (F.right_openQuotientMap k).isOpenMap).eventually hC
    exact (hL.and hR).mono fun p hp=>hi _ hp.1 _ hp.2 (F.left_right_prefix k p)

def cutMeet (u v : F.Cut) : F.Cut := fun m=>min (u m) (v m)

def splice (u v : F.Cut) (p : F.Independent (F.cutMeet u v)) : F.Space :=
  fun m=>if u m≤v m then (p m).right else (p m).left

theorem splice_openQuotientMap (u v : F.Cut) : IsOpenQuotientMap (F.splice u v) := by
  let f (m : M) := fun (p : IndependentPairData (F.diagram m) (F.cutMeet u v m)) =>
    if u m≤v m then p.right else p.left
  have h (m : M) : IsOpenQuotientMap (f m) := by
    by_cases h : u m≤v m
    · simpa only [f,ite_eq_left h] using IndependentPairData.right_openQuotientMap (F.diagram m) (F.cutMeet u v m)
    · simpa only [f,ite_eq_right h] using IndependentPairData.left_openQuotientMap (F.diagram m) (F.cutMeet u v m)
  exact IsOpenQuotientMap.piMap h

theorem genericCut_closed_meet [Countable M] (E : F.Space→F.Space→Prop) (hE : Equivalence E)
    (hExt : ∀ {x y},F.Prefix F.height x y→E x y) {u v : F.Cut}
    (hu : F.GenericCut E u) (hv : F.GenericCut E v) : F.GenericCut E (F.cutMeet u v) := by
  let _ : PolishSpace F.Space := F.space_polish
  let k := F.cutMeet u v
  obtain ⟨U,hU,hImpU⟩ := hu
  obtain ⟨V,hV,hImpV⟩ := hv
  have L := (tendsto_residual_of_isOpenMap (F.left_openQuotientMap k).continuous
     (F.left_openQuotientMap k).isOpenMap).eventually hU
  have R := (tendsto_residual_of_isOpenMap (F.right_openQuotientMap k).continuous
     (F.right_openQuotientMap k).isOpenMap).eventually hV
  have W := (tendsto_residual_of_isOpenMap (F.splice_openQuotientMap u v).continuous
     (F.splice_openQuotientMap u v).isOpenMap).eventually (inter_mem hU hV)
  apply (F.independentAgreement_iff_genericCut k E hE hExt).mp
  filter_upwards [L,R,W] with p hp hp' hw
  have h1 : F.Prefix u (F.left k p) (F.splice u v p) := by
    intro m
    by_cases hm : u m≤v m
    · exact (show k m=u m from min_eq_left hm) ▸
        (show Interval.Prefix (F.diagram m) (k m) (p m).left (F.splice u v p m) from
          by simpa only [splice,ite_eq_left hm] using (p m).prefix (F.ladder m) (F.count m))
    · exact (show F.splice u v p m=(p m).left from ite_eq_right hm).symm ▸
        (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (u m)).refl ((p m).left)
  have h2 : F.Prefix v (F.splice u v p) (F.right k p) := by
    intro m
    by_cases hm : u m≤v m
    · exact (show F.splice u v p m=(p m).right from ite_eq_left hm).symm ▸
        (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (v m)).refl ((p m).right)
    · exact (show k m=v m from min_eq_right (le_of_not_ge hm)) ▸
        (show Interval.Prefix (F.diagram m) (k m) (F.splice u v p m) (p m).right from
          by simpa only [splice,ite_eq_right hm] using (p m).prefix (F.ladder m) (F.count m))
  exact hE.trans (hImpU _ hp _ hw.1 h1) (hImpV _ hw.2 _ hp' h2)

end PrintedForestDiagramSpec

#print axioms PrintedForestDiagramSpec.independentAgreement_iff_genericCut
#print axioms PrintedForestDiagramSpec.genericCut_closed_meet

end
end InvariantsUniversality.Chapter4.Interval

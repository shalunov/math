import Extend922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Cylinder

open Set
open IU923.Law
open IU923 (cyl)
open scoped ENNReal
open JPCube.Effective (Ar Fn RealVar)

def son (s : S) (i : ℕ) := s ++ [i]

def children (s : S) (u : S) := ∃ i, son s i = u

def coherent (O : K → Prop) :=
  (∀ k : K, O k ↔ ∃ d, IU923.Law.val k.2 < IU923.Law.val d ∧ O (k.1,d)) ∧
  (∀ d, O ([],d) ↔ IU923.Law.val d < IU923.Law.val (1,0)) ∧
  (∀ k : K, O k ↔ certified (children k.1) O k.2)

theorem son_inj (s : S) : Function.Injective (son s) := by
  intro i j h
  simpa using List.append_inj_right h rfl

theorem branches (s : S) : cyl s = ⋃ u : {u // children s u}, cyl u.val := by
  ext x
  constructor
  · intro h
    have e := IU923.Category.mem_cyl_iff.mp h
    refine mem_iUnion.mpr ⟨⟨son s (x s.length),_,rfl⟩,?_⟩
    apply IU923.Category.mem_cyl_iff.mpr
    simp only [son,List.length_append,List.length_singleton,IU923.Category.initial_succ,e]
  intro h
  obtain ⟨⟨u,i,rfl⟩,hx⟩ := mem_iUnion.mp h
  exact shrink (show s <+: son s i from ⟨[i],rfl⟩) hx

theorem truth_cut (μ : Measure X) : IU923.Law.truth μ = Brief922.cut μ := by
  funext k
  rw [IU923.Law.truth,cyl_eq]
  rfl

theorem honest (μ : Measure X) [IsProbabilityMeasure μ] : coherent (Brief922.cut μ) := by
  rw [← truth_cut]
  refine ⟨fun k => ⟨val_between,?_⟩,?_,?_⟩
  · rintro ⟨d,h,g⟩
    exact h.trans g
  · intro d
    have e : cyl [] = univ := by ext; simp [cyl_eq,pref]
    simp [IU923.Law.truth,e,IU923.Law.val]
  intro k
  unfold IU923.Law.truth
  rw [branches]
  apply certificate_iff μ (n := k.1.length + 1)
  rintro _ ⟨i,rfl⟩
  simp [son]

theorem fraction_ext {x y : ℝ≥0∞}
    (h : ∀ d, IU923.Law.val d < x ↔ IU923.Law.val d < y) : x = y := by
  rcases lt_trichotomy x y with g | g | g
  · obtain ⟨d,a,b⟩ := val_between g
    exact (lt_asymm a ((h d).mpr b)).elim
  · exact g
  obtain ⟨d,a,b⟩ := val_between g
  exact (lt_asymm a ((h d).mp b)).elim

noncomputable def mass (O : K → Prop) (s : S) : ℝ≥0∞ :=
  ⨆ d, ⨆ _ : O (s,d), IU923.Law.val d

theorem mass_cut {O : K → Prop} (h : coherent O) (k : K) :
    IU923.Law.val k.2 < mass O k.1 ↔ O k := by
  rw [h.1 k,mass,lt_iSup_iff]
  exact exists_congr fun d => by rw [lt_iSup_iff,exists_prop,and_comm]

theorem child_sum {O : K → Prop} (h : coherent O) (s : S) :
    ∑' i, mass O (son s i) = mass O s := by
  apply fraction_ext
  intro d
  rw [ENNReal.tsum_eq_iSup_sum,lt_iSup_iff]
  refine Iff.trans ?_ ((h.2.2 (s,d)).symm.trans (mass_cut h (s,d)).symm)
  constructor
  · rintro ⟨I,hI⟩
    have g : IU923.Law.val d < ∑ u ∈ I.image (son s), mass O u := by
      rw [Finset.sum_image (son_inj s).injOn]
      exact hI
    obtain ⟨l,n,v,c⟩ := finite_certificate _ _ g
    refine ⟨l,n,v,fun a ha => ⟨?_,(mass_cut h a).mp (c a ha).2⟩⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (c a ha).1
    exact ⟨i,hi⟩
  rintro ⟨l,n,v,c⟩
  let J := (l.map Prod.fst).toFinset
  let I := J.image (fun t => t.getD s.length 0)
  have sub : J ⊆ I.image (son s) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨i,hi⟩ := (c a ha).1
    refine Finset.mem_image.mpr ⟨a.1.getD s.length 0,Finset.mem_image_of_mem _ ht,?_⟩
    rw [← hi]
    simp [son,List.getD_eq_getElem?_getD]
  refine ⟨I,?_⟩
  have b := total_le (mass O) l (fun a ha => (mass_cut h a).mpr (c a ha).2)
  have g : (∑ u ∈ J, mass O u) ≤ ∑ i ∈ I, mass O (son s i) := by
    rw [← Finset.sum_image (f := mass O) (son_inj s).injOn]
    exact Finset.sum_le_sum_of_subset sub
  unfold J at g
  rw [List.sum_toFinset _ n] at g
  exact v.trans_le (b.trans g)

theorem coherence_iff (O : K → Prop) :
    coherent O ↔ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ O = Brief922.cut μ := by
  constructor
  · intro g
    have r : mass O [] = 1 := by
      apply fraction_ext
      intro d
      exact (mass_cut g ([],d)).trans ((g.2.1 d).trans (by simp [IU923.Law.val]))
    obtain ⟨μ,hμ,h⟩ := realize_mass (mass O) r (child_sum g)
    refine ⟨μ,hμ,?_⟩
    rw [← truth_cut]
    funext k
    rw [IU923.Law.truth,h]
    exact propext (mass_cut g k).symm
  rintro ⟨μ,h,rfl⟩
  exact honest μ

open Computable in
theorem coherent_ar {O : RealVar → K → Prop} (ho : Ar O) :
    Ar (fun r (_ : ℕ) => coherent (O r)) := by
  unfold coherent
  apply Ar.conj
  · apply Ar.all
    apply (ho.sub snd).iff
    apply Ar.ex
    exact (val_lt_ar (snd.comp (snd.comp fst)) snd).conj
      (ho.sub ((fst.comp (snd.comp fst)).pair snd))
  apply Ar.conj
  · apply Ar.all
    exact (ho.sub ((const []).pair snd)).iff (val_lt_ar snd (const (1,0)))
  apply Ar.all
  apply (ho.sub snd).iff
  unfold certified
  apply Ar.ex
  apply (nodup_ar snd).conj
  apply (val_lt_ar (snd.comp (snd.comp fst)) (total_prim.to_comp.comp snd)).conj
  apply Ar.all
  apply (Ar.mem snd (snd.comp fst)).imp
  apply Ar.conj
  · unfold children
    apply Ar.ex
    exact Ar.eq (list_append.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))
      (list_cons.comp snd (const []))) (fst.comp (snd.comp fst))
  exact ho.sub snd

end Cylinder
end IU922

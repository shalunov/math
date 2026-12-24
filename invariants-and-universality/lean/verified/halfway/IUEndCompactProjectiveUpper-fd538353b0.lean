import IUEndCompactPhysical
import IUEndCompactProjectiveCore

open Set Function Ordinal MeasureTheory Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u

theorem endCompact_residual_bound_PiTwo
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (cof : ∀ b<ell,∃ n,b<r n) (A : Set EndCompactBankSpace) (comp : IsCompact A) :
    EndCompactPiTwo {U : EndCompactBankSpace | endCompactResidual a L ell r A U=a} := by
  classical
  let B := EndCompactBankSpace
  have count : (Iic a).Countable := by
    rw [show Iic a=insert a (Iio a) from by
      ext x
      change x≤a ↔ x=a ∨ x<a
      exact le_iff_eq_or_lt]
    exact (countable_coe_iff.1 hc).insert _
  let _ : Countable (Iic a) := count.to_subtype
  let _ : Nonempty (Iic a) := ⟨⟨0,show (0:Ordinal.{u})≤a from zero_le⟩⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat (Iic a)
  obtain ⟨idx,ii⟩ := Countable.exists_injective_nat EndCompactNode
  let j (x : EndCompactBaire) (t : EndCompactNode) : Ordinal.{u} :=
    (enum (x (idx t))).val
  have jb (x : EndCompactBaire) (t : EndCompactNode) : j x t≤a := (enum (x (idx t))).property
  let H : Set (B×EndCompactBaire) := {p | ell≤cut (j p.2) (endCompactReadBank p.1)}
  have he : H=⋂ n : ℕ,⋃ t : EndCompactNode,
      {p : B×EndCompactBaire | p.1 t=true} ∩ {p : B×EndCompactBaire | r n<j p.2 t} := by
    ext p
    change ell≤cut (j p.2) (endCompactReadBank p.1) ↔ _
    simp only [mem_iInter,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h n
      by_contra! hh
      have c := (cut_le_iff (jb p.2) (endCompactReadBank p.1)).2 hh
      exact (hr n).not_ge (h.trans c)
    · intro h
      apply le_of_not_gt
      intro bad
      obtain ⟨n,hn⟩ := cof _ bad
      obtain ⟨t,ht,jt⟩ := h n
      exact ((hn.trans jt).not_ge (le_cut (jb p.2) ht))
  have measH : MeasurableSet H := by
    rw [he]
    refine MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun t=>?_ 
    have c : Continuous (fun p : B×EndCompactBaire=>p.1 t) :=
      (continuous_apply t).comp continuous_fst
    have d : Continuous (fun p : B×EndCompactBaire=>p.2 (idx t)) :=
      (continuous_apply (idx t)).comp continuous_snd
    exact ((isClosed_singleton (x:=true)).preimage c).measurableSet.inter
      ((isOpen_discrete {k : ℕ | r n<(enum k).val}).preimage d).measurableSet
  let R : Set ((B×EndCompactBaire)×B) := {w | w.2∈A ∧ (w.2,w.1.2)∈H}
  have measR : MeasurableSet R :=
    measurable_snd comp.isClosed.measurableSet |>.inter
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) measH)
  let V : Set (B×EndCompactBaire) := {p | p∈H ∧ ¬p∈Prod.fst '' R}
  have vc : Vᶜ=Hᶜ∪Prod.fst '' R := by
    ext p
    simp only [V,mem_compl_iff,mem_ofPred_eq,mem_union]
    tauto
  have van : AnalyticSet Vᶜ := by
    rw [vc]
    exact endCompact_analytic_union measH.compl.analyticSet
      (measR.analyticSet.image_of_continuous continuous_fst)
  have noBad (p : B×EndCompactBaire) :
      ¬p∈Prod.fst '' R ↔ ∀ U∈A, cut (j p.2) (endCompactReadBank U)<ell := by
    constructor
    · intro n U hu
      apply lt_of_not_ge
      intro h
      exact n ⟨(p,U),⟨hu,h⟩,rfl⟩
    · intro h
      rintro ⟨⟨w,U⟩,⟨hu,hu'⟩,rfl⟩
      exact (h U hu).not_ge hu'
  have wc (b : Ordinal.{u}) (h : b<ell) : ∃ n,b≤r n := by
    obtain ⟨n,hn⟩ := cof b h
    exact ⟨n,hn.le⟩
  refine ⟨V,van,?_⟩
  ext U
  have res := endCompact_residual_full_iff hc le pos drop first L r hr wc A U
  constructor
  · intro h
    have ex : ∃ k,EndCompactAdmissible a ell A k ∧ ell≤cut k (endCompactReadBank U) := by
      by_contra hn
      exact h (res.2 hn)
    obtain ⟨k,hk,hi⟩ := ex
    have pre (t : EndCompactNode) := onto (⟨k t,hk.1 t⟩ : Iic a)
    choose word hw using pre
    let x (n : ℕ) := if h : n∈range idx then word h.choose else 0
    have rep : j x=k := by
      funext t
      have ht : idx t∈range idx := mem_range_self t
      have eq : ht.choose=t := ii ht.choose_spec
      change (enum (if h : idx t∈range idx then word h.choose else 0)).val=k t
      rw [dite_eq_left ht,eq]
      exact congrArg Subtype.val (hw t)
    refine ⟨(U,x),⟨?_ ,(noBad (U,x)).2 ?_⟩,rfl⟩
    · change ell≤cut (j x) (endCompactReadBank U)
      rwa [rep]
    · rw [rep]
      exact hk.2
  · rintro ⟨⟨U,x⟩,⟨high,ok⟩,rfl⟩ h
    exact (res.1 h) ⟨j x,⟨jb x,(noBad (U,x)).1 ok⟩,high⟩

#print axioms endCompact_residual_bound_PiTwo
end
end InvariantsUniversality.Chapter18

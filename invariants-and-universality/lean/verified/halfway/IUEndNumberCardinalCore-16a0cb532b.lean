import IUEndNumberExactSize

open Set Function Ordinal Order MeasureTheory Topology Cardinal
open scoped Classical Topology ENNReal Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u v w z f g

def EndNumberSizes {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) : Set Cardinal.{max (u+1) v} :=
  {c | ∃ W : Type (max (u+1) v), Nonempty W ∧ Cardinal.mk W=c ∧
    ∃ j : W→J→Ordinal.{u},EndNumberCover (a:=a) L S T Q j}

def endNumberMinimum {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) : Cardinal.{max (u+1) v} :=
  sInf (EndNumberSizes (a:=a) L S T Q)

theorem endNumber_arithmetic_positive_sizes
    {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    (EndNumberSizes (a:=a) L S T Q).Nonempty := by
  let W := {j : J→Ordinal.{u} // CutAdmissible (a:=a) L S T Q j}
  have zero : CutAdmissible (a:=a) L S T Q (fun _=>0) := by
    refine ⟨fun _=>zero_le,fun i=>?_⟩
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut (fun _ : J=>(0 : Ordinal.{u})) (T i))
      (Chapter1.cut (fun _ : J=>(0 : Ordinal.{u})) (S i)))).rel (Q i)
    rw [Chapter1.cut_zero,Chapter1.cut_zero,Chapter1.tail,Ordinal.sub_self]
    exact (allowedLengths_zero L a Q hQ i).2
  refine ⟨Cardinal.mk W,W,⟨⟨fun _=>0,zero⟩⟩,rfl,(fun x=>x.val),fun x=>x.property,?_⟩
  intro U
  obtain ⟨j,hj,h⟩ := Chapter1.minResidual_attained ⟨_,zero⟩ a U
  exact ⟨⟨j,hj⟩,h⟩

theorem endNumberMinimum_isLeast
    {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    IsLeast (EndNumberSizes (a:=a) L S T Q) (endNumberMinimum (a:=a) L S T Q) :=
  ⟨csInf_mem (endNumber_arithmetic_positive_sizes L S T Q hQ),fun _ hc=>csInf_le (OrderBot.bddBelow _) hc⟩

/-- Literal least testing size, not just a lower bound on every family. -/
theorem printed_endNumber_exact_testing_minimum
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y)
    (hE : let L := (instantiatedPrintedIntervalTheorem a hc).L
      Chapter1.Reduces (FS L a).rel E ∧ Chapter1.Reduces E (FS L a).rel)
    (mode : EndNumberScore) :
    let L := (instantiatedPrintedIntervalTheorem a hc).L
    IsLeast {c : Cardinal.{max (u+1) v} | ∃ (W : Type (max (u+1) v)), Nonempty W ∧ Cardinal.mk W=c ∧
      ∃ B : W→EndNumberTestFamily E S T Q,
        EndNumberTests.{u,v,w,z,f,g,max (u+1) v} (a:=a) L B mode}
      (endNumberMinimum (a:=a) L S T Q) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let L := M.L
  have eq : {c : Cardinal.{max (u+1) v} | ∃ (W : Type (max (u+1) v)), Nonempty W ∧ Cardinal.mk W=c ∧
      ∃ B : W→EndNumberTestFamily E S T Q,
        EndNumberTests.{u,v,w,z,f,g,max (u+1) v} (a:=a) L B mode} = EndNumberSizes (a:=a) L S T Q := by
    ext c
    constructor
    · rintro ⟨W,hN,he,B,hB⟩
      exact ⟨W,hN,he,(endNumber_indexed_sizes_iff hc ha M E S T Q hQ hE W mode).2 ⟨B,hB⟩⟩
    · rintro ⟨W,hN,he,j,hj⟩
      exact ⟨W,hN,he,(endNumber_indexed_sizes_iff hc ha M E S T Q hQ hE W mode).1 ⟨j,hj⟩⟩
  dsimp only
  rw [eq]
  exact endNumberMinimum_isLeast (a:=a) L S T Q hQ

theorem endNumberCover_finite_extremal
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    {W : Type*} [Nonempty W] [Finite W] (j : W→J→Ordinal.{u})
    (cov : EndNumberCover (a:=a) L S T Q j) :
    ∃ v,EndUniversalExtremal (a:=a) L S T Q v := by
  let F := Set.range j
  let v := Chapter1.vectorSup F
  have bdd : ∀ x∈F,∀ i,x i≤a := by rintro _ ⟨k,rfl⟩; exact (cov.1 k).1
  have vb (i : J) : v i≤a := (Chapter1.vectorSup_le_iff bdd i).2 (fun x hx=>bdd x hx i)
  have ok : CutAdmissible (a:=a) L S T Q v := by
    refine ⟨vb,?_⟩
    intro r
    let len (k : W) := Chapter1.tail (Chapter1.cut (j k) (T r)) (Chapter1.cut (j k) (S r))
    obtain ⟨k,hk⟩ := Finite.exists_max len
    have cap : len k≤a := (Ordinal.sub_le_self _ _).trans (Chapter1.cut_le_height (cov.1 k).1 (T r))
    suffices h : Chapter1.tail (Chapter1.cut v (T r)) (Chapter1.cut v (S r))≤len k from
      (allowedLengths_down L hc Q r h ⟨cap,(cov.1 k).2 r⟩).2
    apply Ordinal.sub_le.2
    apply Chapter1.closedRule_vectorSup bdd
    rintro _ ⟨l,rfl⟩
    exact (Ordinal.le_add_sub _ _).trans (add_le_add_right (hk l) _)
  refine ⟨v,ok,fun U=>?_⟩
  obtain ⟨k,hk⟩ := cov.2 U
  have le : Chapter1.cut (j k) U≤Chapter1.cut v U :=
    (Chapter1.cut_vectorSup_le_iff bdd U).1 le_rfl _ (mem_range_self k)
  exact le_antisymm ((Chapter1.tail_antitone a le).trans_eq hk) (Chapter1.minResidual_le ok a U)

theorem endNumberMinimum_eq_one_of_extremal
    {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (j : J→Ordinal.{u}) (hj : EndUniversalExtremal (a:=a) L S T Q j) :
    endNumberMinimum (a:=a) L S T Q=1 := by
  have least := endNumberMinimum_isLeast (a:=a) L S T Q hQ
  have one : (1 : Cardinal.{max (u+1) v})∈EndNumberSizes (a:=a) L S T Q :=
    ⟨PUnit,inferInstance,Cardinal.mk_punit,fun _=>j,fun _=>hj.1,fun U=>⟨PUnit.unit,hj.2 U⟩⟩
  refine le_antisymm (least.2 one) ?_
  obtain ⟨W,hW,eq,_⟩ := least.1
  exact Cardinal.one_le_iff_ne_zero.2 (eq ▸ Cardinal.mk_ne_zero_iff.2 hW)

theorem endNumberMinimum_finite_or_infinite
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    endNumberMinimum (a:=a) L S T Q=1 ∨ ℵ₀≤endNumberMinimum (a:=a) L S T Q := by
  by_cases h : ℵ₀≤endNumberMinimum (a:=a) L S T Q
  · exact Or.inr h
  · obtain ⟨W,hW,eq,j,hj⟩ := (endNumberMinimum_isLeast (a:=a) L S T Q hQ).1
    let _ : Finite W := Cardinal.mk_lt_aleph0_iff.1 (eq.symm ▸ lt_of_not_ge h)
    obtain ⟨v,hv⟩ := endNumberCover_finite_extremal hc L S T Q j hj
    exact Or.inl (endNumberMinimum_eq_one_of_extremal L S T Q hQ v hv)

theorem endNumber_finite_height_extremal
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : a<ω) (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    ∃ v,EndUniversalExtremal (a:=a) L S T Q v := by
  have hFin : Finite (Iic a) := by
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 ha
    have hForm (u : Iic a) : ∃ m : ℕ,u.val=m := Ordinal.lt_omega0.1 (u.property.trans_lt ha)
    let f (u : Iic a) : Fin (n+1) := ⟨Classical.choose (hForm u),by
      have le : ((Classical.choose (hForm u) : ℕ) : Ordinal.{u})≤(n : Ordinal.{u}) := by
        rw [← Classical.choose_spec (hForm u),← hn]; exact u.property
      exact Nat.lt_succ_of_le (Nat.cast_le.1 le)⟩
    apply Finite.of_injective f
    intro x y h
    have hxy := congrArg (fun t : Fin (n+1)=>t.val) h
    exact Subtype.ext ((Classical.choose_spec (hForm x)).trans
      ((congrArg (fun t : ℕ=>(t : Ordinal.{u})) hxy).trans (Classical.choose_spec (hForm y)).symm))
  have maximum (i : I) : ∃ e,allowedLengths L a Q i e ∧
      ∀ d,allowedLengths L a Q i d→d≤e := by
    let T := {e : Ordinal.{u} // allowedLengths L a Q i e}
    let emb (x : T) : Iic a := ⟨x.val,x.property.1⟩
    let _ : Finite T := Finite.of_injective emb (fun _ _ eq=>Subtype.ext (congrArg (fun t : Iic a=>t.val) eq))
    let _ : Nonempty T := ⟨⟨0,allowedLengths_zero L a Q hQ i⟩⟩
    obtain ⟨x,hx⟩ := Finite.exists_max (fun p : T=>p.val)
    exact ⟨x.val,x.property,fun d hd=>hx ⟨d,hd⟩⟩
  choose e he hMax using maximum
  obtain ⟨v,hv,prev⟩ := Chapter1.greatestFixedAdmissible a S T e
  have equiv (q : J→Ordinal.{u}) :
    CutAdmissible (a:=a) L S T Q q ↔ Chapter1.fixedAdmissible a S T e q := by
    constructor
    · intro h
      exact ⟨h.1,fun i=>(Ordinal.le_add_sub _ _).trans (add_le_add_right (hMax i _
        ⟨(Ordinal.sub_le_self _ _).trans (Chapter1.cut_le_height h.1 (T i)),h.2 i⟩) _)⟩
    · intro h
      exact ⟨h.1,fun i=>(allowedLengths_down L hc Q i (Ordinal.sub_le.2 (h.2 i)) (he i)).2⟩
  have admiss := (equiv v).2 hv
  refine ⟨v,admiss,fun U=>?_⟩
  obtain ⟨q,hq,rq⟩ := Chapter1.minResidual_attained ⟨v,admiss⟩ a U
  have le : Chapter1.cut q U≤Chapter1.cut v U := (Chapter1.cut_le_iff hq.1 U).2 fun i hi=>
    (prev q ((equiv q).1 hq) i).trans (Chapter1.le_cut hv.1 hi)
  exact le_antisymm ((Chapter1.tail_antitone a le).trans_eq rq) (Chapter1.minResidual_le admiss a U)

theorem endNumberMinimum_finite_height
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : a<ω) (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    endNumberMinimum (a:=a) L S T Q=1 := by
  obtain ⟨j,hj⟩ := endNumber_finite_height_extremal hc ha L S T Q hQ
  exact endNumberMinimum_eq_one_of_extremal L S T Q hQ j hj

theorem endNumberMinimum_le_continuum
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (L : LadderSystem.{u})
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y) :
    endNumberMinimum (a:=a) L S T Q≤Cardinal.continuum := by
  let W := {j : J→Ordinal.{u} // CutAdmissible (a:=a) L S T Q j}
  have zero : CutAdmissible (a:=a) L S T Q (fun _=>0) := by
    refine ⟨fun _=>zero_le,fun i=>?_⟩
    change Chapter1.Reduces (IntervalCode L (Chapter1.tail (Chapter1.cut (fun _ : J=>(0 : Ordinal.{u})) (T i))
      (Chapter1.cut (fun _ : J=>(0 : Ordinal.{u})) (S i)))).rel (Q i)
    rw [Chapter1.cut_zero,Chapter1.cut_zero,Chapter1.tail,Ordinal.sub_self]
    exact (allowedLengths_zero L a Q hQ i).2
  have done : Cardinal.mk W∈EndNumberSizes (a:=a) L S T Q := by
    refine ⟨W,⟨⟨fun _=>0,zero⟩⟩,rfl,(fun x=>x.val),fun x=>x.property,?_⟩
    intro U
    obtain ⟨j,hj,h⟩ := Chapter1.minResidual_attained ⟨_,zero⟩ a U
    exact ⟨⟨j,hj⟩,h⟩
  have n : (Iic a).Countable := by
    have eq : Iic a=insert a (Iio a) := by
      ext x
      simp only [mem_Iic, mem_insert_iff, mem_Iio]
      exact le_iff_eq_or_lt
    rw [eq]
    exact (countable_coe_iff.1 hc).insert _
  let _ : Countable (Iic a) := n.to_subtype
  let emb (x : W) (i : J) : Iic a := ⟨x.val i,x.property.1 i⟩
  have inj : Injective emb := by
    intro x y h
    exact Subtype.ext (funext fun i=>congrArg Subtype.val (congrFun h i))
  apply (csInf_le (OrderBot.bddBelow _) done).trans ((Cardinal.mk_le_of_injective inj).trans ?_)
  rw [Cardinal.mk_arrow,← Cardinal.aleph0_power_aleph0]
  exact (Cardinal.power_le_power_right (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)).trans
    (Cardinal.power_le_power_left Cardinal.aleph0_ne_zero (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0))

#print axioms printed_endNumber_exact_testing_minimum
#print axioms endNumberMinimum_finite_or_infinite
#print axioms endNumberMinimum_finite_height
#print axioms endNumberMinimum_le_continuum
end
end InvariantsUniversality.Chapter18

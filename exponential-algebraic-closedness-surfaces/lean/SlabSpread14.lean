module
public import SlabCoset14
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- For a single principal open of the base, every one of the prescribed nonzero
    rational coefficients lifts to a *unit*, not merely to a regular function.
    Thus every specialization, over any extension field, preserves its nonvanishing. -/
theorem spread_coefficients (C : Finset K) :
    ∃ d : R, d ≠ 0 ∧ ∃ φ : Localization.Away d →+* K,
      Function.Injective φ ∧ (∀ a : R, φ (algebraMap R _ a) = algebraMap R K a) ∧
      ∀ x ∈ C, ∃ t : Localization.Away d, φ t = x ∧ (x ≠ 0 → IsUnit t) := by
  classical
  choose num den hd eq using fun x : K => IsFractionRing.div_surjective R x
  have hn (x : K) (hx : x ≠ 0) : num x ≠ 0 := by
    intro h
    exact hx (by simpa [h] using (eq x).symm)
  let protect x := den x * (if x = 0 then 1 else num x)
  have prot (x : K) : protect x ≠ 0 := by
    apply mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp (hd x))
    by_cases h : x = 0 <;> simp [h,hn]
  let d := ∏ x ∈ C, protect x
  have hd' : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => prot x)
  have hunit : IsUnit (algebraMap R K d) :=
    isUnit_iff_ne_zero.mpr (by simpa using (IsFractionRing.injective R K).ne hd')
  let φ := IsLocalization.Away.lift (S := Localization.Away d) d hunit
  have comm (a : R) : φ (algebraMap R _ a) = algebraMap R K a :=
    IsLocalization.Away.lift_eq d hunit a
  have inj : Function.Injective φ := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) φ).mpr
    intro x y
    rw [comm,comm]
    exact ⟨fun eq => congrArg _ (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hd') eq),
      fun eq => congrArg _ (IsFractionRing.injective R K eq)⟩
  refine ⟨d,hd',φ,inj,comm,?_⟩
  intro x hx
  by_cases hz : x = 0
  · exact ⟨0,(map_zero φ).trans hz.symm,fun H => (H hz).elim⟩
  have dvd : den x * num x ∣ d := by
    simpa only [protect,ite_eq_right hz] using Finset.dvd_prod_of_mem protect hx
  have dunit (r : R) (hr : r ∣ d) : IsUnit (algebraMap R (Localization.Away d) r) :=
    IsLocalization.Away.isUnit_of_dvd d hr
  let u := (dunit (den x) ((dvd_mul_right ..).trans dvd)).unit
  have evden : φ (u : Localization.Away d) = algebraMap R K (den x) :=
    comm _
  refine ⟨algebraMap R _ (num x) * (u⁻¹ : (Localization.Away d)ˣ),?_,
    fun _ => (dunit _ ((dvd_mul_left ..).trans dvd)).mul u⁻¹.isUnit⟩
  apply Eq.trans _ (eq x)
  rw [map_mul,comm,div_eq_mul_inv]
  congr 1
  have eh := congrArg φ (Units.inv_mul u)
  rw [map_mul,map_one,evden] at eh
  exact eq_inv_of_mul_eq_one_left eh

omit [IsDomain R] in
theorem specialize_on_open (d : R) {L : Type*} [Field L] (s : R →+* L) (hs : s d ≠ 0) :
    ∃ η : Localization.Away d →+* L, ∀ x, η (algebraMap R _ x) = s x :=
  ⟨IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hs),
    IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr hs)⟩


variable {A ι : Type*} [AddCommGroup A]

/-- Spread an entire finite Laurent family on one principal open. Every member
    retains its exact support after *every* field-valued specialization there. -/
theorem spread_laurent_family [Fintype ι] (F : ι → AddMonoidAlgebra K A) :
    ∃ d : R, d ≠ 0 ∧ ∃ φ : Localization.Away d →+* K, Function.Injective φ ∧
      (∀ a : R, φ (algebraMap R _ a) = algebraMap R K a) ∧
      ∃ P : ι → AddMonoidAlgebra (Localization.Away d) A,
        (∀ i, mapRingHom A φ (P i) = F i) ∧
        ∀ (L : Type*) [Field L] (η : Localization.Away d →+* L) i,
          (mapRingHom A η (P i)).coeff.support = (F i).coeff.support := by
  classical
  let C := Finset.univ.biUnion fun i : ι => (F i).coeff.support.image (F i).coeff
  obtain ⟨d,hd,φ,hφ,hcomm,hC⟩ := spread_coefficients (R := R) C
  have vals (i : ι) {a : A} (ha : a ∈ (F i).coeff.support) :
      ∃ t : Localization.Away d, φ t = (F i).coeff a ∧ IsUnit t := by
    have hh : (F i).coeff a ∈ C := Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩
    obtain ⟨t,ht,hu⟩ := hC _ hh
    exact ⟨t,ht,hu (Finsupp.mem_support_iff.mp ha)⟩
  have liftF (i : ι) : ∃ P : AddMonoidAlgebra (Localization.Away d) A,
      mapRingHom A φ P = F i := by
    change F i ∈ Set.range (AddMonoidAlgebra.map (M := A) φ.toAddMonoidHom)
    rw [AddMonoidAlgebra.range_map]
    intro a
    by_cases h : a ∈ (F i).coeff.support
    · obtain ⟨t,ht,_⟩ := vals i h
      exact ⟨t,ht⟩
    exact ⟨0,(map_zero φ).trans (Finsupp.notMem_support_iff.mp h).symm⟩
  choose P hP using liftF
  refine ⟨d,hd,φ,hφ,hcomm,P,hP,?_⟩
  intro L _ η i
  ext a
  simp only [Finsupp.mem_support_iff,coeff_mapRingHom]
  have he := congrArg (fun t : AddMonoidAlgebra K A => t.coeff a) (hP i)
  change φ ((P i).coeff a) = (F i).coeff a at he
  by_cases ha : (F i).coeff a = 0
  · have e : (P i).coeff a = 0 := hφ ((he.trans ha).trans (map_zero φ).symm)
    simp [e,ha]
  obtain ⟨t,ht,hu⟩ := vals i (Finsupp.mem_support_iff.mpr ha)
  rw [hφ (he.trans ht.symm)]
  exact iff_of_true (hu.map η).ne_zero ha

/-- All proper-subsum radical certificates for an entire finite avoidance family
    survive on ONE principal open of the base. Both generic equality of the
    Laurent sections and exact specialization of their supports are retained. -/
theorem spread_proper_family [Fintype ι] (F : AddMonoidAlgebra K A) (B : ι → AddMonoidAlgebra K A)
    (hp : ∀ i, ProperSums F (B i)) :
    ∃ d : R, d ≠ 0 ∧ ∃ φ : Localization.Away d →+* K, Function.Injective φ ∧
      (∀ x : R, φ (algebraMap R _ x) = algebraMap R K x) ∧
      ∃ F' : AddMonoidAlgebra (Localization.Away d) A,
      ∃ B' : ι → AddMonoidAlgebra (Localization.Away d) A,
        mapRingHom A φ F' = F ∧ (∀ i, mapRingHom A φ (B' i) = B i) ∧
        ∀ (L : Type*) [Field L] (η : Localization.Away d →+* L),
          (mapRingHom A η F').coeff.support = F.coeff.support ∧
          (∀ i, (mapRingHom A η (B' i)).coeff.support = (B i).coeff.support) ∧
          ∀ i, ProperSums (mapRingHom A η F') (mapRingHom A η (B' i)) := by
  classical
  let Jset := F.coeff.support.powerset.filter fun J => J.Nonempty ∧ J ⊂ F.coeff.support
  have props (T : Jset) : T.val.Nonempty ∧ T.val ⊂ F.coeff.support :=
    (Finset.mem_filter.mp T.property).2
  have cert (i : ι) (T : Jset) : ∃ m : ℕ, ∃ X Y : AddMonoidAlgebra K A,
      X*F + Y*keep F (fun t => t ∈ T.val) = (B i)^m := by
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (hp i T.val (props T).1 (props T).2)
    exact ⟨m,Ideal.mem_span_pair.mp hm⟩
  choose m X Y hcert using cert
  let Index := Unit ⊕ (ι ⊕ (Jset ⊕ ((ι × Jset) ⊕ (ι × Jset))))
  let P : Index → AddMonoidAlgebra K A := Sum.elim (fun _ => F) (Sum.elim B
    (Sum.elim (fun T => keep F (fun t => t ∈ T.val))
      (Sum.elim (fun it => X it.1 it.2) (fun it => Y it.1 it.2))))
  obtain ⟨d,hd,φ,hφ,hcomm,Q,hQ,hsupp⟩ := spread_laurent_family (R := R) P
  let FF := Q (.inl ())
  let BB := fun i => Q (.inr (.inl i))
  have eF : mapRingHom A φ FF = F := hQ (.inl ())
  have eB (i : ι) : mapRingHom A φ (BB i) = B i := hQ (.inr (.inl i))
  refine ⟨d,hd,φ,hφ,hcomm,FF,BB,eF,eB,?_⟩
  intro L _ η
  have sf : (mapRingHom A η FF).coeff.support = F.coeff.support := hsupp L η (.inl ())
  refine ⟨sf,fun i => hsupp L η (.inr (.inl i)),?_⟩
  intro i J hne hsub
  rw [sf] at hsub
  let T : Jset := ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub.subset,hne,hsub⟩⟩
  let U := Q (.inr (.inr (.inl T)))
  let V := Q (.inr (.inr (.inr (.inl (i,T)))))
  let W := Q (.inr (.inr (.inr (.inr (i,T)))))
  have eu : mapRingHom A φ U = keep F (fun t => t ∈ J) := hQ _
  have ev : mapRingHom A φ V = X i T := hQ _
  have ew : mapRingHom A φ W = Y i T := hQ _
  have liftEq : V * FF + W * U = (BB i) ^ m i T := by
    apply AddMonoidAlgebra.map_injective φ.toAddMonoidHom hφ
    change mapRingHom A φ _ = mapRingHom A φ _
    simp only [map_add,map_mul,map_pow,eu,eF,ev,ew,eB]
    exact hcert i T
  have specU : mapRingHom A η U = keep (mapRingHom A η FF) (fun t => t ∈ J) := by
    ext t
    have hu := congrArg (fun z : AddMonoidAlgebra K A => z.coeff t) eu
    have hf := congrArg (fun z : AddMonoidAlgebra K A => z.coeff t) eF
    simp only [coeff_mapRingHom,keep_coeff] at hu hf ⊢
    by_cases ht : t ∈ J
    · rw [ite_eq_left ht] at hu ⊢
      rw [hφ (hu.trans hf.symm)]
    rw [ite_eq_right ht] at hu ⊢
    rw [hφ (hu.trans (map_zero φ).symm),map_zero]
  refine Ideal.mem_radical_iff.mpr ⟨m i T, Ideal.mem_span_pair.mpr
    ⟨mapRingHom A η V,mapRingHom A η W,?_⟩⟩
  have H := congrArg (mapRingHom A η) liftEq
  simpa only [map_add,map_mul,map_pow,specU] using H

end EAC.ResultI.Count.HP.Path.Relative.Slab
end

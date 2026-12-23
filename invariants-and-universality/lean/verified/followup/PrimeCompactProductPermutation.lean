module
public import PrintedProductSwitches
import all PrintedProductSwitches
public import PrintedExtremeProducts
import all PrintedExtremeProducts
public import Mathlib.Analysis.Convex.KreinMilman

public section

namespace InvariantsUniversality.MeasureGeometry.PrimeCancellation
open Set Function
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
open InvariantsUniversality.MeasureGeometry.ProductSwitches
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

section PrimeTest
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V} {I : Type*}
  {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)] [∀ i,TopologicalSpace (F i)]
  {A : ∀ i,Set (F i)} (hK : Convex ℝ K)

def coordinateSwitch (E : K≃ₜ(∀ i,A i)) (he : IsAffineProductOn hK E.toEquiv)
    (i : I) : BinarySwitch hK where
  swap z := E.symm (Function.update (E z.2) i (E z.1 i))
  continuous := by
    apply E.symm.continuous.comp
    apply continuous_pi
    intro j
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      exact ((continuous_apply i).comp E.continuous).comp continuous_fst
    · simp only [Function.update_of_ne hj]
      exact ((continuous_apply j).comp E.continuous).comp continuous_snd
  joint_affine := by
    intro x y a b ha hb hab
    apply E.injective
    funext j
    apply Subtype.ext
    have h := he (E.symm (Function.update (E x.2) i (E x.1 i)))
      (E.symm (Function.update (E y.2) i (E y.1 i))) a b ha hb hab j
    change (E (convexMiddle hK (E.symm (Function.update (E x.2) i (E x.1 i)))
      (E.symm (Function.update (E y.2) i (E y.1 i))) a b ha hb hab) j).val =
      a • (E (E.symm (Function.update (E x.2) i (E x.1 i))) j).val +
      b • (E (E.symm (Function.update (E y.2) i (E y.1 i))) j).val at h
    rw [h]
    simp only [Homeomorph.apply_symm_apply]
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      exact he x.1 y.1 a b ha hb hab i
    · simp only [Function.update_of_ne hj]
      exact he x.2 y.2 a b ha hb hab j
  diagonal := by
    intro x
    apply E.injective
    simp
  rectangle := by
    intro x y z w
    apply E.injective
    funext j
    by_cases hj : j=i
    · subst j
      simp only [Homeomorph.apply_symm_apply,Function.update_self]
    · simp only [Homeomorph.apply_symm_apply,Function.update_of_ne hj]

theorem prime_coordinates_unique (o : K) (hp : IsAffinePrime hK o)
    (E : K≃ₜ(∀ i,A i)) (he : IsAffineProductOn hK E.toEquiv) :
    ∃! i,Nontrivial (A i) := by
  have ex : ∃ i,Nontrivial (A i) := by
    by_contra bad
    obtain ⟨x,y,hxy⟩ := hp.1.exists_pair_ne
    apply hxy
    apply E.injective
    funext i
    exact (not_nontrivial_iff_subsingleton.1 (fun h => bad ⟨i,h⟩)).elim _ _
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  let t := coordinateSwitch hK E he i
  obtain ⟨u,u',hu⟩ := hi.exists_pair_ne
  obtain ⟨v,v',hv⟩ := hj.exists_pair_ne
  let x := E.symm (Function.update (E o) i u)
  let x' := E.symm (Function.update (E o) i u')
  let y := E.symm (Function.update (E o) j v)
  let y' := E.symm (Function.update (E o) j v')
  rcases hp.2 t with hl|hr
  · apply hu
    have hh := congrArg (fun a : range (t.left o) => E a.val i)
      (hl.elim ⟨t.left o x,⟨x,rfl⟩⟩ ⟨t.left o x',⟨x',rfl⟩⟩)
    simpa only [t,BinarySwitch.left,coordinateSwitch,x,x',Homeomorph.apply_symm_apply,Function.update_self] using hh
  · apply hv
    have hh := congrArg (fun a : range (t.right o) => E a.val j)
      (hr.elim ⟨t.right o y,⟨y,rfl⟩⟩ ⟨t.right o y',⟨y',rfl⟩⟩)
    simpa only [t,BinarySwitch.right,coordinateSwitch,y,y',Homeomorph.apply_symm_apply,
      Function.update_of_ne hji,Function.update_self] using hh
end PrimeTest

section RefinedTopological
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}
  {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)] [∀ i,TopologicalSpace (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)] [∀ j,TopologicalSpace (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}
  {P : I→V→ₗ[ℝ] V} {Q : J→V→ₗ[ℝ] V}

def reducedRowHomeo (E : CenteredAffinePresentation K A) (D : CenteredAffinePresentation K B)
    (e : Continuous E.equiv) (ei : Continuous E.equiv.symm)
    (g : Continuous D.equiv) (gi : Continuous D.equiv.symm)
    (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hPA : ∀ i, Set.EqOn (P i) (E.coordinate i) K)
    (hQB : ∀ j, Set.EqOn (Q j) (D.coordinate j) K)
    (hC : ∀ i j, (P i).comp (Q j)=(Q j).comp (P i)) (i : I) :
    A i ≃ₜ (∀ j,(P i '' K∩Q j '' K : Set V)) where
  toEquiv := refinedOriginalFactorEquiv E hP hQ hPA hC i
  continuous_toFun := by
    have cp := E.productEquiv_continuous hP hPA e ei
    have cq := D.productEquiv_continuous hQ hQB g gi
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    let Qj (x : K) : K := ⟨Q j x.val,hQ.map_mem j x.property⟩
    have cQ : Continuous Qj := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp ((continuous_apply j).comp cq)
    have cP : Continuous (fun x : K => P i x.val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp cp)
    change Continuous (fun a : A i => P i (Q j (E.row i a).val))
    exact cP.comp (cQ.comp (E.row_continuous ei i))
  continuous_invFun := by
    have cqi := D.productEquiv_symm_continuous hQ hQB g gi
    let f (x : ∀ j,(P i '' K∩Q j '' K : Set V)) (j : J) : Q j '' K :=
      ⟨(x j).val,(x j).property.2⟩
    have cf : Continuous f := by
      apply continuous_pi
      intro j
      exact (continuous_subtype_val.comp (continuous_apply j)).subtype_mk _
    change Continuous (fun x : ∀ j,(P i '' K∩Q j '' K : Set V) =>
      E.equiv (hQ.productEquiv.symm (f x)) i)
    exact ((continuous_apply i).comp e).comp (cqi.comp cf)

theorem compose_translated_row_affine
    {C : Set V} (hC0 : Convex ℝ C) (c : V)
    (R : translatedSet C c ≃ (∀ j,B j))
    (hR : IsAffineProductOn (translatedSet_convex hC0 c) R) :
    IsAffineProductOn hC0 ((translateEquiv C c).trans R) := by
  intro x y a b ha hb hab j
  have hh := hR (translateEquiv C c x) (translateEquiv C c y) a b ha hb hab j
  refine (congrArg (fun w : translatedSet C c => (R w j).val) ?_).trans hh
  apply Subtype.ext
  change a • x.val+b • y.val-c = a • (x.val-c)+b • (y.val-c)
  rw [smul_sub,smul_sub]
  have h : a • c+b • c=c := by rw [←add_smul,hab,one_smul]
  calc
    _ = a • x.val+b • y.val-(a • c+b • c) := by rw [h]
    _ = _ := by abel
end RefinedTopological

section PrimeReconstruction
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] {K : Set V}
  {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)] [∀ i,TopologicalSpace (F i)]
  [∀ i,ContinuousAdd (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)] [∀ j,TopologicalSpace (G j)]
  [∀ j,ContinuousAdd (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}

def translateHomeo {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (S : Set W) (c : W) : S ≃ₜ translatedSet S c where
  toEquiv := translateEquiv S c
  continuous_toFun := translateEquiv_continuous S c
  continuous_invFun := translateEquiv_symm_continuous S c

def centeredPresentationHomeo (hK : Convex ℝ K) (E : K≃ₜ(∀ i,A i))
    (eh : IsAffineProductOn hK E.toEquiv) (c : K) :
    centeredSet K c.val ≃ₜ (∀ i,recenteredFactors E.toEquiv c i) where
  toEquiv := (recenteredAffinePresentation hK E.toEquiv eh c).equiv
  continuous_toFun := recenteredProductEquiv_continuous E.toEquiv c E.continuous
  continuous_invFun := recenteredProductEquiv_symm_continuous E.toEquiv c E.symm.continuous

theorem recentered_prime_refined_row
    (hK : Convex ℝ K) (E : K≃ₜ(∀ i,A i)) (D : K≃ₜ(∀ j,B j))
    (eh : IsAffineProductOn hK E.toEquiv) (dh : IsAffineProductOn hK D.toEquiv) (c : K)
    (hA : ∀ i,Convex ℝ (A i)) (i : I) (o : A i) (hp : IsAffinePrime (hA i) o)
    {P : I→centeredAmbient K c.val→ₗ[ℝ] centeredAmbient K c.val}
    {Q : J→centeredAmbient K c.val→ₗ[ℝ] centeredAmbient K c.val}
    (hP : CenteredProduct (centeredSet K c.val) I P)
    (hQ : CenteredProduct (centeredSet K c.val) J Q)
    (hPA : ∀ i, Set.EqOn (P i) ((recenteredAffinePresentation hK E.toEquiv eh c).coordinate i) (centeredSet K c.val))
    (hQB : ∀ j, Set.EqOn (Q j) ((recenteredAffinePresentation hK D.toEquiv dh c).coordinate j) (centeredSet K c.val))
    (hC : ∀ i j, (P i).comp (Q j)=(Q j).comp (P i)) :
    ∃! j,Nontrivial ↥(P i '' centeredSet K c.val∩Q j '' centeredSet K c.val) := by
  let E' := recenteredAffinePresentation hK E.toEquiv eh c
  let D' := recenteredAffinePresentation hK D.toEquiv dh c
  have e := (centeredPresentationHomeo hK E eh c).continuous_toFun
  have ei := (centeredPresentationHomeo hK E eh c).continuous_invFun
  have g := (centeredPresentationHomeo hK D dh c).continuous_toFun
  have gi := (centeredPresentationHomeo hK D dh c).continuous_invFun
  let R := reducedRowHomeo E' D' e ei g gi hP hQ hPA hQB hC i
  let row := (translateHomeo (A i) (E c i).val).trans R
  have hr : IsAffineProductOn (translatedSet_convex (hA i) (E c i).val) R.toEquiv := by
    exact refinedOriginalFactorEquiv_affine E'
      (fun k => translatedSet_convex (hA k) (E c k).val) hP hQ hPA hC i
  exact prime_coordinates_unique (hA i) o hp row
    (compose_translated_row_affine (hA i) (E c i).val R.toEquiv hr)

set_option maxHeartbeats 1000000 in
theorem prime_presentation_coordinates
    (hK : Convex ℝ K) (E : K≃ₜ(∀ i,A i)) (D : K≃ₜ(∀ j,B j))
    (eh : IsAffineProductOn hK E.toEquiv) (dh : IsAffineProductOn hK D.toEquiv) (c : K)
    (h0 : HasNoTranslationSymmetry K)
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hp : ∀ i,IsAffinePrime (hA i) (E c i)) (hq : ∀ j,IsAffinePrime (hB j) (D c j)) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃ₜB (σ i)),
      (∀ i x, f i (E x i)=D x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) := by
  let E' := recenteredAffinePresentation hK E.toEquiv eh c
  let D' := recenteredAffinePresentation hK D.toEquiv dh c
  have hspan := centeredSet_span K c.val
  obtain ⟨P,hPA,hP⟩ := E'.induce_linear hspan
  obtain ⟨Q,hQB,hQ⟩ := D'.induce_linear hspan
  have hC (i j) := hP.commute hQ (centeredSet_noTranslation _ h0) hspan i j
  let R (i j) := Nontrivial ↥(P i '' centeredSet K c.val∩Q j '' centeredSet K c.val)
  have h₁ (i : I) : ∃! j,R i j :=
    recentered_prime_refined_row hK E D eh dh c hA i (E c i) (hp i) hP hQ hPA hQB hC
  have h₂ (j : J) : ∃! i,R i j := by
    have h := recentered_prime_refined_row hK D E dh eh c hB j (D c j) (hq j)
      hQ hP hQB hPA (fun j i => (hC i j).symm)
    have heq : (fun i => Nontrivial ↥(Q j '' centeredSet K c.val∩P i '' centeredSet K c.val)) =
        (fun i => R i j) := by
      funext i
      change Nontrivial ↥(Q j '' centeredSet K c.val∩P i '' centeredSet K c.val) =
        Nontrivial ↥(P i '' centeredSet K c.val∩Q j '' centeredSet K c.val)
      rw [inter_comm (Q j '' centeredSet K c.val)]
    rw [heq] at h
    exact h
  let σ := uniqueRowColEquiv R h₁ h₂
  have r (i j) (h : R i j) : j=σ i := by
    obtain ⟨j',_,hj'⟩ := h₁ i
    exact (hj' j h).trans (hj' _ (uniqueRowColEquiv_rel R h₁ h₂ i)).symm
  have cr (i j) (h : R i j) : i=σ.symm j := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    exact (r i j h).symm
  have hpq (i : I) (x : centeredSet K c.val) : P i x.val=Q (σ i) x.val :=
    matched_projection_eq hP hQ hC σ r cr i x
  have hf (i) (x y : centeredSet K c.val) :
      E'.equiv x i=E'.equiv y i ↔ D'.equiv x (σ i)=D'.equiv y (σ i) := by
    rw [presentation_coordinate_fibre E' hPA,presentation_coordinate_fibre D' hQB,hpq i x,hpq i y]
  let g := coordinateEquivFromFibres E' D' σ hf
  have ga := coordinateEquivFromFibres_affine E' D'
    (fun i => translatedSet_convex (hA i) (E c i).val) σ hf
  have gr := coordinateEquivFromFibres_read E' D' σ hf
  let tA (i : I) := translateEquiv (A i) (E c i).val
  let tB (j : J) := translateEquiv (B j) (D c j).val
  let f0 (i) := (tA i).trans ((g i).trans (tB (σ i)).symm)
  have hfr (i : I) (x : K) : f0 i (E x i)=D x (σ i) := by
    have h := gr i (centeredEquiv K c.val x)
    change g i (E'.equiv (centeredEquiv K c.val x) i)=D'.equiv (centeredEquiv K c.val x) (σ i) at h
    rw [show E'.equiv (centeredEquiv K c.val x) i=tA i (E x i) from coordinate_translate_read hK E.toEquiv eh c x i,
      show D'.equiv (centeredEquiv K c.val x) (σ i)=tB (σ i) (D x (σ i)) from
        coordinate_translate_read hK D.toEquiv dh c x _] at h
    exact (congrArg (tB (σ i)).symm h).trans ((tB (σ i)).symm_apply_apply _)
  have hrw (i : I) (x : ∀ i,A i) :
      f0 i (x i)=((E.symm.trans D).toEquiv x) (σ i) := by
    change f0 i (x i)=D (E.symm x) (σ i)
    have u := hfr i (E.symm x)
    simpa only [Homeomorph.apply_symm_apply] using u
  have ht (i : I) := coordinate_factors_continuous ((E.symm.trans D).toEquiv) σ f0
    (E c) (D c) hrw (E.symm.trans D).continuous (E.symm.trans D).symm.continuous i
  choose f hf' using ht
  refine ⟨σ,f,?_,?_⟩
  · intro i x
    change (f i).toEquiv (E x i)=D x (σ i)
    rw [hf',hfr]
  · intro i u v a b ha hb hab
    change ((f i).toEquiv ⟨a • u.val+b • v.val,_⟩).val=
      a • ((f i).toEquiv u).val+b • ((f i).toEquiv v).val
    rw [hf']
    exact translateFactor_affine (hA i) (E c i).val (D c (σ i)).val (g i) (ga i) u v a b ha hb hab

end PrimeReconstruction

section AmbientTuples
variable {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)] [∀ i,TopologicalSpace (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)] [∀ j,TopologicalSpace (G j)]
  [∀ j,ContinuousAdd (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}

def fullPiHomeo (A : ∀ i,Set (F i)) : ↥(univ.pi A)≃ₜ(∀ i,A i) where
  toEquiv := fullPiEquiv A
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem prime_origin_irrel {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {K : Set V} {hK : Convex ℝ K} {o : K} (h : IsAffinePrime hK o) (c : K) :
    IsAffinePrime hK c := by
  refine ⟨h.1,fun s => ?_⟩
  rcases h.2 s with a|a
  · left
    constructor
    intro x y
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    apply Subtype.ext
    rw [←hu,←hv]
    have hh : s.swap (u,o)=s.swap (v,o) :=
      congrArg Subtype.val (a.elim ⟨s.left o u,⟨u,rfl⟩⟩ ⟨s.left o v,⟨v,rfl⟩⟩)
    change s.swap (u,c)=s.swap (v,c)
    rw [← s.rectangle u o c c,← s.rectangle v o c c,hh]
  · right
    constructor
    intro x y
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    apply Subtype.ext
    rw [←hu,←hv]
    have hh : s.swap (o,u)=s.swap (o,v) :=
      congrArg Subtype.val (a.elim ⟨s.right o u,⟨u,rfl⟩⟩ ⟨s.right o v,⟨v,rfl⟩⟩)
    change s.swap (c,u)=s.swap (c,v)
    rw [← s.rectangle c c o u,← s.rectangle c c o v,hh]

theorem compact_factor_extremes [∀ i,IsTopologicalAddGroup (F i)] [∀ i,T2Space (F i)]
    [∀ i,ContinuousSMul ℝ (F i)] [∀ i,LocallyConvexSpace ℝ (F i)]
    (hc : ∀ i,IsCompact (A i)) (hn : ∀ i,(A i).Nonempty) :
    ∃ c : ↥(univ.pi A),c.val∈(univ.pi A).extremePoints ℝ := by
  have hx (i : I) := (hc i).extremePoints_nonempty (hn i)
  choose x he using hx
  let c : ↥(univ.pi A) := ⟨x,mem_univ_pi.2 (fun i => (mem_extremePoints.1 (he i)).1)⟩
  refine ⟨c,?_⟩
  change x∈(univ.pi A).extremePoints ℝ
  rw [extremePoints_pi]
  exact mem_univ_pi.2 he

set_option maxHeartbeats 1000000 in
/-- The exact factor-permutation assertion in 13.A.2(i), on the actual
homeomorphism and all factors, without a size or metrizability bound. -/
theorem prime_compact_product_perm [∀ i,IsTopologicalAddGroup (F i)] [∀ i,T2Space (F i)]
    [∀ i,ContinuousSMul ℝ (F i)] [∀ i,LocallyConvexSpace ℝ (F i)]
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hc : ∀ i,IsCompact (A i))
    (hp : ∀ i,∃ o : A i,IsAffinePrime (hA i) o) (hq : ∀ j,∃ o : B j,IsAffinePrime (hB j) o)
    (T : (∀ i,A i)≃ₜ(∀ j,B j)) (hT : IsAffineTupleEquiv hA T.toEquiv) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃ₜB (σ i)),
      (∀ i x, f i (x i)=T x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) := by
  obtain ⟨c,he⟩ := compact_factor_extremes hc (fun i => ⟨(hp i).choose.val,(hp i).choose.property⟩)
  let E := fullPiHomeo A
  let D := E.trans T
  have hK : Convex ℝ (univ.pi A) := convex_pi (fun i _ => hA i)
  have eh : IsAffineProductOn hK E.toEquiv := by
    intro x y a b ha hb hab i
    rfl
  have dh : IsAffineProductOn hK D.toEquiv := by
    intro x y a b ha hb hab j
    exact hT (E x) (E y) a b ha hb hab j
  obtain ⟨σ,f,h,ha⟩ := prime_presentation_coordinates hK E D eh dh c (extreme_no_translation c.val he)
    hA hB (fun i => prime_origin_irrel (hp i).choose_spec (E c i))
    (fun j => prime_origin_irrel (hq j).choose_spec (D c j))
  refine ⟨σ,f,?_,ha⟩
  intro i x
  have hh := h i (E.symm x)
  change f i (E (E.symm x) i)=T (E (E.symm x)) (σ i) at hh
  simpa only [Homeomorph.apply_symm_apply] using hh

end AmbientTuples

#print axioms prime_compact_product_perm
end
end InvariantsUniversality.MeasureGeometry.PrimeCancellation

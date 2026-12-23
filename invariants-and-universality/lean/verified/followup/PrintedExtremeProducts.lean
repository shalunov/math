module
public import AffineProductRefinement
import all AffineProductRefinement
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Tactic.NormNum

public section
namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical
open InvariantsAndUniversality.MeasureGeometry

section AffineCore
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
  {I : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {A : ∀ i,Set (F i)}

/-- The two literal conditions of the extreme-pair theorem, on the
actual Mathlib extreme points. Writing sums instead of midpoints
is equivalent over ℝ. -/
structure ExtremePairConditions (K : Set V) : Prop where
  unique_midpair : ∀ x∈K.extremePoints ℝ,∀ y∈K.extremePoints ℝ,x≠y →
    ∀ u∈K.extremePoints ℝ,∀ v∈K.extremePoints ℝ,x+y=u+v →
      (x=u∧y=v)∨(x=v∧y=u)
  domination : ∀ e∈K.extremePoints ℝ,∀ x∈K,
    (∀ d∈K.extremePoints ℝ,x+d-e∈K) → x=e

theorem ExtremePairConditions.noTranslation (h : ExtremePairConditions K)
    (hE : (K.extremePoints ℝ).Nonempty) : HasNoTranslationSymmetry K := by
  intro d hd
  obtain ⟨e,he⟩ := hE
  have hm := (mem_extremePoints.1 he).1
  have hx := (hd e).1 hm
  have hh := h.domination e he (e+d) hx (fun b hb => by
    have en : e+d+b-e=b+d := by abel
    rw [en]
    exact (hd b).1 (mem_extremePoints.1 hb).1)
  exact add_left_cancel (hh.trans (add_zero e).symm)

theorem affineProduct_sum_eq_iff (hK : Convex ℝ K) (e : K≃(∀ i,A i)) (he : IsAffineProductOn hK e)
    (x y z w : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • x.val+b • y.val=a • z.val+b • w.val ↔
      ∀ i,a • (e x i).val+b • (e y i).val=a • (e z i).val+b • (e w i).val := by
  let u : K := ⟨a • x.val+b • y.val,hK x.property y.property ha hb hab⟩
  let v : K := ⟨a • z.val+b • w.val,hK z.property w.property ha hb hab⟩
  constructor
  · intro h i
    have eq : u=v := Subtype.ext h
    exact (he x y a b ha hb hab i).symm.trans
      ((congrArg (fun k : K => (e k i).val) eq).trans (he z w a b ha hb hab i))
  · intro h
    have eq : e u=e v := funext (fun i => Subtype.ext
      ((he x y a b ha hb hab i).trans ((h i).trans (he z w a b ha hb hab i).symm)))
    exact congrArg Subtype.val (e.injective eq)

theorem affineProduct_inverse_combination (hK : Convex ℝ K) (e : K≃(∀ i,A i))
    (he : IsAffineProductOn hK e) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (x y z : ∀ i,A i) (hz : ∀ i,a • (x i).val+b • (y i).val=(z i).val) :
    a • (e.symm x).val+b • (e.symm y).val=(e.symm z).val := by
  let p : K := ⟨a • (e.symm x).val+b • (e.symm y).val,hK (e.symm x).property
    (e.symm y).property ha hb hab⟩
  have h : e p=z := by
    funext i
    apply Subtype.ext
    rw [he (e.symm x) (e.symm y) a b ha hb hab i,e.apply_symm_apply,e.apply_symm_apply]
    exact hz i
  exact congrArg Subtype.val ((e.symm_apply_apply p).symm.trans (congrArg e.symm h))

theorem affineProduct_extreme_iff (hK : Convex ℝ K) (e : K≃(∀ i,A i)) (he : IsAffineProductOn hK e)
    (x : K) : x.val∈K.extremePoints ℝ ↔ ∀ i,(e x i).val∈(A i).extremePoints ℝ := by
  constructor
  · intro hx i
    refine (mem_extremePoints_iff_left.2 ⟨(e x i).property,?_⟩)
    rintro u hu v hv ⟨a,b,ha,hb,hab,heq⟩
    let k (z : A i) := Function.update (e x) i z
    let u' : A i := ⟨u,hu⟩
    let v' : A i := ⟨v,hv⟩
    have hcoord (j : I) :
        a • (k u' j).val+b • (k v' j).val=(e x j).val := by
      by_cases hh : j=i
      · subst j
        simpa only [k,Function.update_self] using heq
      · simp only [k,Function.update_of_ne hh,← add_smul,hab,one_smul]
    have hsum := affineProduct_inverse_combination hK e he a b ha.le hb.le hab
      (k u') (k v') (e x) hcoord
    rw [e.symm_apply_apply] at hsum
    have eu : e.symm (k u')=x := Subtype.ext
      ((mem_extremePoints_iff_left.1 hx).2 (e.symm (k u')).val (e.symm (k u')).property
        (e.symm (k v')).val (e.symm (k v')).property ⟨a,b,ha,hb,hab,hsum⟩)
    have he' := congrArg (fun z : K => (e z i).val) eu
    simpa only [e.apply_symm_apply,k,Function.update_self] using he'
  · intro hx
    refine mem_extremePoints_iff_left.2 ⟨x.property,?_⟩
    rintro u hu v hv ⟨a,b,ha,hb,hab,heq⟩
    let z : K := ⟨a • u+b • v,hK hu hv ha.le hb.le hab⟩
    have ez : z=x := Subtype.ext heq
    have eu : (⟨u,hu⟩ : K)=x := e.injective (by
      funext i
      apply Subtype.ext
      have hn := he ⟨u,hu⟩ ⟨v,hv⟩ a b ha.le hb.le hab i
      rw [← show z=⟨a • u+b • v,hK hu hv ha.le hb.le hab⟩ from rfl,ez] at hn
      exact (mem_extremePoints_iff_left.1 (hx i)).2 _ (e ⟨u,hu⟩ i).property _
        (e ⟨v,hv⟩ i).property ⟨a,b,ha,hb,hab,hn.symm⟩)
    exact congrArg Subtype.val eu

/-- Every non-point factor in such a product presentation has a
second extreme point. If just one extreme is available in this
factor, moving only that coordinate produces the forbidden
translate of every extreme point of the whole original convex set. -/
theorem nontrivial_factor_second_extreme (hK : Convex ℝ K) (e : K≃(∀ i,A i))
    (he : IsAffineProductOn hK e) (h : ExtremePairConditions K) (x : K)
    (hx : x.val∈K.extremePoints ℝ) (i : I) (hi : Nontrivial (A i)) :
    ∃ z : A i,z.val∈(A i).extremePoints ℝ∧z≠e x i := by
  classical
  by_contra bad
  have only (z : A i) (hz : z.val∈(A i).extremePoints ℝ) : z=e x i := by
    by_contra ne
    exact bad ⟨z,hz,ne⟩
  let _ := hi
  obtain ⟨u,hu⟩ := exists_ne (e x i)
  let y := e.symm (Function.update (e x) i u)
  have hn : y≠x := by
    intro h
    have eu := congrArg (fun w : K => e w i) h
    exact hu (by simpa only [y,e.apply_symm_apply,Function.update_self] using eu)
  have dom (d : V) (hd : d∈K.extremePoints ℝ) : y.val+d-x.val∈K := by
    let D : K := ⟨d,(mem_extremePoints.1 hd).1⟩
    let v := e.symm (Function.update (e D) i u)
    have hmid := (affineProduct_sum_eq_iff hK e he y D v x (1/2) (1/2)
      (by norm_num) (by norm_num) (by norm_num)).2
    have hmid' := hmid (by
      intro j
      by_cases hj : j=i
      · subst j
        have hD := only (e D i) ((affineProduct_extreme_iff hK e he D).1 hd i)
        simp only [y,v,e.apply_symm_apply,Function.update_self,hD]
      · simp only [y,v,e.apply_symm_apply,Function.update_of_ne hj]
        abel)
    have hh : y.val+d=v.val+x.val := by
      have hEq : (1/2 : ℝ) • (y.val+d)=(1/2 : ℝ) • (v.val+x.val) := by
        simpa only [smul_add] using hmid'
      exact (smul_right_injective _ (show (1/2 : ℝ)≠0 by norm_num)) hEq
    have ev : y.val+d-x.val=v.val := by rw [hh,add_sub_cancel_right]
    exact ev ▸ v.property
  exact hn (Subtype.ext (h.domination x.val hx y.val y.property dom))

#print axioms affineProduct_extreme_iff
#print axioms nontrivial_factor_second_extreme

end AffineCore
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical
open InvariantsAndUniversality.MeasureGeometry

section FactorTest
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
  {I : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {A : ∀ i,Set (F i)}

theorem nontrivial_factor_unique (hK : Convex ℝ K) (e : K≃(∀ i,A i)) (he : IsAffineProductOn hK e)
    (h : ExtremePairConditions K) (x : K) (hx : x.val∈K.extremePoints ℝ)
    {i j : I} (hi : Nontrivial (A i)) (hj : Nontrivial (A j)) :
    i=j := by
  classical
  by_contra hij
  obtain ⟨a,ha,hA⟩ := nontrivial_factor_second_extreme hK e he h x hx i hi
  obtain ⟨b,hb,hB⟩ := nontrivial_factor_second_extreme hK e he h x hx j hj
  let U := Function.update (e x) i a
  let V := Function.update (e x) j b
  let W := Function.update U j b
  let u := e.symm U
  let v := e.symm V
  let w := e.symm W
  have ht (k : I) : (e x k).val∈(A k).extremePoints ℝ := (affineProduct_extreme_iff hK e he x).1 hx k
  have preserve (a : ∀ i,A i) (k : I) (z : A k) (hz : z.val∈(A k).extremePoints ℝ)
      (ha : ∀ i,(a i).val∈(A i).extremePoints ℝ) (i : I) :
      (Function.update a k z i).val∈(A i).extremePoints ℝ := by
    by_cases h : i=k
    · subst i
      simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne h] using ha i
  have hU := preserve (e x) i a ha ht
  have hV := preserve (e x) j b hb ht
  have hW := preserve U j b hb hU
  have hu : u.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK e he u).2 (by
    simpa only [u,e.apply_symm_apply] using hU)
  have hv : v.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK e he v).2 (by
    simpa only [v,e.apply_symm_apply] using hV)
  have hw : w.val∈K.extremePoints ℝ := (affineProduct_extreme_iff hK e he w).2 (by
    simpa only [w,e.apply_symm_apply] using hW)
  have e₁ : x≠u := by
    intro heq
    have eq := congrArg (fun z : K => e z i) heq
    exact hA (by simpa only [u,U,e.apply_symm_apply,Function.update_self] using eq.symm)
  have e₂ : x≠v := by
    intro heq
    have eq := congrArg (fun z : K => e z j) heq
    exact hB (by simpa only [v,V,e.apply_symm_apply,Function.update_self] using eq.symm)
  have e₃ : x≠w := by
    intro heq
    have eq := congrArg (fun z : K => e z j) heq
    exact hB (by simpa only [w,W,e.apply_symm_apply,Function.update_self] using eq.symm)
  have hsum := (affineProduct_sum_eq_iff hK e he x w u v (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)).2 (by
      intro k
      by_cases hki : k=i
      · subst k
        simp only [u,v,w,U,V,W,e.apply_symm_apply,Function.update_of_ne hij,Function.update_self]
        abel
      · by_cases hkj : k=j
        · subst k
          simp only [u,v,w,U,V,W,e.apply_symm_apply,Function.update_of_ne hki,Function.update_self]
        · simp only [u,v,w,U,V,W,e.apply_symm_apply,Function.update_of_ne hki,Function.update_of_ne hkj])
  have hs : x.val+w.val=u.val+v.val := (smul_right_injective _ (show (1/2 : ℝ)≠0 by norm_num))
    (by simpa only [smul_add] using hsum)
  rcases h.unique_midpair x.val hx w.val hw (fun heq => e₃ (Subtype.ext heq))
      u.val hu v.val hv hs with h₁|h₂
  · exact e₁ (Subtype.ext h₁.1)
  · exact e₂ (Subtype.ext h₂.1)

theorem exactly_one_nontrivial_factor (hK : Convex ℝ K) (e : K≃(∀ i,A i)) (he : IsAffineProductOn hK e)
    (h : ExtremePairConditions K) (x : K) (hx : x.val∈K.extremePoints ℝ) (hK' : Nontrivial K) :
    ∃! i,Nontrivial (A i) := by
  have ex : ∃ i,Nontrivial (A i) := by
    by_contra bad
    obtain ⟨u,v,hn⟩ := hK'.exists_pair_ne
    apply hn
    apply e.injective
    funext i
    have hi : Subsingleton (A i) := not_nontrivial_iff_subsingleton.1 (fun h => bad ⟨i,h⟩)
    exact hi.elim _ _
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => nontrivial_factor_unique hK e he h x hx hj hi⟩

theorem translatedSet_extreme {c x : V} :
    x∈(translatedSet K c).extremePoints ℝ ↔ x+c∈K.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left,mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro u hu v hv ⟨a,b,ha,hb,hab,he⟩
    have eq : a • (u-c)+b • (v-c)=x := by
      simp only [smul_sub]
      have e : a • c+b • c=c := by rw [← add_smul,hab,one_smul]
      rw [show a • u-a • c+(b • v-b • c)=a • u+b • v-(a • c+b • c) by abel,e,he,add_sub_cancel_right]
    have hu' : u-c∈translatedSet K c := by
      change u-c+c∈K
      rwa [sub_add_cancel]
    have hv' : v-c∈translatedSet K c := by
      change v-c+c∈K
      rwa [sub_add_cancel]
    have eh := h _ hu' _ hv' ⟨a,b,ha,hb,hab,eq⟩
    rw [sub_eq_iff_eq_add] at eh
    exact eh
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro u hu v hv ⟨a,b,ha,hb,hab,he⟩
    have eq : a • (u+c)+b • (v+c)=x+c := by
      simp only [smul_add]
      have e : a • c+b • c=c := by rw [← add_smul,hab,one_smul]
      rw [show a • u+a • c+(b • v+b • c)=a • u+b • v+(a • c+b • c) by abel,e,he]
    exact add_right_cancel (h _ hu _ hv ⟨a,b,ha,hb,hab,eq⟩)

theorem ExtremePairConditions.translate (h : ExtremePairConditions K) (c : V) :
    ExtremePairConditions (translatedSet K c) := by
  constructor
  · intro x hx y hy hxy u hu v hv he
    have H := h.unique_midpair (x+c) (translatedSet_extreme.1 hx) (y+c) (translatedSet_extreme.1 hy)
      (fun e => hxy (add_right_cancel e))
      (u+c) (translatedSet_extreme.1 hu) (v+c) (translatedSet_extreme.1 hv)
      (by
        calc
          _=x+y+(c+c) := by abel
          _=u+v+(c+c) := by rw [he]
          _=_ := by abel)
    rcases H with e|e
    · exact Or.inl ⟨add_right_cancel e.1,add_right_cancel e.2⟩
    · exact Or.inr ⟨add_right_cancel e.1,add_right_cancel e.2⟩
  · intro e he x hx h'
    apply add_right_cancel (b := c)
    apply h.domination _ (translatedSet_extreme.1 he) _ hx
    intro d hd
    have hD : d-c∈(translatedSet K c).extremePoints ℝ := translatedSet_extreme.2 (by
      simpa only [sub_add_cancel] using hd)
    have hh := h' _ hD
    change x+(d-c)-e+c∈K at hh
    convert hh using 1
    abel

#print axioms nontrivial_factor_unique
#print axioms exactly_one_nontrivial_factor
#print axioms ExtremePairConditions.translate

end FactorTest
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical
open InvariantsAndUniversality.MeasureGeometry

section RefinedRows
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
  {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {A : ∀ i,Set (F i)} {P : I→V→ₗ[ℝ] V} {Q : J→V→ₗ[ℝ] V}

theorem presentationRow_affine (E : CenteredAffinePresentation K A)
    (hA : ∀ i,Convex ℝ (A i)) (i : I) (u v : A i)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    (E.row i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
      a • (E.row i u).val+b • (E.row i v).val := by
  let r : A i := ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩
  let x : K := ⟨a • (E.row i u).val+b • (E.row i v).val,E.convex (E.row i u).property
    (E.row i v).property ha hb hab⟩
  have hh : E.row i r=x := by
    apply E.equiv.injective
    funext j
    apply Subtype.ext
    have he := E.affine (E.row i u) (E.row i v) a b ha hb hab j
    by_cases h : j=i
    · subst j
      rw [E.row_self,E.row_self] at he
      change (E.equiv (E.row i r) i).val=(E.equiv x i).val
      rw [E.row_self]
      exact he.symm
    · rw [E.row_other h,E.row_other h] at he
      rw [E.row_other h]
      exact (he.trans (by simp)).symm
  exact congrArg Subtype.val hh

theorem presentationRow_fixed (E : CenteredAffinePresentation K A)
    (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K) (i : I) (u : A i) :
    P i (E.row i u).val=(E.row i u).val := by
  rw [hPA i (E.row i u).property,E.coordinate_of_mem i (E.row i u).property,E.row_self]

theorem presentationRow_eq_of_mem (E : CenteredAffinePresentation K A)
    (hP : CenteredProduct K I P) (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K)
    (i : I) (x : K) (hx : x.val∈P i '' K) : E.row i (E.equiv x i)=x := by
  have e : (E.row i (E.equiv x i)).val=P i x.val :=
    (hPA i x.property).trans (E.coordinate_of_mem i x.property) |>.symm
  obtain ⟨v,_,hv⟩ := hx
  apply Subtype.ext
  rw [e,← hv,hP.diag]


noncomputable def assembleRefinedRow (hQ : CenteredProduct K J Q) (i : I)
    (v : ∀ j,(P i '' K∩Q j '' K : Set V)) : K :=
  hQ.productEquiv.symm (fun j => ⟨(v j).val,(v j).property.2⟩)

theorem assembleRefinedRow_read (hQ : CenteredProduct K J Q) (i : I)
    (v : ∀ j,(P i '' K∩Q j '' K : Set V)) (j : J) :
    Q j (assembleRefinedRow hQ i v).val=(v j).val :=
  hQ.productEquiv_symm_val _ _

theorem assembleRefinedRow_mem (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hc : ∀ i j,(P i).comp (Q j)=(Q j).comp (P i)) (i : I)
    (v : ∀ j,(P i '' K∩Q j '' K : Set V)) :
    (assembleRefinedRow hQ i v).val∈P i '' K := by
  refine ⟨_,(assembleRefinedRow hQ i v).property,?_⟩
  apply hQ.detect
  intro j
  rw [← commute_apply_of_comp hc i j,assembleRefinedRow_read]
  obtain ⟨w,_,he⟩ := (v j).property.1
  rw [← he,hP.diag]

noncomputable def refinedOriginalFactorEquiv (E : CenteredAffinePresentation K A)
    (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K)
    (hC : ∀ i j,(P i).comp (Q j)=(Q j).comp (P i)) (i : I) :
    A i ≃ (∀ j,(P i '' K∩Q j '' K : Set V)) where
  toFun u := hP.refinementForward hQ hC (E.row i u) i
  invFun v := E.equiv (assembleRefinedRow hQ i v) i
  left_inv u := by
    have hR : assembleRefinedRow hQ i (hP.refinementForward hQ hC (E.row i u) i)=E.row i u := by
      apply Subtype.ext
      apply hQ.detect
      intro j
      have hstep := hQ.productEquiv_symm_val
        (fun j => (⟨(hP.refinementForward hQ hC (E.row i u) i j).val,
          (hP.refinementForward hQ hC (E.row i u) i j).property.2⟩ : Q j '' K)) j
      change Q j (assembleRefinedRow hQ i (hP.refinementForward hQ hC (E.row i u) i)).val=
        P i (Q j (E.row i u).val) at hstep
      rw [commute_apply_of_comp hC i j,presentationRow_fixed E hPA] at hstep
      exact hstep
    change E.equiv (assembleRefinedRow hQ i (hP.refinementForward hQ hC (E.row i u) i)) i=u
    rw [hR,E.row_self]
  right_inv v := by
    have hR : E.row i (E.equiv (assembleRefinedRow hQ i v) i)=assembleRefinedRow hQ i v :=
      presentationRow_eq_of_mem E hP hPA i _ (assembleRefinedRow_mem hP hQ hC i v)
    change hP.refinementForward hQ hC (E.row i (E.equiv (assembleRefinedRow hQ i v) i)) i=v
    rw [hR]
    funext j
    apply Subtype.ext
    change P i (Q j (assembleRefinedRow hQ i v).val)=(v j).val
    have hstep := hQ.productEquiv_symm_val (fun j => (⟨(v j).val,(v j).property.2⟩ : Q j '' K)) j
    change Q j (assembleRefinedRow hQ i v).val=(v j).val at hstep
    rw [hstep]
    obtain ⟨w,_,hh⟩ := (v j).property.1
    rw [← hh,hP.diag]

theorem refinedOriginalFactorEquiv_affine (E : CenteredAffinePresentation K A)
    (hA : ∀ i,Convex ℝ (A i)) (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K)
    (hC : ∀ i j,(P i).comp (Q j)=(Q j).comp (P i)) (i : I) :
    IsAffineProductOn (hA i) (refinedOriginalFactorEquiv E hP hQ hPA hC i) := by
  intro u v a b ha hb hab j
  change P i (Q j (E.row i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val)=
    a • P i (Q j (E.row i u).val)+b • P i (Q j (E.row i v).val)
  rw [presentationRow_affine E hA i u v a b ha hb hab]
  simp only [map_add,map_smul]

theorem refined_row_unique_nontrivial (E : CenteredAffinePresentation K A)
    (hA : ∀ i,Convex ℝ (A i)) (ha : ∀ i,ExtremePairConditions (A i))
    (he : ∀ i,((A i).extremePoints ℝ).Nonempty) (hn : ∀ i,Nontrivial (A i))
    (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K)
    (hC : ∀ i j,(P i).comp (Q j)=(Q j).comp (P i)) (i : I) :
    ∃! j,Nontrivial ↥(P i '' K∩Q j '' K : Set V) := by
  obtain ⟨x,hx⟩ := he i
  exact exactly_one_nontrivial_factor (hA i) (refinedOriginalFactorEquiv E hP hQ hPA hC i)
    (refinedOriginalFactorEquiv_affine E hA hP hQ hPA hC i) (ha i)
    ⟨x,(mem_extremePoints.1 hx).1⟩ hx (hn i)

#print axioms refinedOriginalFactorEquiv_affine
#print axioms refined_row_unique_nontrivial

end RefinedRows
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical
open InvariantsAndUniversality.MeasureGeometry

section Matching
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
  {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}
  {P : I→V→ₗ[ℝ] V} {Q : J→V→ₗ[ℝ] V}

noncomputable def uniqueRowColEquiv (R : I→J→Prop)
    (h₁ : ∀ i,∃! j,R i j) (h₂ : ∀ j,∃! i,R i j) : I≃J :=
  Equiv.ofBijective (fun i => (h₁ i).exists.choose) (by
    have h (i : I) : R i (h₁ i).exists.choose := (h₁ i).exists.choose_spec
    constructor
    · intro i k he
      obtain ⟨v,_,hv⟩ := h₂ ((h₁ i).exists.choose)
      have hk : R k (h₁ i).exists.choose := by
        rw [show (h₁ i).exists.choose=(h₁ k).exists.choose from he]
        exact h k
      exact (hv i (h i)).trans (hv k hk).symm
    · intro j
      obtain ⟨i,hi,_⟩ := h₂ j
      refine ⟨i,?_⟩
      obtain ⟨k,_,hk⟩ := h₁ i
      exact (hk _ (h i)).trans (hk _ hi).symm)

theorem uniqueRowColEquiv_rel (R : I→J→Prop)
    (h₁ : ∀ i,∃! j,R i j) (h₂ : ∀ j,∃! i,R i j) (i : I) :
    R i (uniqueRowColEquiv R h₁ h₂ i) := (h₁ i).exists.choose_spec

theorem projection_intersection_only_zero (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (i : I) (j : J) (h : ¬ Nontrivial ↥(P i '' K∩Q j '' K : Set V))
    (x : V) (hx : x∈P i '' K∩Q j '' K) : x=0 := by
  have hz : (0:V)∈P i '' K∩Q j '' K :=
    ⟨⟨0,hP.zero_mem,map_zero _⟩,⟨0,hQ.zero_mem,map_zero _⟩⟩
  have hs := not_nontrivial_iff_subsingleton.1 h
  exact congrArg Subtype.val (hs.elim (⟨x,hx⟩ : ↥(P i '' K∩Q j '' K : Set V)) ⟨0,hz⟩)

theorem matched_projection_eq (hP : CenteredProduct K I P) (hQ : CenteredProduct K J Q)
    (hC : ∀ i j,(P i).comp (Q j)=(Q j).comp (P i))
    (σ : I≃J) (row : ∀ i j,Nontrivial ↥(P i '' K∩Q j '' K : Set V) → j=σ i)
    (col : ∀ i j,Nontrivial ↥(P i '' K∩Q j '' K : Set V) → i=σ.symm j)
    (i : I) (x : K) : P i x.val=Q (σ i) x.val := by
  let j := σ i
  have hR : P i (Q j x.val)=Q j x.val := by
    apply hP.detect
    intro k
    by_cases hk : k=i
    · subst k
      exact hP.diag i _
    · rw [hP.off hk]
      symm
      exact projection_intersection_only_zero hP hQ k j
        (fun h => hk ((col k j h).trans (σ.symm_apply_apply i)))
        _ (hP.refinement_coordinate_mem hQ hC x k j)
  have hL : Q j (P i x.val)=P i x.val := by
    apply hQ.detect
    intro k
    by_cases hk : k=j
    · subst k
      exact hQ.diag j _
    · rw [hQ.off hk]
      symm
      rw [← commute_apply_of_comp hC i k]
      exact projection_intersection_only_zero hP hQ i k (fun h => hk (row i k h))
        _ (hP.refinement_coordinate_mem hQ hC x i k)
  exact hL.symm.trans ((commute_apply_of_comp hC i j x.val).symm.trans hR)

theorem presentation_coordinate_fibre (E : CenteredAffinePresentation K A)
    (hPA : ∀ i,Set.EqOn (P i) (E.coordinate i) K) (i : I) (x y : K) :
    E.equiv x i=E.equiv y i ↔ P i x.val=P i y.val := by
  have hx := (hPA i x.property).trans (E.coordinate_of_mem i x.property)
  have hy := (hPA i y.property).trans (E.coordinate_of_mem i y.property)
  rw [hx,hy]
  constructor
  · intro h
    rw [h]
  · intro h
    have hxy : E.row i (E.equiv x i)=E.row i (E.equiv y i) := Subtype.ext h
    exact ((E.row_self i _).symm.trans (congrArg (fun w : K => E.equiv w i) hxy)).trans (E.row_self i _)

noncomputable def coordinateEquivFromFibres (E : CenteredAffinePresentation K A)
    (D : CenteredAffinePresentation K B) (σ : I≃J)
    (h : ∀ i (x y : K),E.equiv x i=E.equiv y i ↔ D.equiv x (σ i)=D.equiv y (σ i))
    (i : I) : A i≃B (σ i) where
  toFun u := D.equiv (E.row i u) (σ i)
  invFun v := E.equiv (D.row (σ i) v) i
  left_inv u := by
    have e := (h i (D.row (σ i) (D.equiv (E.row i u) (σ i))) (E.row i u)).2
      (D.row_self (σ i) _)
    exact e.trans (E.row_self i _)
  right_inv v := by
    have e := (h i (E.row i (E.equiv (D.row (σ i) v) i)) (D.row (σ i) v)).1
      (E.row_self i _)
    exact e.trans (D.row_self (σ i) _)

theorem coordinateEquivFromFibres_read (E : CenteredAffinePresentation K A)
    (D : CenteredAffinePresentation K B) (σ : I≃J)
    (h : ∀ i (x y : K),E.equiv x i=E.equiv y i ↔ D.equiv x (σ i)=D.equiv y (σ i))
    (i : I) (x : K) :
    coordinateEquivFromFibres E D σ h i (E.equiv x i)=D.equiv x (σ i) :=
  (h i (E.row i (E.equiv x i)) x).1 (E.row_self i _)

theorem coordinateEquivFromFibres_affine (E : CenteredAffinePresentation K A)
    (D : CenteredAffinePresentation K B) (hA : ∀ i,Convex ℝ (A i)) (σ : I≃J)
    (h : ∀ i (x y : K),E.equiv x i=E.equiv y i ↔ D.equiv x (σ i)=D.equiv y (σ i))
    (i : I) (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    (coordinateEquivFromFibres E D σ h i ⟨a • u.val+b • v.val,
        hA i u.property v.property ha hb hab⟩).val=
      a • (coordinateEquivFromFibres E D σ h i u).val+b • (coordinateEquivFromFibres E D σ h i v).val := by
  let x : K := ⟨a • (E.row i u).val+b • (E.row i v).val,E.convex (E.row i u).property
    (E.row i v).property ha hb hab⟩
  have e : E.row i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩=x :=
    Subtype.ext (presentationRow_affine E hA i u v a b ha hb hab)
  change (D.equiv (E.row i ⟨a • u.val+b • v.val,_⟩) (σ i)).val=_
  rw [e]
  exact D.affine (E.row i u) (E.row i v) a b ha hb hab (σ i)

theorem centered_extreme_product_reconstruction
    (E : CenteredAffinePresentation K A) (D : CenteredAffinePresentation K B)
    (hspan : Submodule.span ℝ K=⊤) (hK : HasNoTranslationSymmetry K)
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hA' : ∀ i,ExtremePairConditions (A i)) (hB' : ∀ j,ExtremePairConditions (B j))
    (heA : ∀ i,((A i).extremePoints ℝ).Nonempty) (heB : ∀ j,((B j).extremePoints ℝ).Nonempty)
    (hnA : ∀ i,Nontrivial (A i)) (hnB : ∀ j,Nontrivial (B j)) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃B (σ i)),
      (∀ i x, f i (E.equiv x i)=D.equiv x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) := by
  obtain ⟨P,hPA,hP⟩ := E.induce_linear hspan
  obtain ⟨Q,hQB,hQ⟩ := D.induce_linear hspan
  have hC (i j) := hP.commute hQ hK hspan i j
  let R (i j) := Nontrivial ↥(P i '' K∩Q j '' K : Set V)
  have h₁ (i : I) : ∃! j,R i j := refined_row_unique_nontrivial E hA hA' heA hnA hP hQ hPA hC i
  have h₂ (j : J) : ∃! i,R i j := by
    have h := refined_row_unique_nontrivial D hB hB' heB hnB hQ hP hQB (fun j i => (hC i j).symm) j
    simpa only [R,inter_comm] using h
  let σ := uniqueRowColEquiv R h₁ h₂
  have r (i j) (h : R i j) : j=σ i := by
    obtain ⟨j',_,hj'⟩ := h₁ i
    exact (hj' j h).trans (hj' _ (uniqueRowColEquiv_rel R h₁ h₂ i)).symm
  have c (i j) (h : R i j) : i=σ.symm j := by
    apply σ.injective
    rw [σ.apply_symm_apply]
    exact (r i j h).symm
  have hpq (i : I) (x : K) : P i x.val=Q (σ i) x.val := matched_projection_eq hP hQ hC σ r c i x
  have hf (i) (x y : K) : E.equiv x i=E.equiv y i ↔ D.equiv x (σ i)=D.equiv y (σ i) := by
    rw [presentation_coordinate_fibre E hPA,presentation_coordinate_fibre D hQB,hpq i x,hpq i y]
  exact ⟨σ,coordinateEquivFromFibres E D σ hf,coordinateEquivFromFibres_read E D σ hf,
    coordinateEquivFromFibres_affine E D hA σ hf⟩

#print axioms matched_projection_eq
#print axioms centered_extreme_product_reconstruction

end Matching
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical
open InvariantsAndUniversality.MeasureGeometry

section Uncentered
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
  {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}

theorem translateFactor_affine {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {X : Set V} {Y : Set W} (hX : Convex ℝ X) (c : V) (d : W)
    (e : translatedSet X c ≃ translatedSet Y d)
    (he : ∀ (u v : translatedSet X c) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
      (e ⟨a • u.val+b • v.val,translatedSet_convex hX c u.property v.property ha hb hab⟩).val=
      a • (e u).val+b • (e v).val)
    (x y : X) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    let g := (translateEquiv X c).trans (e.trans (translateEquiv Y d).symm)
    (g ⟨a • x.val+b • y.val,hX x.property y.property ha hb hab⟩).val=
      a • (g x).val+b • (g y).val := by
  let u := translateEquiv X c x
  let v := translateEquiv X c y
  have h : translateEquiv X c ⟨a • x.val+b • y.val,hX x.property y.property ha hb hab⟩=
      ⟨a • u.val+b • v.val,translatedSet_convex hX c u.property v.property ha hb hab⟩ := by
    apply Subtype.ext
    change a • x.val+b • y.val-c=a • (x.val-c)+b • (y.val-c)
    simp only [smul_sub]
    have hh : a • c+b • c=c := by rw [← add_smul,hab,one_smul]
    calc
      _=a • x.val+b • y.val-(a • c+b • c) := by rw [hh]
      _=_ := by abel
  change (e (translateEquiv X c ⟨a • x.val+b • y.val,_⟩)).val+d=
    a • ((e u).val+d)+b • ((e v).val+d)
  rw [h,he u v a b ha hb hab]
  simp only [smul_add]
  have hh : a • d+b • d=d := by rw [← add_smul,hab,one_smul]
  calc
    _=a • (e u).val+b • (e v).val+(a • d+b • d) := by rw [hh]
    _=_ := by abel

theorem coordinate_translate_read (hK : Convex ℝ K) (e : K≃(∀ i,A i))
    (he : IsAffineProductOn hK e) (c x : K) (i : I) :
    (recenteredAffinePresentation hK e he c).equiv (centeredEquiv K c.val x) i=
      translateEquiv (A i) (e c i).val (e x i) := by
  apply Subtype.ext
  change (recenteredProductEquiv e c (centeredEquiv K c.val x) i).val=_
  rw [recenteredProductEquiv_val,Equiv.symm_apply_apply]
  rfl

theorem uncentered_extreme_product_reconstruction
    (hK : Convex ℝ K) (h0 : HasNoTranslationSymmetry K) (c : K)
    (E : K≃(∀ i,A i)) (D : K≃(∀ j,B j))
    (hE : IsAffineProductOn hK E) (hD : IsAffineProductOn hK D)
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hA' : ∀ i,ExtremePairConditions (A i)) (hB' : ∀ j,ExtremePairConditions (B j))
    (heA : ∀ i,((A i).extremePoints ℝ).Nonempty) (heB : ∀ j,((B j).extremePoints ℝ).Nonempty)
    (hnA : ∀ i,Nontrivial (A i)) (hnB : ∀ j,Nontrivial (B j)) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃B (σ i)),
      (∀ i x, f i (E x i)=D x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) := by
  let E' := recenteredAffinePresentation hK E hE c
  let D' := recenteredAffinePresentation hK D hD c
  let tA (i : I) := translateEquiv (A i) (E c i).val
  let tB (j : J) := translateEquiv (B j) (D c j).val
  have haC (i) : Convex ℝ (recenteredFactors E c i) := translatedSet_convex (hA i) _
  have hbC (j) : Convex ℝ (recenteredFactors D c j) := translatedSet_convex (hB j) _
  have haE (i) : ((recenteredFactors E c i).extremePoints ℝ).Nonempty := by
    obtain ⟨x,hx⟩ := heA i
    exact ⟨x-(E c i).val,translatedSet_extreme.2 (by simpa only [sub_add_cancel] using hx)⟩
  have hbE (j) : ((recenteredFactors D c j).extremePoints ℝ).Nonempty := by
    obtain ⟨x,hx⟩ := heB j
    exact ⟨x-(D c j).val,translatedSet_extreme.2 (by simpa only [sub_add_cancel] using hx)⟩
  have haN (i) : Nontrivial (recenteredFactors E c i) := by
    obtain ⟨x,y,h⟩ := (hnA i).exists_pair_ne
    exact ⟨⟨tA i x,tA i y,(tA i).injective.ne h⟩⟩
  have hbN (j) : Nontrivial (recenteredFactors D c j) := by
    obtain ⟨x,y,h⟩ := (hnB j).exists_pair_ne
    exact ⟨⟨tB j x,tB j y,(tB j).injective.ne h⟩⟩
  obtain ⟨σ,g,hg,ag⟩ := centered_extreme_product_reconstruction E' D'
    (centeredSet_span K c.val) (centeredSet_noTranslation _ h0) haC hbC
    (fun i => (hA' i).translate _) (fun j => (hB' j).translate _) haE hbE haN hbN
  let f (i) := (tA i).trans ((g i).trans (tB (σ i)).symm)
  refine ⟨σ,f,?_,?_⟩
  · intro i x
    have h := hg i (centeredEquiv K c.val x)
    change g i (E'.equiv (centeredEquiv K c.val x) i)=D'.equiv (centeredEquiv K c.val x) (σ i) at h
    rw [show E'.equiv (centeredEquiv K c.val x) i=tA i (E x i) from coordinate_translate_read hK E hE c x i,
      show D'.equiv (centeredEquiv K c.val x) (σ i)=tB (σ i) (D x (σ i)) from coordinate_translate_read hK D hD c x _] at h
    exact (congrArg (tB (σ i)).symm h).trans ((tB (σ i)).symm_apply_apply _)
  · intro i u v a b ha hb hab
    exact translateFactor_affine (hA i) (E c i).val (D c (σ i)).val (g i) (ag i) u v a b ha hb hab

theorem extreme_no_translation (x : V) (hx : x∈K.extremePoints ℝ) :
    HasNoTranslationSymmetry K := by
  intro d h
  have he := (mem_extremePoints_iff_left.1 hx)
  have h₁ : x+d∈K := (h x).1 he.1
  have h₂ : x-d∈K := (h (x-d)).2 (by simpa only [sub_add_cancel] using he.1)
  have em : (1/2:ℝ) • (x+d)+(1/2:ℝ) • (x-d)=x := by
    rw [smul_add,smul_sub]
    calc
      _=(1/2:ℝ) • x+(1/2:ℝ) • x := by abel
      _=x := by rw [← add_smul]; norm_num
  have ez := he.2 _ h₁ _ h₂ ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,em⟩
  exact add_left_cancel (ez.trans (add_zero x).symm)

@[expose] def fullPiEquiv (A : ∀ i,Set (F i)) : ↥(univ.pi A)≃(∀ i,A i) where
  toFun x i := ⟨x.val i,(mem_univ_pi.1 x.property) i⟩
  invFun y := ⟨fun i => (y i).val,mem_univ_pi.2 (fun i => (y i).property)⟩
  left_inv _x := Subtype.ext rfl
  right_inv _y := funext (fun _i => Subtype.ext rfl)

def IsAffineTupleEquiv (hA : ∀ i,Convex ℝ (A i)) (T : (∀ i,A i)≃(∀ j,B j)) : Prop :=
  ∀ (x y : ∀ i,A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (j : J),
    (T (fun i => ⟨a • (x i).val+b • (y i).val,hA i (x i).property (y i).property ha hb hab⟩) j).val=
      a • (T x j).val+b • (T y j).val

/-- No local convexity, completeness or compactness: actual affine
bijections of products under the two extreme-point hypotheses. -/
theorem extreme_product_coordinate_map
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hA' : ∀ i,ExtremePairConditions (A i)) (hB' : ∀ j,ExtremePairConditions (B j))
    (heA : ∀ i,((A i).extremePoints ℝ).Nonempty) (heB : ∀ j,((B j).extremePoints ℝ).Nonempty)
    (hnA : ∀ i,Nontrivial (A i)) (hnB : ∀ j,Nontrivial (B j))
    (T : (∀ i,A i)≃(∀ j,B j)) (hT : IsAffineTupleEquiv hA T) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃B (σ i)),
      (∀ i x, f i (x i)=T x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) := by
  have heA₀ := heA
  choose e he using heA₀
  let K := univ.pi A
  let c : K := ⟨e,mem_univ_pi.2 (fun i => (mem_extremePoints.1 (he i)).1)⟩
  have hc : c.val∈K.extremePoints ℝ := by
    change c.val∈(univ.pi A).extremePoints ℝ
    rw [extremePoints_pi]
    exact mem_univ_pi.2 he
  have hK : Convex ℝ K := convex_pi (fun i _ => hA i)
  let E := fullPiEquiv A
  let D := E.trans T
  have hE : IsAffineProductOn hK E := by intro x y a b ha hb hab i; rfl
  have hD : IsAffineProductOn hK D := by
    intro x y a b ha hb hab j
    exact hT (E x) (E y) a b ha hb hab j
  obtain ⟨σ,f,hr,hf⟩ := uncentered_extreme_product_reconstruction hK (extreme_no_translation c.val hc)
    c E D hE hD hA hB hA' hB' heA heB hnA hnB
  exact ⟨σ,f,fun i x => by simpa only [D,Equiv.trans_apply,E,Equiv.apply_symm_apply] using hr i (E.symm x),hf⟩

#print axioms uncentered_extreme_product_reconstruction
#print axioms extreme_product_coordinate_map

end Uncentered
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

namespace InvariantsUniversality.MeasureGeometry.ExtremeProducts
open Set Function
open scoped Topology BigOperators Classical

section ExactEndpoint
variable {I J : Type*} {F : I→Type*} [∀ i,AddCommGroup (F i)] [∀ i,Module ℝ (F i)]
  {G : J→Type*} [∀ j,AddCommGroup (G j)] [∀ j,Module ℝ (G j)]
  {A : ∀ i,Set (F i)} {B : ∀ j,Set (G j)}

section ActualTopology
variable [∀ i,TopologicalSpace (A i)] [∀ j,TopologicalSpace (B j)]

theorem insertCoordinate_continuous {U : I→Type*} [∀ i,TopologicalSpace (U i)]
    (x : ∀ i,U i) (i : I) : Continuous (Function.update x i) := by
  apply continuous_pi
  intro j
  by_cases he : j=i
  · subst j
    rw [show (fun a : U i => Function.update x i a i)=(id : U i→U i) from
      funext (fun a => Function.update_self i a x)]
    exact continuous_id
  · simpa only [Function.update_of_ne he] using (continuous_const (y := x j) :
      Continuous (fun _ : U i => x j))

omit [∀ i,Module ℝ (F i)] [∀ j,Module ℝ (G j)]
  [∀ i,AddCommGroup (F i)] [∀ j,AddCommGroup (G j)] in
/-- This is the actual factor map and its actual inverse: the first
comes from inserting a coordinate and using T, the second from
inserting and using T⁻¹. No compactness or continuity of addition
in the factor topologies is needed. -/
theorem coordinate_factors_continuous (T : (∀ i,A i)≃(∀ j,B j))
    (σ : I≃J) (f : ∀ i,A i≃B (σ i)) (a0 : ∀ i,A i) (b0 : ∀ j,B j)
    (h : ∀ i x,f i (x i)=T x (σ i)) (hT : Continuous T) (hTi : Continuous T.symm) (i : I) :
    ∃ g : A i ≃ₜ B (σ i),g.toEquiv=f i := by
  have hforward (x : A i) : f i x=T (Function.update a0 i x) (σ i) := by
    simpa only [Function.update_self] using h i (Function.update a0 i x)
  have hinverse (x : B (σ i)) : (f i).symm x=T.symm (Function.update b0 (σ i) x) i := by
    apply (f i).injective
    rw [Equiv.apply_symm_apply,h,T.apply_symm_apply,Function.update_self]
  have mf : Continuous (f i) := by
    rw [show (f i : A i→B (σ i))=(fun y => y (σ i))∘T∘Function.update a0 i from funext hforward]
    exact (continuous_apply (σ i)).comp (hT.comp (insertCoordinate_continuous a0 i))
  have mfi : Continuous (f i).symm := by
    rw [show ((f i).symm : B (σ i)→A i)=(fun x => x i)∘T.symm∘Function.update b0 (σ i) from funext hinverse]
    exact (continuous_apply i).comp (hTi.comp (insertCoordinate_continuous b0 (σ i)))
  exact ⟨⟨f i,mf,mfi⟩,rfl⟩

end ActualTopology

/-- Exact printed 13.A.3. Arbitrary products of non-point convex sets
with the two stated extreme-pair properties, arbitrary affine bijection,
and a factor homeomorphism conclusion on these same coordinate maps
whenever the original bijection is a homeomorphism. -/
theorem printed_extreme_product_reconstruction
    (hA : ∀ i,Convex ℝ (A i)) (hB : ∀ j,Convex ℝ (B j))
    (hA' : ∀ i,ExtremePairConditions (A i)) (hB' : ∀ j,ExtremePairConditions (B j))
    (heA : ∀ i,((A i).extremePoints ℝ).Nonempty) (heB : ∀ j,((B j).extremePoints ℝ).Nonempty)
    (hnA : ∀ i,Nontrivial (A i)) (hnB : ∀ j,Nontrivial (B j))
    (T : (∀ i,A i)≃(∀ j,B j)) (hT : IsAffineTupleEquiv hA T) :
    ∃ (σ : I≃J) (f : ∀ i,A i≃B (σ i)),
      (∀ i x, f i (x i)=T x (σ i)) ∧
      (∀ i (u v : A i) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
          (f i ⟨a • u.val+b • v.val,hA i u.property v.property ha hb hab⟩).val=
            a • (f i u).val+b • (f i v).val) ∧
      (∀ (τA : ∀ i,TopologicalSpace (A i)) (τB : ∀ j,TopologicalSpace (B j)),
        let _ := τA
        let _ := τB
        Continuous T → Continuous T.symm → ∀ i,∃ g : A i≃ₜ B (σ i),g.toEquiv=f i) := by
  obtain ⟨σ,f,h,ha⟩ := extreme_product_coordinate_map hA hB hA' hB' heA heB hnA hnB T hT
  let a0 (i : I) : A i := ⟨(heA i).choose,(mem_extremePoints.1 (heA i).choose_spec).1⟩
  let b0 (j : J) : B j := ⟨(heB j).choose,(mem_extremePoints.1 (heB j).choose_spec).1⟩
  refine ⟨σ,f,h,ha,?_⟩
  intro τA τB
  let _ := τA
  let _ := τB
  exact coordinate_factors_continuous T σ f a0 b0 h

#print axioms coordinate_factors_continuous
#print axioms printed_extreme_product_reconstruction

end ExactEndpoint
end InvariantsUniversality.MeasureGeometry.ExtremeProducts

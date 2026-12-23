module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.Normed.Module.MStructure
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

public section

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Function Filter
open scoped Topology BigOperators Classical

section AnchoredBanach
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V}

@[expose] def convexMiddle (hK : Convex ℝ K) (x y : K) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) : K :=
  ⟨a • x.val+b • y.val,hK x.property y.property ha hb hab⟩

/-- The affine property of an actual function on the convex set. -/
def IsAffineOn (hK : Convex ℝ K) (f : K→ℝ) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    f (convexMiddle hK x y a b ha hb hab)=a*f x+b*f y

/-- Embed the anchored affine space into C(K×K) by differences.
Its inherited sup-norm is exactly the oscillation, not merely an
equivalent norm. The image is a closed system of linear equations. -/
noncomputable def oscSubmodule (hK : Convex ℝ K) (o : K) : Submodule ℝ C(K×K,ℝ) where
  carrier := {f | (∀ x y : K,f (x,y)=f (x,o)-f (y,o)) ∧ IsAffineOn hK (fun x => f (x,o))}
  zero_mem' := ⟨by simp,by simp [IsAffineOn]⟩
  add_mem' := by
    rintro f g ⟨df,af⟩ ⟨dg,ag⟩
    refine ⟨?_,?_⟩
    · intro x y
      simp only [ContinuousMap.add_apply,df x y,dg x y]
      ring
    · intro x y a b ha hb hab
      simp only [ContinuousMap.add_apply,af x y a b ha hb hab,ag x y a b ha hb hab]
      ring
  smul_mem' := by
    rintro r f ⟨df,af⟩
    refine ⟨?_,?_⟩
    · intro x y
      simp only [ContinuousMap.smul_apply,smul_eq_mul,df x y]
      ring
    · intro x y a b ha hb hab
      simp only [ContinuousMap.smul_apply,smul_eq_mul,af x y a b ha hb hab]
      ring

abbrev OscAffine (hK : Convex ℝ K) (o : K) := ↥(oscSubmodule hK o)

@[expose] def OscAffine.eval {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) (x : K) : ℝ :=
  f.val (x,o)

theorem OscAffine.difference {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) (x y : K) :
    f.val (x,y)=f.eval x-f.eval y := f.property.1 x y

theorem OscAffine.affine {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) :
    IsAffineOn hK f.eval := f.property.2

theorem OscAffine.anchored {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) : f.eval o=0 := by
  have h := f.difference o o
  simpa only [OscAffine.eval,sub_self] using h

theorem OscAffine.eval_continuous {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) :
    Continuous f.eval := f.val.continuous.comp (continuous_id.prodMk continuous_const)

@[ext] theorem OscAffine.ext {hK : Convex ℝ K} {o : K} {f g : OscAffine hK o}
    (h : ∀ x,f.eval x=g.eval x) : f=g := by
  apply Subtype.ext
  ext ⟨x,y⟩
  rw [f.difference,g.difference,h x,h y]

noncomputable def oscOfAffine (hK : Convex ℝ K) (o : K) (f : K→ℝ)
    (mf : Continuous f) (af : IsAffineOn hK f) (h₀ : f o=0) : OscAffine hK o :=
  ⟨⟨fun z => f z.1-f z.2,(mf.comp continuous_fst).sub (mf.comp continuous_snd)⟩,by
    constructor
    · intro x y
      change f x-f y=(f x-f o)-(f y-f o)
      ring
    · intro x y a b ha hb hab
      change f (convexMiddle hK x y a b ha hb hab)-f o=a*(f x-f o)+b*(f y-f o)
      rw [h₀,sub_zero,sub_zero,sub_zero]
      exact af x y a b ha hb hab⟩

@[simp] theorem oscOfAffine_eval (hK : Convex ℝ K) (o : K) (f : K→ℝ)
    (mf : Continuous f) (af : IsAffineOn hK f) (h₀ : f o=0) (x : K) :
    (oscOfAffine hK o f mf af h₀).eval x=f x := by
  change f x-f o=f x
  rw [h₀,sub_zero]

variable [CompactSpace K]

omit [CompactSpace K] in
theorem oscSubmodule_closed (hK : Convex ℝ K) (o : K) :
    IsClosed (oscSubmodule hK o : Set C(K×K,ℝ)) := by
  have e : (oscSubmodule hK o : Set C(K×K,ℝ))=
      (⋂ x : K,⋂ y : K,{f : C(K×K,ℝ) | f (x,y)=f (x,o)-f (y,o)}) ∩
      ⋂ x : K,⋂ y : K,⋂ a : ℝ,⋂ b : ℝ,⋂ ha : 0≤a,⋂ hb : 0≤b,⋂ hab : a+b=1,
        {f : C(K×K,ℝ) | f (convexMiddle hK x y a b ha hb hab,o)=a*f (x,o)+b*f (y,o)} := by
    ext f
    change ((∀ x y : K,f (x,y)=f (x,o)-f (y,o)) ∧ IsAffineOn hK (fun x => f (x,o))) ↔ _
    simp only [IsAffineOn,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [e]
  refine (isClosed_iInter (fun x => isClosed_iInter (fun y => ?_))).inter ?_
  · exact isClosed_eq (continuous_eval_const _) ((continuous_eval_const _).sub (continuous_eval_const _))
  · refine isClosed_iInter (fun x => isClosed_iInter (fun y => isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_iInter (fun ha => isClosed_iInter (fun hb =>
      isClosed_iInter (fun hab => ?_)))))))
    exact isClosed_eq (continuous_eval_const _)
      ((continuous_const.mul (continuous_eval_const _)).add (continuous_const.mul (continuous_eval_const _)))

instance oscAffine_complete (hK : Convex ℝ K) (o : K) : CompleteSpace (OscAffine hK o) :=
  (oscSubmodule_closed hK o).completeSpace_coe

theorem oscAffine_norm_exact {hK : Convex ℝ K} {o : K}
    (f : OscAffine hK o) {u v : K} (hm : ∀ x,f.eval x≤f.eval u)
    (hn : ∀ x,f.eval v≤f.eval x) : ‖f‖=f.eval u-f.eval v := by
  change ‖f.val‖=f.eval u-f.eval v
  apply le_antisymm
  · apply (ContinuousMap.norm_le f.val (sub_nonneg.mpr (hm v))).2
    rintro ⟨x,y⟩
    rw [Real.norm_eq_abs,f.difference,abs_le]
    constructor <;> linarith [hm x,hm y,hn x,hn y]
  · rw [← f.difference]
    exact ContinuousMap.apply_le_norm f.val (u,v)

theorem oscAffine_extremizers {hK : Convex ℝ K} {o : K} (f : OscAffine hK o) :
    ∃ u v : K,(∀ x,f.eval x≤f.eval u)∧(∀ x,f.eval v≤f.eval x)∧‖f‖=f.eval u-f.eval v := by
  have hn : (univ : Set K).Nonempty := ⟨o,mem_univ _⟩
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn hn f.eval_continuous.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn hn f.eval_continuous.continuousOn
  exact ⟨u,v,fun x => hu (mem_univ x),fun x => hv (mem_univ x),
    oscAffine_norm_exact f (fun x => hu (mem_univ x)) (fun x => hv (mem_univ x))⟩

#print axioms oscSubmodule_closed
#print axioms oscAffine_norm_exact
#print axioms oscAffine_extremizers

end AnchoredBanach
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function
open scoped Topology BigOperators Classical

section StrongJoins
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev AffineLProj (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {P : _root_.Module.End ℝ X // IsLprojection X P}

@[expose] def Lapply (P : AffineLProj X) (x : X) : X := P.val x

theorem Lapply_split_norm (P : AffineLProj X) (x : X) : ‖x‖=‖Lapply P x‖+‖x-Lapply P x‖ := by
  simpa only [_root_.Module.End.smul_def,LinearMap.sub_apply,_root_.Module.End.one_apply,Lapply] using P.property.Lnorm x

theorem Lapply_norm_le (P : AffineLProj X) (x : X) : ‖Lapply P x‖≤‖x‖ := by
  rw [Lapply_split_norm P x]
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem Lapply_continuous (P : AffineLProj X) : Continuous (Lapply P) :=
  (P.val.mkContinuous 1 (fun x => (Lapply_norm_le P x).trans_eq (one_mul _).symm)).continuous

theorem Lapply_le_iff (P Q : AffineLProj X) :
    P≤Q ↔ ∀ x,Lapply P (Lapply Q x)=Lapply P x := by
  rw [IsLprojection.le_def,IsLprojection.coe_inf]
  exact ⟨fun h x => (DFunLike.congr_fun h x).symm,
    fun h => LinearMap.ext (fun x => (h x).symm)⟩

theorem Lapply_nested_difference {P Q : AffineLProj X} (h : P≤Q) (x : X) :
    ‖Lapply Q x-Lapply P x‖=‖Lapply Q x‖-‖Lapply P x‖ := by
  have hb := Lapply_split_norm P (Lapply Q x)
  rw [(Lapply_le_iff P Q).1 h x] at hb
  linarith

noncomputable def finiteLjoin (S : Set (AffineLProj X)) (F : Finset S) : AffineLProj X :=
  F.sup Subtype.val

theorem finiteLjoin_mono (S : Set (AffineLProj X)) : Monotone (finiteLjoin S) :=
  fun _ _ h => Finset.sup_mono h

theorem finiteLjoin_lim_exists [CompleteSpace X] (S : Set (AffineLProj X)) (x : X) :
    ∃ y,Tendsto (fun F : Finset S => Lapply (finiteLjoin S F) x) atTop (𝓝 y) := by
  let u (F : Finset S) := Lapply (finiteLjoin S F) x
  let f (F : Finset S) := ‖u F‖
  let r := ⨆ F : Finset S,f F
  have hM : Monotone f := by
    intro F G h
    exact (sub_nonneg.1 (Lapply_nested_difference (finiteLjoin_mono S h) x ▸ norm_nonneg _))
  have hb : BddAbove (range f) := ⟨‖x‖,by
    rintro _ ⟨F,rfl⟩
    exact Lapply_norm_le _ _⟩
  have hr (F) : f F≤r := le_ciSup hb F
  have ht : Tendsto (fun F => 2*(r-f F)) atTop (𝓝 0) := by
    have hf := tendsto_atTop_ciSup hM hb
    simpa only [r,sub_self,mul_zero] using
      ((tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := r)).sub hf))
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0 (fun F => 2*(r-f F)) _ ht
    intro F G A hAF hAG
    let W := F⊔G
    have hF : F≤W := le_sup_left
    have hG : G≤W := le_sup_right
    calc
      dist (u F) (u G)≤dist (u F) (u W)+dist (u W) (u G) := dist_triangle _ _ _
      _=(f W-f F)+(f W-f G) := by
        rw [dist_comm (u F) (u W),dist_eq_norm,dist_eq_norm]
        exact congrArg₂ (·+·)
          (Lapply_nested_difference (finiteLjoin_mono S hF) x)
          (Lapply_nested_difference (finiteLjoin_mono S hG) x)
      _≤2*(r-f A) := by linarith [hr W,hM hAF,hM hAG]
  exact cauchySeq_tendsto_of_complete hc

noncomputable def strongLjoinMap [CompleteSpace X] (S : Set (AffineLProj X)) : _root_.Module.End ℝ X := by
  let p (x : X) := (finiteLjoin_lim_exists S x).choose
  have hp (x : X) : Tendsto (fun F : Finset S => Lapply (finiteLjoin S F) x) atTop (𝓝 (p x)) :=
    (finiteLjoin_lim_exists S x).choose_spec
  exact {
    toFun := p
    map_add' := fun x y => tendsto_nhds_unique (hp (x+y)) (by
      simpa only [Lapply,map_add] using (hp x).add (hp y))
    map_smul' := fun a x => tendsto_nhds_unique (hp (a • x)) (by
      simpa only [Lapply,map_smul,RingHom.id_apply] using (hp x).const_smul a) }

theorem strongLjoin_tendsto [CompleteSpace X] (S : Set (AffineLProj X)) (x : X) :
    Tendsto (fun F : Finset S => Lapply (finiteLjoin S F) x) atTop (𝓝 (strongLjoinMap S x)) :=
  (finiteLjoin_lim_exists S x).choose_spec

theorem strongLjoin_finite_absorb [CompleteSpace X] (S : Set (AffineLProj X)) (F : Finset S) (x : X) :
    Lapply (finiteLjoin S F) (strongLjoinMap S x)=Lapply (finiteLjoin S F) x := by
  have ht := (Lapply_continuous (finiteLjoin S F)).continuousAt.tendsto.comp (strongLjoin_tendsto S x)
  apply tendsto_nhds_unique ht
  apply Tendsto.congr' _ tendsto_const_nhds
  apply Filter.eventually_atTop.2
  refine ⟨F,fun G h => ?_⟩
  exact ((Lapply_le_iff _ _).1 (finiteLjoin_mono S h) x).symm

theorem strongLjoin_isLprojection [CompleteSpace X] (S : Set (AffineLProj X)) :
    IsLprojection X (strongLjoinMap S) := by
  constructor
  · apply LinearMap.ext
    intro x
    change strongLjoinMap S (strongLjoinMap S x)=strongLjoinMap S x
    apply tendsto_nhds_unique (strongLjoin_tendsto S (strongLjoinMap S x))
    apply Tendsto.congr' _ (strongLjoin_tendsto S x)
    exact Eventually.of_forall (fun F => (strongLjoin_finite_absorb S F x).symm)
  · intro x
    change ‖x‖=‖strongLjoinMap S x‖+‖x-strongLjoinMap S x‖
    have h := strongLjoin_tendsto S x
    have h' := h.norm.add ((tendsto_const_nhds (x := x)).sub h).norm
    apply tendsto_nhds_unique _ h'
    apply Tendsto.congr' _ tendsto_const_nhds
    exact Eventually.of_forall (fun F => Lapply_split_norm (finiteLjoin S F) x)

noncomputable def strongLjoin [CompleteSpace X] (S : Set (AffineLProj X)) : AffineLProj X :=
  ⟨strongLjoinMap S,strongLjoin_isLprojection S⟩

theorem strongLjoin_isLUB [CompleteSpace X] (S : Set (AffineLProj X)) : IsLUB S (strongLjoin S) := by
  constructor
  · intro P hP
    apply (Lapply_le_iff _ _).2
    intro x
    let F : Finset S := {⟨P,hP⟩}
    simpa only [finiteLjoin,F,Finset.sup_singleton,strongLjoin,Lapply] using strongLjoin_finite_absorb S F x
  · intro Q hQ
    apply (Lapply_le_iff _ _).2
    intro x
    change strongLjoinMap S (Lapply Q x)=strongLjoinMap S x
    apply tendsto_nhds_unique (strongLjoin_tendsto S (Lapply Q x))
    apply Tendsto.congr' _ (strongLjoin_tendsto S x)
    apply Eventually.of_forall
    intro F
    have hF : finiteLjoin S F≤Q := Finset.sup_le (fun P _ => hQ P.property)
    exact ((Lapply_le_iff _ _).1 hF x).symm

noncomputable instance lProjections_completeBoolean [CompleteSpace X] : CompleteBooleanAlgebra (AffineLProj X) := by
  let _ : SupSet (AffineLProj X) := ⟨strongLjoin⟩
  let _ : InfSet (AffineLProj X) := ⟨fun S => (strongLjoin (Compl.compl '' S))ᶜ⟩
  let C : CompleteLattice (AffineLProj X) :=
    { isLUB_sSup := strongLjoin_isLUB
      isGLB_sInf := by
        intro S
        constructor
        · intro x hx
          change (strongLjoin (Compl.compl '' S))ᶜ≤x
          simpa only [compl_compl] using compl_le_compl ((strongLjoin_isLUB _).1 (mem_image_of_mem Compl.compl hx))
        · intro x hx
          change x≤(strongLjoin (Compl.compl '' S))ᶜ
          have h' : strongLjoin (Compl.compl '' S)≤xᶜ := by
            apply (strongLjoin_isLUB _).2
            rintro _ ⟨y,hy,rfl⟩
            exact compl_le_compl (hx hy)
          simpa only [compl_compl] using compl_le_compl h' }
  exact { C, (inferInstance : BooleanAlgebra (AffineLProj X)) with }

#print axioms finiteLjoin_lim_exists
#print axioms strongLjoin_isLUB
#print axioms lProjections_completeBoolean

end StrongJoins
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function
open scoped Topology BigOperators Classical

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V} {hK : Convex ℝ K} {o : K}

@[expose] def oscEvalLinear (x : K) : OscAffine hK o→ₗ[ℝ] ℝ where
  toFun f := f.eval x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oscEval_norm_le [CompactSpace K] (x : K) (f : OscAffine hK o) :
    ‖oscEvalLinear x f‖≤‖f‖ :=
  ContinuousMap.norm_coe_le_norm f.val (x,o)

noncomputable def oscEvalCLM [CompactSpace K] (x : K) : OscAffine hK o→L[ℝ] ℝ :=
  (oscEvalLinear x).mkContinuous 1 (fun f => (oscEval_norm_le x f).trans_eq (one_mul _).symm)

theorem eval_affine_separates [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] (x y : K)
    (he : ∀ f : OscAffine hK o,f.eval x=f.eval y) : x=y := by
  by_contra h
  have hm : x.val≠y.val := fun e => h (Subtype.ext e)
  obtain ⟨ℓ,hxy⟩ := geometric_hahn_banach_point_point hm
  let f (z : K) := ℓ z.val-ℓ o.val
  have hf : Continuous f := (ℓ.continuous.comp continuous_subtype_val).sub continuous_const
  have ha : IsAffineOn hK f := by
    intro u v a b ha hb hab
    change ℓ (a • u.val+b • v.val)-ℓ o.val=
      a*(ℓ u.val-ℓ o.val)+b*(ℓ v.val-ℓ o.val)
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    linear_combination (ℓ o.val)*hab
  have eq := he (oscOfAffine hK o f hf ha (sub_self _))
  simp only [oscOfAffine_eval,f] at eq
  linarith

theorem linear_real_finite_apply {I : Type*} [Fintype I] [DecidableEq I] (ℓ : (I→ℝ)→ₗ[ℝ] ℝ)
    (v : I→ℝ) : ℓ v=∑ i : I,ℓ (Pi.single i 1)*v i := by
  have e : v=∑ i : I,v i • Pi.single i (1:ℝ) := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · simp
  conv_lhs => rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])

/-- A functional lies in the original compact evaluation image iff
all normalized affine evaluations bound it. Finite Hahn–Banach
separation is used only on actual finite observation coordinates. -/
theorem evaluation_of_upper_bound [CompactSpace K] (ℓ : OscAffine hK o→ₗ[ℝ] ℝ)
    (h : ∀ f : OscAffine hK o,∃ x : K,ℓ f≤f.eval x) :
    ∃ x : K,∀ f : OscAffine hK o,f.eval x=ℓ f := by
  classical
  let C (f : OscAffine hK o) := {x : K | f.eval x=ℓ f}
  have hC (f) : IsClosed (C f) := isClosed_eq f.eval_continuous continuous_const
  have hF (F : Finset (OscAffine hK o)) : (⋂ f∈F,C f).Nonempty := by
    let ev (x : K) (i : F) := i.val.eval x
    let U : Set (F→ℝ) := range ev
    let q (i : F) := ℓ i.val
    have hUc : IsCompact U := isCompact_range (continuous_pi (fun i => i.val.eval_continuous))
    have hUv : Convex ℝ U := by
      rintro u ⟨x,rfl⟩ v ⟨y,rfl⟩ a b ha hb hab
      exact ⟨convexMiddle hK x y a b ha hb hab,funext (fun i => i.val.affine x y a b ha hb hab)⟩
    have hq : q∈U := by
      by_contra hq
      obtain ⟨φ,r,hφ,hqp⟩ := geometric_hahn_banach_closed_point hUv hUc.isClosed hq
      let f : OscAffine hK o := ∑ i : F,(φ.toLinearMap (Pi.single i 1)) • i.val
      obtain ⟨x,hx⟩ := h f
      have eq1 : ℓ f=φ q := by
        change ℓ f=φ.toLinearMap q
        rw [linear_real_finite_apply φ.toLinearMap q]
        unfold f
        simp only [map_sum,map_smul,smul_eq_mul,q]
      have eq2 : f.eval x=φ (ev x) := by
        change f.eval x=φ.toLinearMap (ev x)
        rw [linear_real_finite_apply φ.toLinearMap (ev x)]
        change oscEvalLinear x f=_
        unfold f
        simp only [map_sum,map_smul,smul_eq_mul]
        rfl
      have strict := hφ (ev x) ⟨x,rfl⟩
      linarith
    obtain ⟨x,hx⟩ := hq
    refine ⟨x,mem_iInter.2 (fun i => mem_iInter.2 (fun hi => ?_))⟩
    exact congrFun hx ⟨i,hi⟩
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty hC hF
  exact ⟨x,fun f => mem_iInter.1 hx f⟩

theorem lProjection_evaluation_attains [CompactSpace K]
    (P : AffineLProj (OscAffine hK o)) (x y : K) :
    ∃ z : K,∀ f : OscAffine hK o,f.eval z=(Lapply P f).eval x+(f-Lapply P f).eval y := by
  let D := oscEvalLinear x ∘ₗ P.val+oscEvalLinear y ∘ₗ (1-P.val)
  apply evaluation_of_upper_bound D
  intro f
  let u := Lapply P f
  let v := f-u
  obtain ⟨u₁,u₀,hu₁,hu₀,hu⟩ := oscAffine_extremizers u
  obtain ⟨v₁,v₀,hv₁,hv₀,hv⟩ := oscAffine_extremizers v
  obtain ⟨r₁,r₀,hr₁,hr₀,hr⟩ := oscAffine_extremizers f
  have fe (z : K) : f.eval z=u.eval z+v.eval z := by
    change f.eval z=u.eval z+(f-u).eval z
    change oscEvalLinear z f=oscEvalLinear z u+oscEvalLinear z (f-u)
    rw [map_sub]
    ring
  have hU : f.eval r₁≤u.eval u₁+v.eval v₁ := by rw [fe r₁]; exact add_le_add (hu₁ _) (hv₁ _)
  have hL : u.eval u₀+v.eval v₀≤f.eval r₀ := by rw [fe r₀]; exact add_le_add (hu₀ _) (hv₀ _)
  have hN : ‖f‖=‖u‖+‖v‖ := Lapply_split_norm P f
  have hUp : u.eval u₁+v.eval v₁=f.eval r₁ := by linarith
  refine ⟨r₁,?_⟩
  change u.eval x+v.eval y≤f.eval r₁
  rw [← hUp]
  exact add_le_add (hu₁ _) (hv₁ _)

#print axioms eval_affine_separates
#print axioms evaluation_of_upper_bound
#print axioms lProjection_evaluation_attains

end Evaluation
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function Topology
open scoped Topology BigOperators Classical

section BinarySwitch
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V} {hK : Convex ℝ K} {o : K}

/-- The actual first/second-coordinate switch on a compact convex
set: affine and continuous, with the rectangle identity of a
binary product. Its canonical product is constructed below. -/
structure BinarySwitch (hK : Convex ℝ K) where
  swap : K×K→K
  continuous : Continuous swap
  joint_affine : ∀ (x y : K×K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
    swap (convexMiddle hK x.1 y.1 a b ha hb hab,convexMiddle hK x.2 y.2 a b ha hb hab)=
      convexMiddle hK (swap x) (swap y) a b ha hb hab
  diagonal : ∀ x,swap (x,x)=x
  rectangle : ∀ x y z w,swap (swap (x,y),swap (z,w))=swap (x,w)

omit [TopologicalSpace V] in
theorem convexMiddle_id (x : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    convexMiddle hK x x a b ha hb hab=x := by
  apply Subtype.ext
  change a • x.val+b • x.val=x.val
  rw [← add_smul,hab,one_smul]

omit [TopologicalSpace V] in
theorem convexMiddle_half_comm (x y : K) :
    convexMiddle hK x y (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)=
      convexMiddle hK y x (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) := by
  apply Subtype.ext
  exact add_comm _ _

theorem BinarySwitch.left_affine (s : BinarySwitch hK) (f : OscAffine hK o) :
    IsAffineOn hK (fun x => f.eval (s.swap (x,o))) := by
  intro x y a b ha hb hab
  have hh := s.joint_affine (x,o) (y,o) a b ha hb hab
  rw [convexMiddle_id o a b ha hb hab] at hh
  change f.eval (s.swap (convexMiddle hK x y a b ha hb hab,o))=_
  rw [hh]
  exact f.affine _ _ _ _ _ _ _

theorem BinarySwitch.evaluation_add (s : BinarySwitch hK) (f : OscAffine hK o) (x y : K) :
    f.eval (s.swap (x,y))=f.eval (s.swap (x,o))+f.eval (s.swap (o,y)) := by
  let h : ℝ := 1/2
  have hp : 0≤h := by norm_num [h]
  have hs : h+h=1 := by norm_num [h]
  have h₂ := s.joint_affine (x,o) (o,y) h h hp hp hs
  have h₁ := s.joint_affine (x,y) (o,o) h h hp hp hs
  have he : convexMiddle hK o y h h hp hp hs=convexMiddle hK y o h h hp hp hs :=
    convexMiddle_half_comm _ _
  rw [he,h₁,s.diagonal] at h₂
  have h₃ := congrArg f.eval h₂
  rw [f.affine,f.affine,f.anchored,mul_zero,add_zero] at h₃
  dsimp [h] at h₃
  linarith

noncomputable def BinarySwitch.pullback (s : BinarySwitch hK) (o : K) :
    _root_.Module.End ℝ (OscAffine hK o) := by
  let g (f : OscAffine hK o) : OscAffine hK o := oscOfAffine hK o (fun x => f.eval (s.swap (x,o)))
    (f.eval_continuous.comp (s.continuous.comp (continuous_id.prodMk continuous_const)))
    (s.left_affine f) (by rw [s.diagonal,f.anchored])
  refine { toFun := g, map_add' := ?_, map_smul' := ?_ }
  · intro f k
    ext x
    change (g (f+k)).eval x=oscEvalLinear x (g f+g k)
    rw [map_add]
    change (g (f+k)).eval x=(g f).eval x+(g k).eval x
    simp only [g,oscOfAffine_eval]
    rfl
  · intro a f
    ext x
    change (g (a • f)).eval x=oscEvalLinear x (a • g f)
    rw [map_smul]
    change (g (a • f)).eval x=a*((g f).eval x)
    simp only [g,oscOfAffine_eval]
    rfl

@[simp] theorem BinarySwitch.pullback_eval (s : BinarySwitch hK) (f : OscAffine hK o) (x : K) :
    (s.pullback o f).eval x=f.eval (s.swap (x,o)) := oscOfAffine_eval _ _ _ _ _ _ _

theorem BinarySwitch.pullback_right (s : BinarySwitch hK) (f : OscAffine hK o) (x : K) :
    (f-s.pullback o f).eval x=f.eval (s.swap (o,x)) := by
  change oscEvalLinear x (f-s.pullback o f)=_
  rw [map_sub]
  change f.eval x-(s.pullback o f).eval x=_
  rw [s.pullback_eval]
  have h := s.evaluation_add f x x
  rw [s.diagonal] at h
  linarith

variable [CompactSpace K]

theorem BinarySwitch.pullback_isL (s : BinarySwitch hK) (o : K) :
    IsLprojection (OscAffine hK o) (s.pullback o) := by
  constructor
  · apply LinearMap.ext
    intro f
    change s.pullback o (s.pullback o f)=s.pullback o f
    ext x
    rw [s.pullback_eval,s.pullback_eval,s.pullback_eval]
    apply congrArg f.eval
    calc
      _=s.swap (s.swap (x,o),s.swap (o,o)) := congrArg (fun u => s.swap (s.swap (x,o),u)) (s.diagonal o).symm
      _=_ := s.rectangle x o o o
  · intro f
    let u := s.pullback o f
    let v := f-u
    change ‖f‖=‖u‖+‖v‖
    apply le_antisymm
    · have h : f=u+v := by dsimp only [v]; abel
      rw [h] at ⊢
      exact norm_add_le _ _
    · obtain ⟨u₁,u₀,_,_,hu⟩ := oscAffine_extremizers u
      obtain ⟨v₁,v₀,_,_,hv⟩ := oscAffine_extremizers v
      have he (x y : K) : f.eval (s.swap (x,y))=u.eval x+v.eval y := by
        unfold u v
        rw [s.pullback_eval,s.pullback_right]
        exact s.evaluation_add f x y
      rw [hu,hv]
      have hd := ContinuousMap.apply_le_norm f.val (s.swap (u₁,v₁),s.swap (u₀,v₀))
      rw [f.difference,he,he] at hd
      change _≤‖f.val‖
      linarith

noncomputable def BinarySwitch.toLprojection (s : BinarySwitch hK) (o : K) :
    AffineLProj (OscAffine hK o) := ⟨s.pullback o,s.pullback_isL o⟩

section FromProjection
variable [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

theorem evaluation_isEmbedding : IsEmbedding (fun (x : K) (f : OscAffine hK o) => f.eval x) := by
  let e (x : K) (f : OscAffine hK o) := f.eval x
  have he : Continuous e := continuous_pi (fun f => f.eval_continuous)
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap he
    (fun x y h => eval_affine_separates x y (congrFun h)) he.isClosedMap).isEmbedding

noncomputable def projectionSwap (P : AffineLProj (OscAffine hK o)) (z : K×K) : K :=
  (lProjection_evaluation_attains P z.1 z.2).choose

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
@[simp] theorem projectionSwap_read (P : AffineLProj (OscAffine hK o)) (z : K×K)
    (f : OscAffine hK o) :
    f.eval (projectionSwap P z)=(Lapply P f).eval z.1+(f-Lapply P f).eval z.2 :=
  (lProjection_evaluation_attains P z.1 z.2).choose_spec f

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem eval_split_at (P : AffineLProj (OscAffine hK o)) (f : OscAffine hK o) (x : K) :
    (Lapply P f).eval x+(f-Lapply P f).eval x=f.eval x := by
  change oscEvalLinear x (Lapply P f)+oscEvalLinear x (f-Lapply P f)=_
  rw [map_sub]
  change _=oscEvalLinear x f
  ring

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem Lapply_idempotent (P : AffineLProj (OscAffine hK o)) (f : OscAffine hK o) :
    Lapply P (Lapply P f)=Lapply P f := DFunLike.congr_fun P.property.proj f

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem Lapply_sub_eq_zero (P : AffineLProj (OscAffine hK o)) (f : OscAffine hK o) :
    Lapply P (f-Lapply P f)=0 := by
  change P.val (f-Lapply P f)=0
  rw [map_sub]
  change Lapply P f-Lapply P (Lapply P f)=0
  rw [Lapply_idempotent,sub_self]

omit [CompactSpace K] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem eval_zero (x : K) : (0 : OscAffine hK o).eval x=0 := rfl

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem projectionSwap_preferred (P : AffineLProj (OscAffine hK o)) (z : K×K)
    (f : OscAffine hK o) :
    (Lapply P f).eval (projectionSwap P z)=(Lapply P f).eval z.1 := by
  rw [projectionSwap_read,Lapply_idempotent,sub_self,eval_zero,add_zero]

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem projectionSwap_complement (P : AffineLProj (OscAffine hK o)) (z : K×K)
    (f : OscAffine hK o) :
    (f-Lapply P f).eval (projectionSwap P z)=(f-Lapply P f).eval z.2 := by
  rw [projectionSwap_read,Lapply_sub_eq_zero,eval_zero,zero_add,sub_zero]

noncomputable def lProjectionToSwitch (P : AffineLProj (OscAffine hK o)) : BinarySwitch hK where
  swap := projectionSwap P
  continuous := by
    apply (evaluation_isEmbedding (hK := hK) (o := o)).continuous_iff.2
    apply continuous_pi
    intro f
    have e : (fun z : K×K => f.eval (projectionSwap P z))=
        fun z => (Lapply P f).eval z.1+(f-Lapply P f).eval z.2 := by
      funext z
      exact projectionSwap_read P z f
    change Continuous (fun z : K×K => f.eval (projectionSwap P z))
    rw [e]
    exact ((Lapply P f).eval_continuous.comp continuous_fst).add
      ((f-Lapply P f).eval_continuous.comp continuous_snd)
  joint_affine := by
    intro x y a b ha hb hab
    apply eval_affine_separates
    intro f
    rw [projectionSwap_read,(Lapply P f).affine _ _ _ _ ha hb hab,
      (f-Lapply P f).affine _ _ _ _ ha hb hab,f.affine _ _ _ _ ha hb hab,
      projectionSwap_read,projectionSwap_read]
    ring
  diagonal := fun x => eval_affine_separates _ _ (fun f => (projectionSwap_read P (x,x) f).trans
    (eval_split_at P f x))
  rectangle := by
    intro x y z w
    apply eval_affine_separates
    intro f
    rw [projectionSwap_read,projectionSwap_preferred,projectionSwap_complement,projectionSwap_read]

omit [CompactSpace K] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
@[ext] theorem BinarySwitch.ext {p q : BinarySwitch hK} (h : p.swap=q.swap) : p=q := by
  cases p
  cases q
  cases h
  rfl

theorem BinarySwitch.left_inverse (s : BinarySwitch hK) :
    lProjectionToSwitch (s.toLprojection o)=s := by
  apply BinarySwitch.ext
  funext z
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  change f.eval (projectionSwap (s.toLprojection o) z)=_
  rw [projectionSwap_read]
  change (s.pullback o f).eval z.1+(f-s.pullback o f).eval z.2=f.eval (s.swap z)
  rw [s.pullback_eval,s.pullback_right]
  exact (s.evaluation_add f z.1 z.2).symm

theorem lProjectionToSwitch_right_inverse (P : AffineLProj (OscAffine hK o)) :
    (lProjectionToSwitch P).toLprojection o=P := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply OscAffine.ext
  intro x
  change ((lProjectionToSwitch P).pullback o f).eval x=(Lapply P f).eval x
  rw [BinarySwitch.pullback_eval]
  change f.eval (projectionSwap P (x,o))=_
  rw [projectionSwap_read,OscAffine.anchored,add_zero]

noncomputable def switchProjectionEquiv : BinarySwitch hK≃AffineLProj (OscAffine hK o) where
  toFun s := s.toLprojection o
  invFun := lProjectionToSwitch
  left_inv := BinarySwitch.left_inverse
  right_inv := lProjectionToSwitch_right_inverse

#print axioms BinarySwitch.pullback_isL
#print axioms switchProjectionEquiv

end FromProjection
end BinarySwitch
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function Topology
open scoped Topology BigOperators Classical

section Partition
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V} [CompactSpace K] {hK : Convex ℝ K} {o : K}

noncomputable def projectionFactorRaw (P : AffineLProj (OscAffine hK o)) (x : K) : K :=
  projectionSwap P (x,o)

theorem projectionFactorRaw_read (P : AffineLProj (OscAffine hK o)) (x : K)
    (f : OscAffine hK o) : f.eval (projectionFactorRaw P x)=(Lapply P f).eval x := by
  rw [projectionFactorRaw,projectionSwap_read,OscAffine.anchored,add_zero]

section AffineCharacterization
variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]

theorem projectionFactorRaw_continuous (P : AffineLProj (OscAffine hK o)) :
    Continuous (projectionFactorRaw P) :=
  (lProjectionToSwitch P).continuous.comp (continuous_id.prodMk continuous_const)

theorem projectionFactorRaw_affine (P : AffineLProj (OscAffine hK o))
    (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    projectionFactorRaw P (convexMiddle hK x y a b ha hb hab)=
      convexMiddle hK (projectionFactorRaw P x) (projectionFactorRaw P y) a b ha hb hab := by
  have e := (lProjectionToSwitch P).joint_affine (x,o) (y,o) a b ha hb hab
  simp only [convexMiddle_id] at e
  exact e

theorem projectionFactorRaw_carries (P : AffineLProj (OscAffine hK o)) (x y : K) :
    projectionFactorRaw P (projectionSwap P (x,y))=projectionFactorRaw P x := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  rw [projectionFactorRaw_read,projectionFactorRaw_read,projectionSwap_preferred]

theorem projectionFactorRaw_unchanged (P Q : AffineLProj (OscAffine hK o))
    (h : P.val*Q.val=0) (x y : K) :
    projectionFactorRaw Q (projectionSwap P (x,y))=projectionFactorRaw Q y := by
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  have en : Lapply P (Lapply Q f)=0 := DFunLike.congr_fun h f
  rw [projectionFactorRaw_read,projectionFactorRaw_read,projectionSwap_read,en,eval_zero,zero_add,sub_zero]

/-- Each factor has the pointwise ambient realization of the
complementary projection; it is not just an arbitrary equivalent type. -/
noncomputable def projectionFactor (P : AffineLProj (OscAffine hK o)) : Set V :=
  range (fun x : K => (projectionFactorRaw P x).val)

theorem projectionFactor_convex (P : AffineLProj (OscAffine hK o)) :
    Convex ℝ (projectionFactor P) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb hab
  refine ⟨convexMiddle hK x y a b ha hb hab,?_⟩
  change (projectionFactorRaw P (convexMiddle hK x y a b ha hb hab)).val=_
  rw [projectionFactorRaw_affine]
  rfl

theorem projectionFactor_compact (P : AffineLProj (OscAffine hK o)) :
    IsCompact (projectionFactor P) :=
  isCompact_range (continuous_subtype_val.comp (projectionFactorRaw_continuous P))

variable {ι : Type*}

noncomputable def partitionCoordinates (P : ι→AffineLProj (OscAffine hK o)) (x : K) :
    ∀ i, projectionFactor (P i) :=
  fun i => ⟨(projectionFactorRaw (P i) x).val,⟨x,rfl⟩⟩

theorem partitionCoordinates_continuous (P : ι→AffineLProj (OscAffine hK o)) :
    Continuous (partitionCoordinates P) :=
  continuous_pi (fun i => (continuous_subtype_val.comp (projectionFactorRaw_continuous (P i))).subtype_mk _)

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem projection_meet_zero_mul {P Q : AffineLProj (OscAffine hK o)} (h : P⊓Q=⊥) :
    P.val*Q.val=0 := by
  rw [← IsLprojection.coe_inf,h]
  rfl

theorem partitionCoordinates_surj (P : ι→AffineLProj (OscAffine hK o))
    (hP : ∀ i j, i≠j → P i⊓P j=⊥) : Surjective (partitionCoordinates P) := by
  intro y
  let C (i : ι) := {x : K | (projectionFactorRaw (P i) x).val=(y i).val}
  have hC (i : ι) : IsClosed (C i) :=
    isClosed_eq (continuous_subtype_val.comp (projectionFactorRaw_continuous (P i))) continuous_const
  have hF (F : Finset ι) : (⋂ i∈F,C i).Nonempty := by
    have hx : ∃ x : K,∀ i∈F,x∈C i := by
      induction F using Finset.induction_on with
      | empty => exact ⟨o,by simp⟩
      | insert i F hi ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨z,hz⟩ := (y i).property
        let w := projectionSwap (P i) (z,x)
        refine ⟨w,fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with hj|hj
        · subst j
          change (projectionFactorRaw (P i) w).val=(y i).val
          rw [projectionFactorRaw_carries]
          exact hz
        · have h : i≠j := fun hh => hi (hh ▸ hj)
          have hw := projectionFactorRaw_unchanged (P i) (P j) (projection_meet_zero_mul (hP i j h)) z x
          change (projectionFactorRaw (P j) w).val=(y j).val
          rw [hw]
          exact hx j hj
    obtain ⟨x,hx⟩ := hx
    exact ⟨x,mem_iInter.2 (fun i => mem_iInter.2 (fun hi => hx i hi))⟩
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty hC hF
  exact ⟨x,funext (fun i => Subtype.ext (mem_iInter.1 hx i))⟩

omit [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
theorem StrongEval_agrees_join {x y : K} {P Q : AffineLProj (OscAffine hK o)}
    (hP : ∀ f,(Lapply P f).eval x=(Lapply P f).eval y)
    (hQ : ∀ f,(Lapply Q f).eval x=(Lapply Q f).eval y) (f : OscAffine hK o) :
    (Lapply (P⊔Q) f).eval x=(Lapply (P⊔Q) f).eval y := by
  change oscEvalLinear x ((P⊔Q).val f)=oscEvalLinear y ((P⊔Q).val f)
  rw [IsLprojection.coe_sup,LinearMap.sub_apply,LinearMap.add_apply,_root_.Module.End.mul_apply]
  rw [map_sub,map_sub,map_add,map_add]
  change (Lapply P f).eval x+(Lapply Q f).eval x-(Lapply P (Lapply Q f)).eval x=
    (Lapply P f).eval y+(Lapply Q f).eval y-(Lapply P (Lapply Q f)).eval y
  rw [hP,hQ,hP]

/-- Spanning uses the true strong join, not a countable choice or
finite-dimensional dual density assumption. -/
theorem partitionCoordinates_inj (P : ι→AffineLProj (OscAffine hK o))
    (hP : IsLUB (range P) (⊤ : AffineLProj (OscAffine hK o))) :
    Injective (partitionCoordinates P) := by
  intro x y hxy
  have agrees (i) (f : OscAffine hK o) : (Lapply (P i) f).eval x=(Lapply (P i) f).eval y := by
    rw [← projectionFactorRaw_read,← projectionFactorRaw_read]
    apply congrArg f.eval
    apply Subtype.ext
    exact congrArg (fun z : projectionFactor (P i) => z.val) (congrFun hxy i)
  have agrees' (p : range P) (f : OscAffine hK o) : (Lapply p.val f).eval x=(Lapply p.val f).eval y := by
    obtain ⟨i,hi⟩ := p.property
    rw [← hi]
    exact agrees i f
  have hFin (F : Finset (range P)) (f : OscAffine hK o) :
      (Lapply (finiteLjoin (range P) F) f).eval x=(Lapply (finiteLjoin (range P) F) f).eval y := by
    induction F using Finset.induction_on generalizing f with
    | empty => rfl
    | insert p F hn ih =>
      unfold finiteLjoin
      rw [Finset.sup_insert]
      exact StrongEval_agrees_join (agrees' p) ih f
  have htop : strongLjoin (range P)=(⊤ : AffineLProj (OscAffine hK o)) :=
    (strongLjoin_isLUB _).unique hP
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  have hlim : Tendsto (fun F : Finset (range P) => Lapply (finiteLjoin (range P) F) f) atTop (𝓝 f) := by
    have e : strongLjoinMap (range P) f=f := by
      change Lapply (strongLjoin (range P)) f=f
      rw [htop]
      rfl
    simpa only [e] using strongLjoin_tendsto (range P) f
  have hx := (oscEvalCLM x).continuous.continuousAt.tendsto.comp hlim
  have hy := (oscEvalCLM y).continuous.continuousAt.tendsto.comp hlim
  have he : Tendsto (fun F : Finset (range P) => (Lapply (finiteLjoin (range P) F) f).eval x) atTop
      (𝓝 (f.eval y)) := Tendsto.congr' (Eventually.of_forall (fun F => (hFin F f).symm)) hy
  exact tendsto_nhds_unique hx he

noncomputable def partitionFactorHomeomorph (P : ι→AffineLProj (OscAffine hK o))
    (hdis : ∀ i j,i≠j → P i⊓P j=⊥) (hP : IsLUB (range P) (⊤ : AffineLProj (OscAffine hK o))) :
    K ≃ₜ (∀ i,projectionFactor (P i)) := by
  let e := Equiv.ofBijective (partitionCoordinates P) ⟨partitionCoordinates_inj P hP,
    partitionCoordinates_surj P hdis⟩
  exact e.toHomeomorphOfContinuousClosed (partitionCoordinates_continuous P) (partitionCoordinates_continuous P).isClosedMap

theorem partitionFactorHomeomorph_affine (P : ι→AffineLProj (OscAffine hK o))
    (hdis : ∀ i j,i≠j → P i⊓P j=⊥) (hP : IsLUB (range P) (⊤ : AffineLProj (OscAffine hK o)))
    (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (i : ι) :
    ((partitionFactorHomeomorph P hdis hP (convexMiddle hK x y a b ha hb hab)) i).val=
     a • ((partitionFactorHomeomorph P hdis hP x) i).val+
       b • ((partitionFactorHomeomorph P hdis hP y) i).val := by
  change (projectionFactorRaw (P i) (convexMiddle hK x y a b ha hb hab)).val=
    a • (projectionFactorRaw (P i) x).val+b • (projectionFactorRaw (P i) y).val
  rw [projectionFactorRaw_affine]
  rfl

#print axioms partitionCoordinates_surj
#print axioms partitionCoordinates_inj
#print axioms partitionFactorHomeomorph_affine

end AffineCharacterization
end Partition
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function Topology
open scoped Topology BigOperators Classical

section PrimeCriterion
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {K : Set V} {hK : Convex ℝ K}

def BinarySwitch.left (s : BinarySwitch hK) (o x : K) : K := s.swap (x,o)
def BinarySwitch.right (s : BinarySwitch hK) (o x : K) : K := s.swap (o,x)

theorem BinarySwitch.left_carries (s : BinarySwitch hK) (o x y : K) :
    s.left o (s.swap (x,y))=s.left o x := by
  unfold BinarySwitch.left
  calc
    _=s.swap (s.swap (x,y),s.swap (o,o)) :=
      congrArg (fun z => s.swap (s.swap (x,y),z)) (s.diagonal o).symm
    _=_ := s.rectangle x y o o

theorem BinarySwitch.right_carries (s : BinarySwitch hK) (o x y : K) :
    s.right o (s.swap (x,y))=s.right o y := by
  unfold BinarySwitch.right
  calc
    _=s.swap (s.swap (o,o),s.swap (x,y)) :=
      congrArg (fun z => s.swap (z,s.swap (x,y))) (s.diagonal o).symm
    _=_ := s.rectangle o o x y

theorem BinarySwitch.left_idem (s : BinarySwitch hK) (o x : K) :
    s.left o (s.left o x)=s.left o x := s.left_carries o x o

theorem BinarySwitch.right_idem (s : BinarySwitch hK) (o x : K) :
    s.right o (s.right o x)=s.right o x := s.right_carries o o x

theorem BinarySwitch.left_right_assemble (s : BinarySwitch hK) (o x : K) :
    s.swap (s.left o x,s.right o x)=x := (s.rectangle x o o x).trans (s.diagonal x)

abbrev SwitchFactors (s : BinarySwitch hK) (o : K) := range (s.left o) × range (s.right o)

noncomputable def BinarySwitch.factorEquiv (s : BinarySwitch hK) (o : K) : K≃SwitchFactors s o where
  toFun x := (⟨s.left o x,⟨x,rfl⟩⟩,⟨s.right o x,⟨x,rfl⟩⟩)
  invFun y := s.swap (y.1.val,y.2.val)
  left_inv := s.left_right_assemble o
  right_inv := fun ⟨⟨u,hu⟩,⟨v,hv⟩⟩ => by
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    apply Prod.ext <;> apply Subtype.ext
    · exact (s.left_carries o _ _).trans (s.left_idem o x)
    · exact (s.right_carries o _ _).trans (s.right_idem o y)

noncomputable def BinarySwitch.factorHomeomorph (s : BinarySwitch hK) (o : K) : K≃ₜSwitchFactors s o :=
  { toEquiv := s.factorEquiv o
    continuous_toFun := (((s.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _).prodMk
      ((s.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))
    continuous_invFun := (s.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) }

theorem BinarySwitch.factorHomeomorph_affine (s : BinarySwitch hK) (o : K)
    (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    ((s.factorHomeomorph o (convexMiddle hK x y a b ha hb hab)).1.val,
        (s.factorHomeomorph o (convexMiddle hK x y a b ha hb hab)).2.val)=
    (convexMiddle hK (s.left o x) (s.left o y) a b ha hb hab,
      convexMiddle hK (s.right o x) (s.right o y) a b ha hb hab) := by
  change (s.left o (convexMiddle hK x y a b ha hb hab),s.right o (convexMiddle hK x y a b ha hb hab))=_
  apply Prod.ext
  · simpa only [convexMiddle_id,BinarySwitch.left] using s.joint_affine (x,o) (y,o) a b ha hb hab
  · simpa only [convexMiddle_id,BinarySwitch.right] using s.joint_affine (o,x) (o,y) a b ha hb hab

/-- Conversely any external affine product homeomorphism gives the
same intrinsic switch, with no restrictions on the two factors. -/
noncomputable def switchFromProductHomeomorph
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (h₁ : Convex ℝ K₁) (h₂ : Convex ℝ K₂)
    (e : K ≃ₜ K₁×K₂)
    (he : ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
      e (convexMiddle hK x y a b ha hb hab)=
        (convexMiddle h₁ (e x).1 (e y).1 a b ha hb hab,convexMiddle h₂ (e x).2 (e y).2 a b ha hb hab)) :
    BinarySwitch hK where
  swap z := e.symm ((e z.1).1,(e z.2).2)
  continuous := e.symm.continuous.comp
    ((continuous_fst.comp (e.continuous.comp continuous_fst)).prodMk
      (continuous_snd.comp (e.continuous.comp continuous_snd)))
  joint_affine := by
    intro x y a b ha hb hab
    apply e.injective
    simp only [Homeomorph.apply_symm_apply,he]
  diagonal := by
    intro x
    change e.symm ((e x).1,(e x).2)=x
    exact e.symm_apply_apply x
  rectangle := by
    intro x y z w
    apply e.injective
    simp only [Homeomorph.apply_symm_apply]

theorem switchFromProductHomeomorph_factors
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (h₁ : Convex ℝ K₁) (h₂ : Convex ℝ K₂) (o : K)
    (e : K ≃ₜ K₁×K₂)
    (he : ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
      e (convexMiddle hK x y a b ha hb hab)=
        (convexMiddle h₁ (e x).1 (e y).1 a b ha hb hab,convexMiddle h₂ (e x).2 (e y).2 a b ha hb hab)) :
    let s := switchFromProductHomeomorph h₁ h₂ e he
    Nonempty (range (s.left o) ≃ K₁) ∧ Nonempty (range (s.right o) ≃ K₂) := by
  let s := switchFromProductHomeomorph h₁ h₂ e he
  refine ⟨⟨Equiv.ofBijective (fun x : range (s.left o) => (e x.val).1) ⟨?_,?_⟩⟩,
    ⟨Equiv.ofBijective (fun x : range (s.right o) => (e x.val).2) ⟨?_,?_⟩⟩⟩
  · rintro ⟨u,⟨x,rfl⟩⟩ ⟨v,⟨y,rfl⟩⟩ h
    apply Subtype.ext
    apply e.injective
    change e (e.symm ((e x).1,(e o).2))=e (e.symm ((e y).1,(e o).2))
    change (e (e.symm ((e x).1,(e o).2))).1=(e (e.symm ((e y).1,(e o).2))).1 at h
    simp only [Homeomorph.apply_symm_apply] at h ⊢
    rw [h]
  · intro u
    let x := e.symm (u,(e o).2)
    refine ⟨⟨s.left o x,⟨x,rfl⟩⟩,?_⟩
    change (e (e.symm ((e x).1,(e o).2))).1=u
    simp only [x,Homeomorph.apply_symm_apply]
  · rintro ⟨u,⟨x,rfl⟩⟩ ⟨v,⟨y,rfl⟩⟩ h
    apply Subtype.ext
    apply e.injective
    change e (e.symm ((e o).1,(e x).2))=e (e.symm ((e o).1,(e y).2))
    change (e (e.symm ((e o).1,(e x).2))).2=(e (e.symm ((e o).1,(e y).2))).2 at h
    simp only [Homeomorph.apply_symm_apply] at h ⊢
    rw [h]
  · intro u
    let x := e.symm ((e o).1,u)
    refine ⟨⟨s.right o x,⟨x,rfl⟩⟩,?_⟩
    change (e (e.symm ((e o).1,(e x).2))).2=u
    simp only [x,Homeomorph.apply_symm_apply]

/-- Non-point compact convex set all of whose affine products have a
point factor. The canonical and external forms above identify this
intrinsic definition with the two-factor presentation definition. -/
def IsAffinePrime (hK : Convex ℝ K) (o : K) : Prop :=
  Nontrivial K ∧
    ∀ s : BinarySwitch hK,Subsingleton (range (s.left o))∨Subsingleton (range (s.right o))

variable [CompactSpace K] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

omit [CompactSpace K] in
theorem oscAffine_nontrivial_iff (o : K) :
    Nontrivial (OscAffine hK o) ↔ Nontrivial K := by
  constructor
  · rintro ⟨⟨f,g,hfg⟩⟩
    by_contra h
    have hs : Subsingleton K := not_nontrivial_iff_subsingleton.1 h
    exact hfg (OscAffine.ext (fun x => by rw [hs.elim x o,f.anchored,g.anchored]))
  · rintro ⟨⟨x,y,hxy⟩⟩
    by_contra h
    have hs : Subsingleton (OscAffine hK o) := not_nontrivial_iff_subsingleton.1 h
    apply hxy
    apply eval_affine_separates (hK := hK) (o := o)
    intro f
    rw [hs.elim f 0,eval_zero,eval_zero]

theorem BinarySwitch.left_point_iff_bottom (s : BinarySwitch hK) (o : K) :
    Subsingleton (range (s.left o))↔s.toLprojection o=⊥ := by
  constructor
  · intro he
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply OscAffine.ext
    intro x
    have hs : s.left o x=o := (congrArg Subtype.val
      (he.elim (⟨s.left o x,⟨x,rfl⟩⟩ : range (s.left o)) ⟨s.left o o,⟨o,rfl⟩⟩)).trans (s.diagonal o)
    change (s.pullback o f).eval x=(0 : OscAffine hK o).eval x
    rw [s.pullback_eval,show s.swap (x,o)=o from hs,f.anchored,eval_zero]
  · intro he
    have hp (x : K) : s.left o x=o := by
      apply eval_affine_separates (hK := hK) (o := o)
      intro f
      change f.eval (s.swap (x,o))=f.eval o
      rw [← s.pullback_eval,f.anchored]
      have ee : s.pullback o f=0 := DFunLike.congr_fun (congrArg Subtype.val he) f
      rw [ee,eval_zero]
    exact ⟨fun ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ => Subtype.ext ((hp x).trans (hp y).symm)⟩

theorem BinarySwitch.right_point_iff_top (s : BinarySwitch hK) (o : K) :
    Subsingleton (range (s.right o))↔s.toLprojection o=⊤ := by
  constructor
  · intro he
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply OscAffine.ext
    intro x
    have hs : s.right o x=o := (congrArg Subtype.val
      (he.elim (⟨s.right o x,⟨x,rfl⟩⟩ : range (s.right o)) ⟨s.right o o,⟨o,rfl⟩⟩)).trans (s.diagonal o)
    have e := s.pullback_right f x
    rw [show s.swap (o,x)=o from hs,f.anchored] at e
    change oscEvalLinear x (f-s.pullback o f)=0 at e
    rw [map_sub] at e
    change (s.pullback o f).eval x=f.eval x
    exact (sub_eq_zero.1 e).symm
  · intro he
    have hp (x : K) : s.right o x=o := by
      apply eval_affine_separates (hK := hK) (o := o)
      intro f
      change f.eval (s.swap (o,x))=f.eval o
      rw [← s.pullback_right,f.anchored]
      have ee : s.pullback o f=f := DFunLike.congr_fun (congrArg Subtype.val he) f
      rw [ee,sub_self,eval_zero]
    exact ⟨fun ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ => Subtype.ext ((hp x).trans (hp y).symm)⟩

theorem affinePrime_iff_L (o : K) : IsAffinePrime hK o↔
    Nontrivial (OscAffine hK o)∧∀ P : AffineLProj (OscAffine hK o),P=⊥∨P=⊤ := by
  change (Nontrivial K ∧ _) ↔ _
  rw [← oscAffine_nontrivial_iff o]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h P
    let s := lProjectionToSwitch P
    have hp : s.toLprojection o=P := lProjectionToSwitch_right_inverse P
    rcases h s with h₁|h₂
    · exact Or.inl (hp ▸ (s.left_point_iff_bottom o).1 h₁)
    · exact Or.inr (hp ▸ (s.right_point_iff_top o).1 h₂)
  · intro h s
    rcases h (s.toLprojection o) with h₁|h₂
    · exact Or.inl ((s.left_point_iff_bottom o).2 h₁)
    · exact Or.inr ((s.right_point_iff_top o).2 h₂)

#print axioms BinarySwitch.factorHomeomorph_affine
#print axioms switchFromProductHomeomorph_factors
#print axioms affinePrime_iff_L

end PrimeCriterion
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function Topology
open scoped Topology BigOperators Classical

section TransportedOrder
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  {K : Set V} (hK : Convex ℝ K) [CompactSpace K] (o : K)

/-- Actual compact affine switches themselves acquire the complete
Boolean order, transported via their exact normalized pullbacks. -/
@[instance_reducible] noncomputable def switchCompleteBoolean : CompleteBooleanAlgebra (BinarySwitch hK) :=
  { (switchProjectionEquiv (hK := hK) (o := o)).completeLattice,
    (switchProjectionEquiv (hK := hK) (o := o)).booleanAlgebra with }

noncomputable def switchProjectionOrderIso :
    let _ := switchCompleteBoolean hK o
    BinarySwitch hK ≃o AffineLProj (OscAffine hK o) :=
  { switchProjectionEquiv with map_rel_iff' := Iff.rfl }

theorem switch_complement_geometry (s : BinarySwitch hK) (x y : K) :
    let _ := switchCompleteBoolean hK o
    sᶜ.swap (x,y)=s.swap (y,x) := by
  let _ := switchCompleteBoolean hK o
  let P := s.toLprojection o
  change projectionSwap Pᶜ (x,y)=s.swap (y,x)
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  have ep : Lapply Pᶜ f=f-Lapply P f := by
    change Pᶜ.val f=_
    rw [IsLprojection.coe_compl,LinearMap.sub_apply,_root_.Module.End.one_apply]
    rfl
  rw [projectionSwap_read,ep,sub_sub_cancel]
  change (f-s.pullback o f).eval x+(s.pullback o f).eval y=_
  rw [s.pullback_right,s.pullback_eval,add_comm]
  exact (s.evaluation_add f y x).symm

theorem switch_meet_geometry (s t : BinarySwitch hK) (x y : K) :
    let _ := switchCompleteBoolean hK o
    (s⊓t).swap (x,y)=s.swap (t.swap (x,y),y) := by
  let _ := switchCompleteBoolean hK o
  let P := s.toLprojection o
  let Q := t.toLprojection o
  change projectionSwap (P⊓Q) (x,y)=s.swap (t.swap (x,y),y)
  apply eval_affine_separates (hK := hK) (o := o)
  intro f
  have ep : Lapply (P⊓Q) f=Lapply Q (Lapply P f) := by
    change (P⊓Q).val f=Q.val (P.val f)
    rw [IsLprojection.coe_inf,(P.property.commute Q.property).eq]
    rfl
  rw [projectionSwap_read,ep,s.evaluation_add,← s.pullback_eval]
  change (Q.val (P.val f)).eval x+(f-Q.val (P.val f)).eval y=
    (P.val f).eval (t.swap (x,y))+f.eval (s.swap (o,y))
  rw [t.evaluation_add,← t.pullback_eval]
  change (Q.val (P.val f)).eval x+(f-Q.val (P.val f)).eval y=
    (Q.val (P.val f)).eval x+(P.val f).eval (t.swap (o,y))+f.eval (s.swap (o,y))
  rw [← t.pullback_right,← s.pullback_right]
  change (Q.val (P.val f)).eval x+oscEvalLinear y (f-Q.val (P.val f))=
    (Q.val (P.val f)).eval x+oscEvalLinear y (P.val f-Q.val (P.val f))+oscEvalLinear y (f-P.val f)
  simp only [map_sub]
  ring

theorem switch_order_geometry (s t : BinarySwitch hK) :
    let _ := switchCompleteBoolean hK o
    s≤t ↔ ∀ x y,s.swap (t.swap (x,y),y)=s.swap (x,y) := by
  let _ := switchCompleteBoolean hK o
  constructor
  · intro h x y
    have e : s⊓t=s := inf_eq_left.mpr h
    exact (switch_meet_geometry hK o s t x y).symm.trans (congrArg (fun a : BinarySwitch hK => a.swap (x,y)) e)
  · intro h
    apply inf_eq_left.mp
    apply BinarySwitch.ext
    funext z
    exact (switch_meet_geometry hK o s t z.1 z.2).trans (h z.1 z.2)

#print axioms switchProjectionOrderIso
#print axioms switch_complement_geometry
#print axioms switch_order_geometry

end TransportedOrder

section FactorUniqueness
variable {K C D : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace C] [T2Space C] [TopologicalSpace D] [T2Space D]

/-- Two compact factor observations with the same fibres are
identified by the unique continuous change of coordinates. This
supports uniqueness up to induced identifications for each factor,
including infinite products. -/
theorem same_factor_fibres_homeomorphic (p : K→C) (q : K→D)
    (mp : Continuous p) (mq : Continuous q) (hp : Surjective p) (hq : Surjective q)
    (he : ∀ x y,p x=p y ↔ q x=q y) :
    ∃ e : C ≃ₜ D,(∀ x,e (p x)=q x) ∧
      ∀ e' : C ≃ₜ D,(∀ x,e' (p x)=q x) → e'=e := by
  let M := range (fun x => (p x,q x))
  have hM : IsCompact M := isCompact_range (mp.prodMk mq)
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let e₁ : M ≃ C := Equiv.ofBijective (fun z => z.val.1) (by
    constructor
    · rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
      exact Subtype.ext (Prod.ext h ((he x y).1 h))
    · intro u
      obtain ⟨x,rfl⟩ := hp u
      exact ⟨⟨(p x,q x),⟨x,rfl⟩⟩,rfl⟩)
  let e₂ : M ≃ D := Equiv.ofBijective (fun z => z.val.2) (by
    constructor
    · rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
      exact Subtype.ext (Prod.ext ((he x y).2 h) h)
    · intro u
      obtain ⟨x,rfl⟩ := hq u
      exact ⟨⟨(p x,q x),⟨x,rfl⟩⟩,rfl⟩)
  have hc : Continuous e₁ := continuous_fst.comp continuous_subtype_val
  have hd : Continuous e₂ := continuous_snd.comp continuous_subtype_val
  let h₁ := e₁.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  let h₂ := e₂.toHomeomorphOfContinuousClosed hd hd.isClosedMap
  let e := h₁.symm.trans h₂
  have ex (x : K) : e (p x)=q x := by
    let z : M := ⟨(p x,q x),⟨x,rfl⟩⟩
    change h₂ (h₁.symm (h₁ z))=h₂ z
    rw [Homeomorph.symm_apply_apply]
  refine ⟨e,ex,fun e' he' => ?_⟩
  ext u
  obtain ⟨x,rfl⟩ := hp u
  rw [he' x,ex x]

#print axioms same_factor_fibres_homeomorphic
end FactorUniqueness
end InvariantsUniversality.MeasureGeometry.ProductSwitches

namespace InvariantsUniversality.MeasureGeometry.ProductSwitches
open Set Filter Function Topology
open scoped Topology BigOperators Classical
universe w

section ActualPartitionUniqueness
variable {V V₁ V₂ : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁] [T2Space V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₂] [T2Space V₂]
  {K : Set V} [CompactSpace K] {hK : Convex ℝ K}
  {K₁ : Set V₁} {K₂ : Set V₂} (h₁ : Convex ℝ K₁) (h₂ : Convex ℝ K₂)

theorem affine_factor_unique (p : K→K₁) (q : K→K₂)
    (mp : Continuous p) (mq : Continuous q) (hp : Surjective p) (hq : Surjective q)
    (he : ∀ x y,p x=p y ↔ q x=q y)
    (ap : ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
      p (convexMiddle hK x y a b ha hb hab)=convexMiddle h₁ (p x) (p y) a b ha hb hab)
    (aq : ∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
      q (convexMiddle hK x y a b ha hb hab)=convexMiddle h₂ (q x) (q y) a b ha hb hab) :
    ∃ e : K₁ ≃ₜ K₂,(∀ x,e (p x)=q x) ∧
      (∀ (x y : K₁) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1),
        e (convexMiddle h₁ x y a b ha hb hab)=convexMiddle h₂ (e x) (e y) a b ha hb hab) ∧
      ∀ e' : K₁ ≃ₜ K₂,(∀ x,e' (p x)=q x) → e'=e := by
  obtain ⟨e,hex,unique⟩ := same_factor_fibres_homeomorphic p q mp mq hp hq he
  refine ⟨e,hex,?_,unique⟩
  intro x y a b ha hb hab
  obtain ⟨u,rfl⟩ := hp x
  obtain ⟨v,rfl⟩ := hp y
  rw [← ap,hex,aq,hex,hex]

end ActualPartitionUniqueness

section ProductSwitchEndpoint
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  {K : Set V} (hK : Convex ℝ K) [CompactSpace K] (o : K)

theorem switch_partition_affine_product {I : Type*}
    (S : I→BinarySwitch hK)
    (h : let _ := switchCompleteBoolean hK o; ∀ i j,i≠j → S i⊓S j=⊥)
    (hcover : let _ := switchCompleteBoolean hK o; IsLUB (range S) ⊤) :
    ∃ e : K ≃ₜ (∀ i,projectionFactor ((S i).toLprojection o)),
      (∀ x i, (e x i).val=((S i).left o x).val) ∧
      (∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (i : I),
        (e (convexMiddle hK x y a b ha hb hab) i).val=a • (e x i).val+b • (e y i).val) ∧
      (∀ e' : K ≃ₜ (∀ i,projectionFactor ((S i).toLprojection o)),
        (∀ x i, (e' x i).val=((S i).left o x).val) → e'=e) := by
  let _ := switchCompleteBoolean hK o
  let P (i : I) := (S i).toLprojection o
  let iso := switchProjectionOrderIso hK o
  have hdis (i j : I) (he : i≠j) : P i⊓P j=⊥ := by
    have e := congrArg iso (h i j he)
    rw [OrderIso.map_inf,OrderIso.map_bot] at e
    exact e
  have hu : IsLUB (range P) ⊤ := by
    have hh : iso '' range S=range P := by
      ext x
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨S i,⟨i,rfl⟩,rfl⟩
    have h' := (iso.isLUB_image).2 hcover
    rw [hh] at h'
    exact h'
  let e := partitionFactorHomeomorph P hdis hu
  have hh (x : K) (i : I) : (e x i).val=((S i).left o x).val := by
    change (projectionSwap (P i) (x,o)).val=((S i).left o x).val
    exact congrArg (fun s : BinarySwitch hK => (s.swap (x,o)).val) ((S i).left_inverse (o := o))
  refine ⟨e,hh,?_,?_⟩
  · exact partitionFactorHomeomorph_affine P hdis hu
  · intro e' he
    ext x i
    exact (he x i).trans (hh x i).symm

/-- Exact Theorem 13.A.1, Product switches. The complete Boolean order
is on actual affine continuous product switches, with its intrinsic
coordinate order; arbitrary partitions give their actual factors.
The fixed origin is any point of the originally nonempty compact K. -/
theorem printed_product_switches :
    let _ := switchCompleteBoolean hK o
    (∃ e : BinarySwitch hK ≃o AffineLProj (OscAffine hK o),
      ∀ s,e s=s.toLprojection o) ∧
    (∀ {I : Type w} (S : I→BinarySwitch hK), (∀ i j,i≠j → S i⊓S j=⊥) →
      IsLUB (range S) ⊤ →
      ∃ e : K ≃ₜ (∀ i,projectionFactor ((S i).toLprojection o)),
        (∀ x i, (e x i).val=((S i).left o x).val) ∧
        (∀ (x y : K) (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (i : I),
          (e (convexMiddle hK x y a b ha hb hab) i).val=a • (e x i).val+b • (e y i).val) ∧
        (∀ e' : K ≃ₜ (∀ i,projectionFactor ((S i).toLprojection o)),
          (∀ x i, (e' x i).val=((S i).left o x).val) → e'=e)) ∧
    (IsAffinePrime hK o↔Nontrivial (OscAffine hK o)∧
      ∀ P : AffineLProj (OscAffine hK o),P=⊥∨P=⊤) := by
  let _ := switchCompleteBoolean hK o
  exact ⟨⟨switchProjectionOrderIso hK o,fun _ => rfl⟩,
    fun S h hcover => switch_partition_affine_product hK o S h hcover,affinePrime_iff_L o⟩

#print axioms affine_factor_unique
#print axioms switch_partition_affine_product
#print axioms printed_product_switches

end ProductSwitchEndpoint
end InvariantsUniversality.MeasureGeometry.ProductSwitches

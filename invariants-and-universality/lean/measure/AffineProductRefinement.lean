module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public section

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w t
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {κ : Type w} {K : Set V}

/-- A centered product presentation on the linear span of its convex set.
Coordinates are their images with all other coordinates set to zero. -/
structure CenteredProduct (K : Set V) (ι : Type v) (P : ι → V →ₗ[ℝ] V) : Prop where
  zero_mem : 0 ∈ K
  map_mem : ∀ i ⦃x : V⦄, x ∈ K → P i x ∈ K
  diag : ∀ i x, P i (P i x) = P i x
  off : ∀ {i j}, i ≠ j → ∀ x, P i (P j x) = 0
  detect : ∀ {x y}, (∀ i, P i x = P i y) → x = y
  assemble : ∀ a : ι → V, (∀ i, a i ∈ P i '' K) →
    ∃ x ∈ K, ∀ i, P i x = a i

def HasNoTranslationSymmetry (K : Set V) : Prop :=
  ∀ d : V, (∀ x : V, x ∈ K ↔ x + d ∈ K) → d = 0

variable {P : ι → V →ₗ[ℝ] V} {Q : κ → V →ₗ[ℝ] V}

theorem CenteredProduct.switch_mem (hP : CenteredProduct K ι P) (i : ι)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) : P i x + (y - P i y) ∈ K := by
  classical
  let a : ι → V := fun j => if j = i then P i x else P j y
  obtain ⟨z,hz,heq⟩ := hP.assemble a (by
    intro j
    by_cases h : j = i
    · subst j; simpa [a] using mem_image_of_mem (P i) hx
    · simpa [a,h] using mem_image_of_mem (P j) hy)
  have e : z = P i x + (y - P i y) := hP.detect (by
    intro j
    rw [heq, map_add, map_sub]
    by_cases h : j = i
    · subst j; simp [a,hP.diag]
    · simp [a,h,hP.off h])
  rwa [← e]

theorem CenteredProduct.switch_complement_mem (hP : CenteredProduct K ι P) (i : ι)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) : (y - P i y) + P i x ∈ K := by
  rw [add_comm]
  exact hP.switch_mem i hx hy

/-- The off-diagonal block of an arbitrary switch on the two factors of
an idempotent switch. The reverse switch gives the opposite translation. -/
theorem projectionSwitch_cross_zero (R S : V →ₗ[ℝ] V) (hK : HasNoTranslationSymmetry K)
    (hRR : ∀ x, R (R x) = R x)
    (hR : ∀ {x y}, x ∈ K → y ∈ K → R x + (y - R y) ∈ K)
    (hS : ∀ {x y}, x ∈ K → y ∈ K → S x + (y - S y) ∈ K)
    (h0 : 0 ∈ K) {z : V} (hz : z ∈ K) :
    R (S (z - R z)) = 0 := by
  let b := z - R z
  let d := R (S b)
  have hRb : R b = 0 := by simp [b,hRR]
  have ht : ∀ {x : V}, x ∈ K → (x + d ∈ K ∧ x - d ∈ K) := by
    intro x hx
    have hx' : R x ∈ K := by simpa using hR hx h0
    have ha : R x + b ∈ K := hR hx hz
    have h1 := hR (hS ha hx') hx
    have h2 := hR (hS hx' ha) hx
    constructor
    · convert h1 using 1
      change x + R (S b) = R (S (R x+b) + (R x-S (R x))) + (x-R x)
      simp only [map_add,map_sub,hRR]
      abel
    · convert h2 using 1
      change x - R (S b) = R (S (R x) + (R x+b-S (R x+b))) + (x-R x)
      simp only [map_add,map_sub,hRR,hRb]
      abel
  apply hK d
  intro x
  exact ⟨fun hx => (ht hx).1, fun hx => by simpa using (ht hx).2⟩

theorem CenteredProduct.cross_block_zero (hP : CenteredProduct K ι P) (hQ : CenteredProduct K κ Q)
    (hK : HasNoTranslationSymmetry K) (i : ι) (j : κ) {z : V} (hz : z ∈ K) :
    P i (Q j (z - P i z)) = 0 :=
  projectionSwitch_cross_zero (P i) (Q j) hK (hP.diag i) (hP.switch_mem i)
    (hQ.switch_mem j) hP.zero_mem hz

theorem CenteredProduct.cross_complement_zero (hP : CenteredProduct K ι P) (hQ : CenteredProduct K κ Q)
    (hK : HasNoTranslationSymmetry K) (i : ι) (j : κ) {z : V} (hz : z ∈ K) :
    Q j (P i z) - P i (Q j (P i z)) = 0 := by
  let R := LinearMap.id - P i
  have hRR : ∀ x, R (R x) = R x := by
    intro x
    simp [R,map_sub,hP.diag]
  have hRS : ∀ {x y}, x ∈ K → y ∈ K → R x + (y - R y) ∈ K := by
    intro x y hx hy
    simpa [R] using hP.switch_complement_mem i hy hx
  have h := projectionSwitch_cross_zero R (Q j) hK hRR hRS
    (hQ.switch_mem j) hP.zero_mem hz
  simpa [R] using h

theorem CenteredProduct.commute (hP : CenteredProduct K ι P) (hQ : CenteredProduct K κ Q)
    (hK : HasNoTranslationSymmetry K) (hspan : Submodule.span ℝ K = ⊤) (i : ι) (j : κ) :
    (P i).comp (Q j) = (Q j).comp (P i) := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span ℝ K := by rw [hspan]; exact Submodule.mem_top
  apply Submodule.span_induction (p := fun w _ => P i (Q j w) = Q j (P i w)) _ _ _ _ hz
  · intro x hx
    have ha := hP.cross_block_zero hQ hK i j hx
    have hb := hP.cross_complement_zero hQ hK i j hx
    rw [map_sub,map_sub,sub_eq_zero] at ha
    exact ha.trans (sub_eq_zero.mp hb).symm
  · simp
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro a x _ hx
    simp [hx]

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {κ : Type w} {K : Set V}
variable {P : ι → V →ₗ[ℝ] V} {Q : κ → V →ₗ[ℝ] V}

/-- The exact product coordinate map, with arbitrary (not just finite)
index set and the full simultaneous grid. -/
@[expose] def CenteredProduct.productEquiv (hP : CenteredProduct K ι P) :
    K ≃ (∀ i, P i '' K) := Equiv.ofBijective
  (fun x i => ⟨P i x,mem_image_of_mem (P i) x.2⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (hP.detect fun i => congrArg Subtype.val (congrFun he i))
    · intro a
      obtain ⟨x,hx,he⟩ := hP.assemble (fun i => (a i).1) (fun i => (a i).2)
      exact ⟨⟨x,hx⟩,funext fun i => Subtype.ext (he i)⟩)

@[simp] theorem CenteredProduct.productEquiv_val (hP : CenteredProduct K ι P)
    (x : K) (i : ι) : ((hP.productEquiv x) i).1 = P i x := rfl

@[simp] theorem CenteredProduct.productEquiv_symm_val (hP : CenteredProduct K ι P)
    (a : ∀ i, P i '' K) (i : ι) : P i (hP.productEquiv.symm a).1 = (a i).1 := by
  exact congrArg (fun w : ∀ i, P i '' K => (w i).1) (hP.productEquiv.apply_symm_apply a)

abbrev RefinementFactors (K : Set V) (P : ι → V →ₗ[ℝ] V) (Q : κ → V →ₗ[ℝ] V) :=
  ∀ i j, (P i '' K ∩ Q j '' K : Set V)

variable (hP : CenteredProduct K ι P) (hQ : CenteredProduct K κ Q)
variable (hC : ∀ i j, (P i).comp (Q j) = (Q j).comp (P i))

theorem commute_apply_of_comp (hC : ∀ i j, (P i).comp (Q j) = (Q j).comp (P i))
    (i : ι) (j : κ) (x : V) : P i (Q j x) = Q j (P i x) :=
  DFunLike.congr_fun (hC i j) x

include hP hQ hC in
theorem CenteredProduct.refinement_coordinate_mem (x : K) (i : ι) (j : κ) :
    P i (Q j x) ∈ P i '' K ∩ Q j '' K :=
  ⟨mem_image_of_mem (P i) (hQ.map_mem j x.2),by
    rw [commute_apply_of_comp hC i j]
    exact mem_image_of_mem (Q j) (hP.map_mem i x.2)⟩

@[expose] def CenteredProduct.refinementForward (x : K) : RefinementFactors K P Q :=
  fun i j => ⟨P i (Q j x), hP.refinement_coordinate_mem hQ hC x i j⟩

@[expose] def CenteredProduct.refinementRow (a : RefinementFactors K P Q) (i : ι) : K :=
  hQ.productEquiv.symm (fun j => ⟨(a i j).1,(a i j).2.2⟩)

include hP hC in
theorem CenteredProduct.refinementRow_mem (a : RefinementFactors K P Q) (i : ι) :
    (hQ.refinementRow a i).1 ∈ P i '' K := by
  refine ⟨(hQ.refinementRow a i).1,(hQ.refinementRow a i).2,?_⟩
  apply hQ.detect
  intro j
  rw [← commute_apply_of_comp hC i j]
  have e : Q j (hQ.refinementRow a i).1 = (a i j).1 := hQ.productEquiv_symm_val _ _
  rw [e]
  obtain ⟨x,_,hx⟩ := (a i j).2.1
  rw [← hx, hP.diag]

@[expose] def CenteredProduct.refinementBackward (a : RefinementFactors K P Q) : K :=
  hP.productEquiv.symm (fun i => ⟨(hQ.refinementRow a i).1,
    hP.refinementRow_mem hQ hC a i⟩)

theorem CenteredProduct.refinementForward_injective :
    Injective (hP.refinementForward hQ hC) := by
  intro x y he
  apply Subtype.ext
  apply hQ.detect
  intro j
  apply hP.detect
  intro i
  exact congrArg (fun b : RefinementFactors K P Q => (b i j).1) he

theorem CenteredProduct.refinement_rightInverse (a : RefinementFactors K P Q) :
    hP.refinementForward hQ hC (hP.refinementBackward hQ hC a) = a := by
  funext i j
  apply Subtype.ext
  change P i (Q j (hP.refinementBackward hQ hC a).1) = (a i j).1
  rw [commute_apply_of_comp hC i j]
  have e : P i (hP.refinementBackward hQ hC a).1 = (hQ.refinementRow a i).1 :=
    hP.productEquiv_symm_val _ _
  rw [e]
  exact hQ.productEquiv_symm_val _ _

@[expose] def CenteredProduct.refinementEquiv : K ≃ RefinementFactors K P Q where
  toFun := hP.refinementForward hQ hC
  invFun := hP.refinementBackward hQ hC
  left_inv _x := hP.refinementForward_injective hQ hC (hP.refinement_rightInverse hQ hC _)
  right_inv := hP.refinement_rightInverse hQ hC

section
variable [TopologicalSpace V]

theorem CenteredProduct.refinement_continuous
    (hp : Continuous hP.productEquiv) (hq : Continuous hQ.productEquiv) :
    Continuous (hP.refinementEquiv hQ hC) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  have h1 : Continuous (fun x : K => ((hQ.productEquiv x) j).1) :=
    continuous_subtype_val.comp ((continuous_apply j).comp hq)
  have h2 : Continuous (fun x : K => ((hP.productEquiv x) i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp hp)
  have h3 : Continuous (fun x : K => (⟨Q j x, hQ.map_mem j x.2⟩ : K)) :=
    h1.subtype_mk _
  exact h2.comp h3

theorem CenteredProduct.refinement_symm_continuous
    (hp : Continuous hP.productEquiv.symm) (hq : Continuous hQ.productEquiv.symm) :
    Continuous (hP.refinementEquiv hQ hC).symm := by
  apply hp.comp
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_subtype_val.comp
  apply hq.comp
  apply continuous_pi
  intro j
  exact (continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))).subtype_mk _

end
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w t
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {W : Type t} [AddCommGroup W] [Module ℝ W]
variable {ι : Type v} {κ : Type w} {K : Set V}

/-- Every vector of the span of a centered convex set is a nonnegative
multiple of one actual difference. -/
theorem centeredConvex_span_difference {z : V} (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hz : z ∈ Submodule.span ℝ K) :
    ∃ (c : ℝ) (_ : 0 ≤ c) (x : V) (_ : x ∈ K) (y : V) (_ : y ∈ K), z = c • (x-y) := by
  apply Submodule.span_induction (p := fun z _ =>
    ∃ (c : ℝ) (_ : 0 ≤ c) (x : V) (_ : x ∈ K) (y : V) (_ : y ∈ K), z = c • (x-y)) _ _ _ _ hz
  · exact fun x hx => ⟨1,zero_le_one,x,hx,0,h0,by simp⟩
  · exact ⟨0,le_rfl,0,h0,0,h0,by simp⟩
  · intro _ _ _ _ hxR hyR
    obtain ⟨c,hc,x,hx,y,hy,rfl⟩ := hxR
    obtain ⟨d,hd,s,hs,t,ht,rfl⟩ := hyR
    have hcd := add_nonneg hc hd
    by_cases h : c+d=0
    · have e₁ : c=0 := le_antisymm (by linarith) hc
      have e₂ : d=0 := le_antisymm (by linarith) hd
      exact ⟨0,le_rfl,0,h0,0,h0,by simp [e₁,e₂]⟩
    · have hsums : c/(c+d) + d/(c+d) = 1 := by rw [← add_div,div_self h]
      have hcoef₁ := div_nonneg hc hcd
      have hcoef₂ := div_nonneg hd hcd
      refine ⟨c+d,hcd,_,hK hx hs hcoef₁ hcoef₂ hsums,_,hK hy ht hcoef₁ hcoef₂ hsums,?_⟩
      simp only [smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ h]
      abel
  · intro c _ _ hz
    obtain ⟨d,hd,x,hx,y,hy,rfl⟩ := hz
    by_cases hc : 0 ≤ c
    · exact ⟨c*d,mul_nonneg hc hd,x,hx,y,hy,smul_smul _ _ _⟩
    · have hc' : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
      refine ⟨(-c)*d,mul_nonneg hc' hd,y,hy,x,hx,?_⟩
      rw [smul_smul,neg_mul,neg_smul,← smul_neg,neg_sub]

/-- Convex-combination affinity is enough to extend the coordinate maps;
linearity on the ambient vector space is not assumed. -/
def CenteredAffineOn (K : Set V) (f : V → W) : Prop :=
  f 0 = 0 ∧ ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a+b=1 → f (a • x + b • y) = a • f x + b • f y

theorem centeredAffineOn_exists_linear (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hspan : Submodule.span ℝ K = ⊤) {f : V → W} (hf : CenteredAffineOn K f) :
    ∃ L : V →ₗ[ℝ] W, Set.EqOn L f K := by
  let G : Set (V × W) := {z | z.1 ∈ K ∧ z.2 = f z.1}
  let U := Submodule.span ℝ G
  have hG : Convex ℝ G := by
    rintro ⟨x, fx⟩ hp ⟨y,fy⟩ hq a b ha hb hab
    change x ∈ K ∧ fx = f x at hp
    change y ∈ K ∧ fy = f y at hq
    obtain ⟨hx,rfl⟩ := hp
    obtain ⟨hy,rfl⟩ := hq
    exact ⟨hK hx hy ha hb hab,(hf.2 hx hy ha hb hab).symm⟩
  have hG0 : 0 ∈ G := ⟨h0,hf.1.symm⟩
  let F : U →ₗ[ℝ] V := (LinearMap.fst ℝ V W).domRestrict U
  have hF : Injective F := (injective_iff_map_eq_zero F).2 (by
    rintro ⟨z,hz⟩ h
    change z.1 = 0 at h
    apply Subtype.ext
    change z = 0
    obtain ⟨c,hc,x,hx,y,hy,rfl⟩ := centeredConvex_span_difference hG hG0 hz
    by_cases hcz : c=0
    · simp [hcz]
    have hxy : x.1 = y.1 := sub_eq_zero.mp ((smul_eq_zero.mp (show c • (x.1-y.1) = 0 from h)).resolve_left hcz)
    have he : x = y := Prod.ext hxy (hx.2.trans (hxy ▸ hy.2.symm))
    simp [he])
  have hFS : Surjective F := LinearMap.range_eq_top.mp (by
    change ((LinearMap.fst ℝ V W).domRestrict U).range = _
    rw [LinearMap.range_domRestrict]
    change Submodule.map (LinearMap.fst ℝ V W) (Submodule.span ℝ G) = _
    rw [Submodule.map_span]
    convert hspan using 2
    ext x
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact hx
    · exact fun hx => ⟨(x,f x),⟨hx,rfl⟩,rfl⟩)
  let E := LinearEquiv.ofBijective F ⟨hF,hFS⟩
  refine ⟨((LinearMap.snd ℝ V W).domRestrict U).comp E.symm.toLinearMap,?_⟩
  intro x hx
  let z : U := ⟨(x,f x),Submodule.subset_span (show (x,f x) ∈ G from ⟨hx,rfl⟩)⟩
  have hz : E z = x := rfl
  have he : E.symm x = z := E.symm_apply_eq.mpr hz.symm
  change (E.symm x).1.2 = f x
  rw [he]

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {κ : Type w} {K : Set V}

theorem centered_span_eq_of_eqOn {L M : V →ₗ[ℝ] V} (hspan : Submodule.span ℝ K = ⊤)
    (h : Set.EqOn L M K) : L = M :=
  LinearMap.ext fun x => LinearMap.eqOn_span h (by rw [hspan]; exact Submodule.mem_top)

theorem centeredAffineProduct_extend (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hspan : Submodule.span ℝ K = ⊤)
    (f : ι → V → V)
    (hAffine : ∀ i, CenteredAffineOn K (f i))
    (hKM : ∀ i ⦃x⦄, x ∈ K → f i x ∈ K)
    (hDiag : ∀ i ⦃x⦄, x ∈ K → f i (f i x) = f i x)
    (hOff : ∀ {i j}, i ≠ j → ∀ ⦃x⦄, x ∈ K → f i (f j x) = 0)
    (hDet : ∀ {x y}, x ∈ K → y ∈ K → (∀ i, f i x = f i y) → x=y)
    (hAss : ∀ a : ι → V, (∀ i, a i ∈ f i '' K) → ∃ x ∈ K, ∀ i, f i x = a i) :
    ∃ P : ι → V →ₗ[ℝ] V, (∀ i, Set.EqOn (P i) (f i) K) ∧ CenteredProduct K ι P := by
  choose P hP using fun i => centeredAffineOn_exists_linear hK h0 hspan (hAffine i)
  refine ⟨P,hP,⟨h0,?_,?_,?_,?_,?_⟩⟩
  · exact fun i x hx => (hP i hx).symm ▸ hKM i hx
  · intro i x
    have e : (P i).comp (P i) = P i := centered_span_eq_of_eqOn hspan (by
      intro z hz
      change P i (P i z) = P i z
      rw [hP i hz,hP i (hKM i hz),hDiag i hz])
    exact DFunLike.congr_fun e x
  · intro i j hij x
    have e : (P i).comp (P j) = 0 := centered_span_eq_of_eqOn hspan (by
      intro z hz
      change P i (P j z) = 0
      rw [hP j hz,hP i (hKM j hz),hOff hij hz])
    exact DFunLike.congr_fun e x
  · intro x y he
    have hxy : x-y ∈ Submodule.span ℝ K := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨c,_,a,ha,b,hb,hab⟩ := centeredConvex_span_difference hK h0 hxy
    apply sub_eq_zero.mp
    rw [hab]
    by_cases hc : c=0
    · simp [hc]
    · have hF : ∀ i, f i a = f i b := by
        intro i
        have hlin := congrArg (P i) hab
        simp only [map_sub,map_smul,he,sub_self,hP i ha,hP i hb] at hlin
        exact sub_eq_zero.mp ((smul_eq_zero.mp hlin.symm).resolve_left hc)
      simp [hDet ha hb hF]
  · intro a hA
    obtain ⟨x,hx,hxA⟩ := hAss a (by
      intro i
      obtain ⟨y,hy,e⟩ := hA i
      exact ⟨y,hy,(hP i hy).symm.trans e⟩)
    exact ⟨x,hx,fun i => (hP i hx).trans (hxA i)⟩

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {K : Set V}
variable {F : ι → Type w} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

/-- A literal affine bijection with an unrestricted product of sets,
using the chosen origin on the original set and its image in the factors.
Affineness is only a convex-combination identity on the given set. -/
structure CenteredAffinePresentation (K : Set V) (Kf : ∀ i, Set (F i)) where
  convex : Convex ℝ K
  zero_mem : 0 ∈ K
  zeros : ∀ i, 0 ∈ Kf i
  equiv : K ≃ (∀ i, Kf i)
  center : ∀ i, (equiv ⟨0,zero_mem⟩ i).1 = 0
  affine : ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (i : ι),
    (equiv ⟨a • x.1 + b • y.1,convex x.2 y.2 ha hb hab⟩ i).1 =
      a • (equiv x i).1 + b • (equiv y i).1

namespace CenteredAffinePresentation
variable (A : CenteredAffinePresentation K Kf)

@[expose] def row (i : ι) (r : Kf i) : K := by
  classical
  exact A.equiv.symm (Function.update (fun j => ⟨0,A.zeros j⟩) i r)

@[simp] theorem row_self (i : ι) (r : Kf i) :
    A.equiv (A.row i r) i = r := by
  classical
  simp [row]

theorem row_other {i j : ι} (h : j ≠ i) (r : Kf i) :
    (A.equiv (A.row i r) j).1 = 0 := by
  classical
  simp [row,Function.update_of_ne h]

theorem row_zero (i : ι) :
    A.row i ⟨0,A.zeros i⟩ = ⟨0,A.zero_mem⟩ := by
  apply A.equiv.injective
  funext j
  apply Subtype.ext
  rw [A.center]
  by_cases h : j=i
  · subst j
    simp
  · exact A.row_other h _

@[expose] def coordinate (i : ι) (x : V) : V := by
  classical
  exact if hx : x∈K then (A.row i (A.equiv ⟨x,hx⟩ i)).1 else 0

theorem coordinate_of_mem (i : ι) {x : V} (hx : x∈K) :
    A.coordinate i x = (A.row i (A.equiv ⟨x,hx⟩ i)).1 := by simp [coordinate,hx]

theorem coordinate_mem (i : ι) {x : V} (hx : x∈K) : A.coordinate i x ∈ K := by
  rw [A.coordinate_of_mem i hx]
  exact (A.row i (A.equiv ⟨x,hx⟩ i)).2

theorem coordinate_centeredAffine (i : ι) : CenteredAffineOn K (A.coordinate i) := by
  constructor
  · rw [A.coordinate_of_mem i A.zero_mem]
    have e : A.equiv ⟨0,A.zero_mem⟩ i = ⟨0,A.zeros i⟩ := Subtype.ext (A.center i)
    rw [e,A.row_zero]
  · intro x y hx hy a b ha hb hab
    rw [A.coordinate_of_mem i (A.convex hx hy ha hb hab), A.coordinate_of_mem i hx, A.coordinate_of_mem i hy]
    let l : K := A.row i (A.equiv ⟨a • x + b • y,A.convex hx hy ha hb hab⟩ i)
    let rx := A.row i (A.equiv ⟨x,hx⟩ i)
    let ry := A.row i (A.equiv ⟨y,hy⟩ i)
    let r : K := ⟨a • rx.1 + b • ry.1,A.convex rx.2 ry.2 ha hb hab⟩
    change l.1 = r.1
    suffices l = r from congrArg Subtype.val this
    apply A.equiv.injective
    funext j
    apply Subtype.ext
    change (A.equiv l j).1 = (A.equiv r j).1
    rw [show (A.equiv r j).1 = a • (A.equiv rx j).1 + b • (A.equiv ry j).1 from
      A.affine rx ry a b ha hb hab j]
    by_cases hij : j=i
    · subst j
      simp only [l,rx,ry,row_self]
      exact A.affine ⟨x,hx⟩ ⟨y,hy⟩ a b ha hb hab i
    · rw [A.row_other hij,A.row_other hij,A.row_other hij]
      simp

theorem equiv_coordinate (i : ι) (x : K) :
    A.equiv ⟨A.coordinate i x,A.coordinate_mem i x.2⟩ i = A.equiv x i := by
  have e : (⟨A.coordinate i x,A.coordinate_mem i x.2⟩ : K) = A.row i (A.equiv x i) :=
    Subtype.ext (A.coordinate_of_mem i x.2)
  rw [e,A.row_self]

theorem equiv_coordinate_other {i j : ι} (h : j≠i) (x : K) :
    A.equiv ⟨A.coordinate i x,A.coordinate_mem i x.2⟩ j = ⟨0,A.zeros j⟩ := by
  have e : (⟨A.coordinate i x,A.coordinate_mem i x.2⟩ : K) = A.row i (A.equiv x i) :=
    Subtype.ext (A.coordinate_of_mem i x.2)
  rw [e]
  exact Subtype.ext (A.row_other h _)

theorem induce_linear (hspan : Submodule.span ℝ K = ⊤) :
    ∃ P : ι → V →ₗ[ℝ] V, (∀ i, Set.EqOn (P i) (A.coordinate i) K) ∧
      CenteredProduct K ι P := by
  apply centeredAffineProduct_extend A.convex A.zero_mem hspan A.coordinate
    A.coordinate_centeredAffine A.coordinate_mem
  · intro i x hx
    rw [A.coordinate_of_mem i (A.coordinate_mem i hx)]
    rw [A.equiv_coordinate i ⟨x,hx⟩]
    exact (A.coordinate_of_mem i hx).symm
  · intro i j hij x hx
    rw [A.coordinate_of_mem i (A.coordinate_mem j hx)]
    rw [A.equiv_coordinate_other hij ⟨x,hx⟩,A.row_zero]
  · intro x y hx hy he
    have e : (⟨x,hx⟩ : K) = ⟨y,hy⟩ := A.equiv.injective (by
      funext i
      rw [← A.equiv_coordinate i ⟨x,hx⟩, ← A.equiv_coordinate i ⟨y,hy⟩]
      exact congrArg (fun z : K => A.equiv z i) (Subtype.ext (he i)))
    exact congrArg Subtype.val e
  · intro a ha
    choose x hx he using ha
    let z := A.equiv.symm (fun i => A.equiv ⟨x i,hx i⟩ i)
    refine ⟨z,z.2,?_⟩
    intro i
    rw [A.coordinate_of_mem i z.2]
    have ei : A.equiv z i = A.equiv ⟨x i,hx i⟩ i :=
      congrFun (A.equiv.apply_symm_apply _) i
    rw [ei]
    exact (A.coordinate_of_mem i (hx i)).symm.trans (he i)

end CenteredAffinePresentation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w t r
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {K : Set V}
variable {F : ι → Type w} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

namespace CenteredAffinePresentation
variable (A : CenteredAffinePresentation K Kf)
variable {P : ι → V →ₗ[ℝ] V} (hP : CenteredProduct K ι P)
variable (hPA : ∀ i, Set.EqOn (P i) (A.coordinate i) K)
variable [TopologicalSpace V] [∀ i, TopologicalSpace (Kf i)]

theorem row_continuous (hinv : Continuous A.equiv.symm) (i : ι) : Continuous (A.row i) := by
  classical
  apply hinv.comp
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j
    simp only [Function.update_self]
    change Continuous (id : Kf i → Kf i)
    exact continuous_id
  · simpa only [Function.update_of_ne h] using
      (continuous_const (y := (⟨0,A.zeros j⟩ : Kf j)))

include hPA in
theorem productEquiv_continuous (h : Continuous A.equiv) (hinv : Continuous A.equiv.symm) :
    Continuous hP.productEquiv := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have h1 : Continuous (fun x : K => A.equiv x i) := (continuous_apply i).comp h
  have h2 := continuous_subtype_val.comp ((A.row_continuous hinv i).comp h1)
  convert h2 using 1
  ext1 x
  exact (hPA i x.2).trans (A.coordinate_of_mem i x.2)

include hPA in
theorem productEquiv_symm_continuous (h : Continuous A.equiv) (hinv : Continuous A.equiv.symm) :
    Continuous hP.productEquiv.symm := by
  let z : ∀ i, P i '' K → K := fun _ a =>
    ⟨a.1,by
      obtain ⟨x,hx,he⟩ := a.2
      exact he ▸ hP.map_mem _ hx⟩
  let R : (∀ i, P i '' K) → (∀ i, Kf i) := fun a i => A.equiv (z i (a i)) i
  have ht : Continuous (A.equiv.symm ∘ R) := by
    apply hinv.comp
    apply continuous_pi
    intro i
    have hz : Continuous (z i) := continuous_subtype_val.subtype_mk _
    exact ((continuous_apply i).comp h).comp (hz.comp (continuous_apply i))
  convert ht using 1
  funext a
  apply hP.productEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext i
  apply Subtype.ext
  let x := A.equiv.symm (R a)
  change (a i).1 = P i x.1
  have hx : A.equiv x i = A.equiv (z i (a i)) i := congrFun (A.equiv.apply_symm_apply _) i
  have e : P i (z i (a i)).1 = (a i).1 := by
    change P i (a i).1 = (a i).1
    obtain ⟨u,_,hu⟩ := (a i).2
    rw [← hu,hP.diag]
  rw [← e,hPA i (z i (a i)).2,hPA i x.2,
    A.coordinate_of_mem i (z i (a i)).2,A.coordinate_of_mem i x.2,hx]

end CenteredAffinePresentation

variable {κ : Type t} {G : κ → Type r} [∀ j, AddCommGroup (G j)] [∀ j, Module ℝ (G j)]
variable {Kg : ∀ j, Set (G j)}

/-- Lemma 11.3.3 (Common refinement of affine products), coordinate
and exhaustive-grid clauses. Work in the span after translating the
chosen origin; the input maps need only preserve convex combinations. -/
theorem affineProductCommonRefinement (A : CenteredAffinePresentation K Kf)
    (B : CenteredAffinePresentation K Kg)
    (hK : HasNoTranslationSymmetry K) (hspan : Submodule.span ℝ K = ⊤) :
    ∃ (P : ι → V →ₗ[ℝ] V) (Q : κ → V →ₗ[ℝ] V),
      (∀ i, Set.EqOn (P i) (A.coordinate i) K) ∧
      (∀ j, Set.EqOn (Q j) (B.coordinate j) K) ∧
      (∀ i j, (P i).comp (Q j) = (Q j).comp (P i)) ∧
      ∃ E : K ≃ RefinementFactors K P Q, ∀ (x : K) i j, (E x i j).1 = P i (Q j x) := by
  obtain ⟨P,hPA,hP⟩ := A.induce_linear hspan
  obtain ⟨Q,hQB,hQ⟩ := B.induce_linear hspan
  let hC := hP.commute hQ hK hspan
  exact ⟨P,Q,hPA,hQB,hC,hP.refinementEquiv hQ hC,fun _ _ _ => rfl⟩

/-- Lemma 11.3.3, homeomorphism clause for the same coordinate grid. -/
theorem affineProductCommonRefinement_homeomorph [TopologicalSpace V]
    [∀ i, TopologicalSpace (Kf i)] [∀ j, TopologicalSpace (Kg j)]
    (A : CenteredAffinePresentation K Kf) (B : CenteredAffinePresentation K Kg)
    (hK : HasNoTranslationSymmetry K) (hspan : Submodule.span ℝ K = ⊤)
    (hA : Continuous A.equiv) (hAi : Continuous A.equiv.symm)
    (hB : Continuous B.equiv) (hBi : Continuous B.equiv.symm) :
    ∃ (P : ι → V →ₗ[ℝ] V) (Q : κ → V →ₗ[ℝ] V),
      (∀ i, Set.EqOn (P i) (A.coordinate i) K) ∧
      (∀ j, Set.EqOn (Q j) (B.coordinate j) K) ∧
      (∀ i j, (P i).comp (Q j) = (Q j).comp (P i)) ∧
      ∃ E : K ≃ₜ RefinementFactors K P Q, ∀ (x : K) i j, (E x i j).1 = P i (Q j x) := by
  obtain ⟨P,hPA,hP⟩ := A.induce_linear hspan
  obtain ⟨Q,hQB,hQ⟩ := B.induce_linear hspan
  let hC := hP.commute hQ hK hspan
  let E : K ≃ₜ RefinementFactors K P Q := {
    toEquiv := hP.refinementEquiv hQ hC
    continuous_toFun := hP.refinement_continuous hQ hC
      (A.productEquiv_continuous hP hPA hA hAi) (B.productEquiv_continuous hQ hQB hB hBi)
    continuous_invFun := hP.refinement_symm_continuous hQ hC
      (A.productEquiv_symm_continuous hP hPA hA hAi) (B.productEquiv_symm_continuous hQ hQB hB hBi) }
  exact ⟨P,Q,hPA,hQB,hC,E,fun _ _ _ => rfl⟩

#print axioms affineProductCommonRefinement
#print axioms affineProductCommonRefinement_homeomorph

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

abbrev translatedSet (K : Set V) (c : V) := {x : V | x+c ∈ K}
abbrev centeredAmbient (K : Set V) (c : V) := Submodule.span ℝ (translatedSet K c)
abbrev centeredSet (K : Set V) (c : V) := {x : centeredAmbient K c | (x : V) ∈ translatedSet K c}

theorem translatedSet_convex {K : Set V} (hK : Convex ℝ K) (c : V) :
    Convex ℝ (translatedSet K c) := by
  intro x hx y hy a b ha hb hab
  have h := hK hx hy ha hb hab
  change a • x + b • y + c ∈ K
  have e : a • x + b • y + c = a • (x+c) + b • (y+c) := by
    simp only [smul_add]
    have ec : a • c + b • c = c := by rw [← add_smul,hab,one_smul]
    calc
      _ = a • x + b • y + (a • c + b • c) := by rw [ec]
      _ = _ := by abel
  rw [e]
  exact h

theorem centeredSet_convex {K : Set V} (hK : Convex ℝ K) (c : V) :
    Convex ℝ (centeredSet K c) := by
  intro x hx y hy a b ha hb hab
  exact translatedSet_convex hK c hx hy ha hb hab

theorem centeredSet_zero_mem {K : Set V} {c : V} (hc : c∈K) : 0 ∈ centeredSet K c := by
  change 0 + c ∈ K
  simpa using hc

theorem centeredSet_span (K : Set V) (c : V) : Submodule.span ℝ (centeredSet K c) = ⊤ := by
  let S := centeredAmbient K c
  change Submodule.span ℝ (centeredSet K c) = (⊤ : Submodule ℝ S)
  apply Submodule.map_injective_of_injective (f := S.subtype) Subtype.val_injective
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · exact fun hx => ⟨⟨x,Submodule.subset_span hx⟩,hx,rfl⟩

@[expose] def translateEquiv (K : Set V) (c : V) : K ≃ translatedSet K c where
  toFun x := ⟨x.1-c,by change x.1-c+c∈K; simp⟩
  invFun y := ⟨y.1+c,y.2⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

@[expose] def centeredEquiv (K : Set V) (c : V) : K ≃ centeredSet K c :=
  (translateEquiv K c).trans {
    toFun := fun x => ⟨⟨x.1,Submodule.subset_span x.2⟩,x.2⟩
    invFun := fun x => ⟨x.1.1,x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

@[simp] theorem centeredEquiv_val (K : Set V) (c : V) (x : K) :
    (centeredEquiv K c x).1.1 = x.1-c := rfl

@[simp] theorem centeredEquiv_symm_val (K : Set V) (c : V) (x : centeredSet K c) :
    ((centeredEquiv K c).symm x).1 = x.1.1+c := rfl

theorem centeredSet_noTranslation {K : Set V} (c : V) (hK : HasNoTranslationSymmetry K) :
    HasNoTranslationSymmetry (centeredSet K c) := by
  intro d hd
  apply Subtype.ext
  apply hK d.1
  intro x
  constructor
  · intro hx
    let y := centeredEquiv K c ⟨x,hx⟩
    have h := (hd y.1).mp y.2
    change x-c+d.1+c ∈ K at h
    convert h using 1
    abel
  · intro hx
    let y := centeredEquiv K c ⟨x+d.1,hx⟩
    have h := (hd (y.1-d)).mpr (by simp [y.2])
    change x+d.1-c-d.1+c ∈ K at h
    convert h using 1
    abel

section
variable [TopologicalSpace V] [ContinuousAdd V]

omit [Module ℝ V] in
theorem translateEquiv_continuous (K : Set V) (c : V) :
    Continuous (translateEquiv K c) := by
  apply Continuous.subtype_mk
  simp only [sub_eq_add_neg]
  change Continuous (Subtype.val + (fun _ : K => -c))
  exact continuous_subtype_val.add continuous_const

omit [Module ℝ V] in
theorem translateEquiv_symm_continuous (K : Set V) (c : V) :
    Continuous (translateEquiv K c).symm :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem centeredEquiv_continuous (K : Set V) (c : V) :
    Continuous (centeredEquiv K c) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun x : K => x.1-c)
  simp only [sub_eq_add_neg]
  change Continuous (Subtype.val + (fun _ : K => -c))
  exact continuous_subtype_val.add continuous_const

theorem centeredEquiv_symm_continuous (K : Set V) (c : V) :
    Continuous (centeredEquiv K c).symm :=
  ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).subtype_mk _

end
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w t r
variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {ι : Type v} {K : Set V}
variable {F : ι → Type w} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

/-- No topological or ambient-linear extension is imposed on this input. -/
def IsAffineProductOn (hK : Convex ℝ K) (e : K ≃ (∀ i, Kf i)) : Prop :=
  ∀ (x y : K) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (i : ι),
    (e ⟨a • x.1 + b • y.1,hK x.2 y.2 ha hb hab⟩ i).1 =
      a • (e x i).1 + b • (e y i).1

abbrev recenteredFactors (e : K ≃ (∀ i, Kf i)) (c : K) (i : ι) :=
  translatedSet (Kf i) (e c i).1

@[expose] def recenteredProductEquiv (e : K ≃ (∀ i, Kf i)) (c : K) :
    centeredSet K c.1 ≃ (∀ i, recenteredFactors e c i) :=
  (centeredEquiv K c.1).symm.trans (e.trans (Equiv.piCongrRight (fun i =>
    translateEquiv (Kf i) (e c i).1)))

omit [∀ i, Module ℝ (F i)] in
@[simp] theorem recenteredProductEquiv_val (e : K ≃ (∀ i, Kf i)) (c : K)
    (x : centeredSet K c.1) (i : ι) :
    (recenteredProductEquiv e c x i).1 = (e ((centeredEquiv K c.1).symm x) i).1-(e c i).1 := rfl

@[expose] def recenteredAffinePresentation (hK : Convex ℝ K) (e : K ≃ (∀ i, Kf i))
    (he : IsAffineProductOn hK e) (c : K) :
    CenteredAffinePresentation (centeredSet K c.1) (recenteredFactors e c) where
  convex := centeredSet_convex hK _
  zero_mem := centeredSet_zero_mem c.2
  zeros := fun i => by
    change 0 + (e c i).1 ∈ Kf i
    simp
  equiv := recenteredProductEquiv e c
  center := by
    intro i
    have e0 : (centeredEquiv K c.1).symm ⟨0,centeredSet_zero_mem c.2⟩ = c := Subtype.ext (zero_add _)
    rw [recenteredProductEquiv_val,e0,sub_self]
  affine := by
    intro x y a b ha hb hab i
    let j := (centeredEquiv K c.1).symm
    let z : centeredSet K c.1 := ⟨a • x.1 + b • y.1,centeredSet_convex hK _ x.2 y.2 ha hb hab⟩
    change (recenteredProductEquiv e c z i).1 =
      a • (recenteredProductEquiv e c x i).1 + b • (recenteredProductEquiv e c y i).1
    simp only [recenteredProductEquiv_val]
    have eJ : j z = ⟨a • (j x).1 + b • (j y).1,hK (j x).2 (j y).2 ha hb hab⟩ := by
      apply Subtype.ext
      change a • x.1.1 + b • y.1.1 + c.1 = a • (x.1.1+c.1) + b • (y.1.1+c.1)
      simp only [smul_add]
      have p : a • c.1 + b • c.1 = c.1 := by rw [← add_smul,hab,one_smul]
      calc
        _ = a • x.1.1 + b • y.1.1 + (a • c.1 + b • c.1) := by rw [p]
        _ = _ := by abel
    change (e (j z) i).1 - (e c i).1 = a • ((e (j x) i).1 - (e c i).1) + b • ((e (j y) i).1 - (e c i).1)
    rw [eJ,he (j x) (j y) a b ha hb hab i]
    simp only [smul_sub]
    have p : a • (e c i).1 + b • (e c i).1 = (e c i).1 := by rw [← add_smul,hab,one_smul]
    calc
      _ = a • (e (j x) i).1 + b • (e (j y) i).1 - (a • (e c i).1 + b • (e c i).1) := by rw [p]
      _ = _ := by abel

section
variable [TopologicalSpace V] [ContinuousAdd V]
variable [∀ i, TopologicalSpace (F i)] [∀ i, ContinuousAdd (F i)]

omit [∀ i, Module ℝ (F i)] in
theorem recenteredProductEquiv_continuous (e : K ≃ (∀ i, Kf i)) (c : K) (h : Continuous e) :
    Continuous (recenteredProductEquiv e c) := by
  apply continuous_pi
  intro i
  exact (translateEquiv_continuous (Kf i) _).comp
    (((continuous_apply i).comp h).comp (centeredEquiv_symm_continuous _ _))

omit [∀ i, Module ℝ (F i)] in
theorem recenteredProductEquiv_symm_continuous (e : K ≃ (∀ i, Kf i)) (c : K) (h : Continuous e.symm) :
    Continuous (recenteredProductEquiv e c).symm := by
  apply (centeredEquiv_continuous _ _).comp
  apply h.comp
  apply continuous_pi
  intro i
  exact (translateEquiv_symm_continuous (Kf i) _).comp (continuous_apply i)
end

variable {κ : Type t} {G : κ → Type r} [∀ j, AddCommGroup (G j)] [∀ j, Module ℝ (G j)]
variable {Kg : ∀ j, Set (G j)}

/-- Arbitrary-pivot, arbitrary-ambient form of Lemma 11.3.3. The
underlying full product uses exactly the intersections of its factors. -/
theorem affineProductCommonRefinement_exact (hK : Convex ℝ K) (hs : HasNoTranslationSymmetry K)
    (c : K) (e : K ≃ (∀ i, Kf i)) (f : K ≃ (∀ j, Kg j))
    (he : IsAffineProductOn hK e) (hf : IsAffineProductOn hK f) :
    ∃ (P : ι → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1)
      (Q : κ → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1),
      (∀ i, Set.EqOn (P i) ((recenteredAffinePresentation hK e he c).coordinate i) (centeredSet K c.1)) ∧
      (∀ j, Set.EqOn (Q j) ((recenteredAffinePresentation hK f hf c).coordinate j) (centeredSet K c.1)) ∧
      (∀ i j, (P i).comp (Q j) = (Q j).comp (P i)) ∧
      ∃ E : K ≃ RefinementFactors (centeredSet K c.1) P Q,
        ∀ (x : K) i j, (E x i j).1 = P i (Q j (centeredEquiv K c.1 x).1) := by
  obtain ⟨P,Q,hP,hQ,hC,E,hE⟩ := affineProductCommonRefinement
    (recenteredAffinePresentation hK e he c) (recenteredAffinePresentation hK f hf c)
    (centeredSet_noTranslation _ hs) (centeredSet_span _ _)
  exact ⟨P,Q,hP,hQ,hC,(centeredEquiv K c.1).trans E,fun x i j => hE _ i j⟩

theorem affineProductCommonRefinement_exact_homeomorph
    [TopologicalSpace V] [ContinuousAdd V]
    [∀ i, TopologicalSpace (F i)] [∀ i, ContinuousAdd (F i)]
    [∀ j, TopologicalSpace (G j)] [∀ j, ContinuousAdd (G j)]
    (hK : Convex ℝ K) (hs : HasNoTranslationSymmetry K)
    (c : K) (e : K ≃ (∀ i, Kf i)) (f : K ≃ (∀ j, Kg j))
    (he : IsAffineProductOn hK e) (hf : IsAffineProductOn hK f)
    (h₁ : Continuous e) (h₁' : Continuous e.symm) (h₂ : Continuous f) (h₂' : Continuous f.symm) :
    ∃ (P : ι → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1)
      (Q : κ → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1),
      (∀ i, Set.EqOn (P i) ((recenteredAffinePresentation hK e he c).coordinate i) (centeredSet K c.1)) ∧
      (∀ j, Set.EqOn (Q j) ((recenteredAffinePresentation hK f hf c).coordinate j) (centeredSet K c.1)) ∧
      (∀ i j, (P i).comp (Q j) = (Q j).comp (P i)) ∧
      ∃ E : K ≃ₜ RefinementFactors (centeredSet K c.1) P Q,
        ∀ (x : K) i j, (E x i j).1 = P i (Q j (centeredEquiv K c.1 x).1) := by
  obtain ⟨P,Q,hP,hQ,hC,E,hE⟩ := affineProductCommonRefinement_homeomorph
    (recenteredAffinePresentation hK e he c) (recenteredAffinePresentation hK f hf c)
    (centeredSet_noTranslation _ hs) (centeredSet_span _ _)
    (recenteredProductEquiv_continuous e c h₁) (recenteredProductEquiv_symm_continuous e c h₁')
    (recenteredProductEquiv_continuous f c h₂) (recenteredProductEquiv_symm_continuous f c h₂')
  let j : K ≃ₜ centeredSet K c.1 := {
    toEquiv := centeredEquiv K c.1
    continuous_toFun := centeredEquiv_continuous _ _
    continuous_invFun := centeredEquiv_symm_continuous _ _ }
  exact ⟨P,Q,hP,hQ,hC,j.trans E,fun x i j => hE _ i j⟩

#print axioms affineProductCommonRefinement_exact
#print axioms affineProductCommonRefinement_exact_homeomorph

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open Set Function
universe u v w t r
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {K : Set V}
variable {ι : Type v} {F : ι → Type w} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
variable {Kf : ∀ i, Set (F i)}

@[expose, instance_reducible] def equivTransportTopology {A B : Type*} (e : A ≃ B) [T : TopologicalSpace A] :
    TopologicalSpace B := .induced e.symm T

theorem equiv_self_continuous_transport {A B : Type*} (e : A ≃ B) [T : TopologicalSpace A] :
    @Continuous A B T (equivTransportTopology e) e := by
  apply continuous_induced_rng.mpr
  have e' : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [e']
  exact continuous_id

theorem equiv_symm_continuous_transport {A B : Type*} (e : A ≃ B) [T : TopologicalSpace A] :
    @Continuous B A (equivTransportTopology e) T e.symm := continuous_induced_dom

/-- Place the original topology on the translated span by induction
along the translate-back map, not by an assumed continuity of addition. -/
@[expose, instance_reducible] def centeredSpanTransportTopology (K : Set V) (c : V) [T : TopologicalSpace V] :
    TopologicalSpace (centeredAmbient K c) := .induced (fun x => x.1+c) T

section
variable [TopologicalSpace V] [∀ i, TopologicalSpace (Kf i)]

def centeredEquivTransportHomeomorph (K : Set V) (c : V) :
    letI := centeredSpanTransportTopology K c
    K ≃ₜ centeredSet K c := by
  letI := centeredSpanTransportTopology K c
  refine {
    toEquiv := centeredEquiv K c
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    convert (continuous_subtype_val : Continuous (Subtype.val : K → V)) using 1
    funext x
    exact sub_add_cancel _ _
  · have hg : Continuous (fun z : centeredAmbient K c => z.1+c) := continuous_induced_dom
    exact (hg.comp continuous_subtype_val).subtype_mk _

def recenteredProductTransportHomeomorph (e : K ≃ (∀ i, Kf i)) (c : K)
    (he : Continuous e) (hei : Continuous e.symm) :
    letI := centeredSpanTransportTopology K c.1
    letI : ∀ i, TopologicalSpace (recenteredFactors e c i) := fun i =>
      equivTransportTopology (translateEquiv (Kf i) (e c i).1)
    centeredSet K c.1 ≃ₜ (∀ i, recenteredFactors e c i) := by
  let H := centeredEquivTransportHomeomorph K c.1
  letI := centeredSpanTransportTopology K c.1
  letI : ∀ i, TopologicalSpace (recenteredFactors e c i) := fun i =>
    equivTransportTopology (translateEquiv (Kf i) (e c i).1)
  refine { toEquiv := recenteredProductEquiv e c, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_pi
    intro i
    exact (equiv_self_continuous_transport (translateEquiv (Kf i) (e c i).1)).comp
      (((continuous_apply i).comp he).comp H.continuous_invFun)
  · apply H.continuous_toFun.comp
    apply hei.comp
    apply continuous_pi
    intro i
    exact (equiv_symm_continuous_transport (translateEquiv (Kf i) (e c i).1)).comp (continuous_apply i)

variable {κ : Type t} {G : κ → Type r} [∀ j, AddCommGroup (G j)] [∀ j, Module ℝ (G j)]
variable {Kg : ∀ j, Set (G j)} [∀ j, TopologicalSpace (Kg j)]

set_option linter.style.haveILetI false in
/-- The topological clause of Lemma 11.3.3 even for arbitrary factor
topologies: translated sets receive their transported topologies.
In topological vector spaces these are the ordinary subspace topologies. -/
theorem affineProductCommonRefinement_exact_topological
    (hK : Convex ℝ K) (hs : HasNoTranslationSymmetry K)
    (c : K) (e : K ≃ (∀ i, Kf i)) (f : K ≃ (∀ j, Kg j))
    (he : IsAffineProductOn hK e) (hf : IsAffineProductOn hK f)
    (h₁ : Continuous e) (h₁' : Continuous e.symm) (h₂ : Continuous f) (h₂' : Continuous f.symm) :
    letI := centeredSpanTransportTopology K c.1
    ∃ (P : ι → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1)
      (Q : κ → centeredAmbient K c.1 →ₗ[ℝ] centeredAmbient K c.1),
      (∀ i, Set.EqOn (P i) ((recenteredAffinePresentation hK e he c).coordinate i) (centeredSet K c.1)) ∧
      (∀ j, Set.EqOn (Q j) ((recenteredAffinePresentation hK f hf c).coordinate j) (centeredSet K c.1)) ∧
      (∀ i j, (P i).comp (Q j) = (Q j).comp (P i)) ∧
      ∃ E : K ≃ₜ RefinementFactors (centeredSet K c.1) P Q,
        ∀ (x : K) i j, (E x i j).1 = P i (Q j (centeredEquiv K c.1 x).1) := by
  letI := centeredSpanTransportTopology K c.1
  let E := recenteredProductTransportHomeomorph e c h₁ h₁'
  let F := recenteredProductTransportHomeomorph f c h₂ h₂'
  letI : ∀ i, TopologicalSpace (recenteredFactors e c i) := fun i =>
    equivTransportTopology (translateEquiv (Kf i) (e c i).1)
  letI : ∀ j, TopologicalSpace (recenteredFactors f c j) := fun j =>
    equivTransportTopology (translateEquiv (Kg j) (f c j).1)
  obtain ⟨P,Q,hP,hQ,hC,H,hH⟩ := affineProductCommonRefinement_homeomorph
    (recenteredAffinePresentation hK e he c) (recenteredAffinePresentation hK f hf c)
    (centeredSet_noTranslation _ hs) (centeredSet_span _ _)
    E.continuous_toFun E.continuous_invFun F.continuous_toFun F.continuous_invFun
  exact ⟨P,Q,hP,hQ,hC,(centeredEquivTransportHomeomorph K c.1).trans H,fun x i j => hH _ i j⟩

#print axioms affineProductCommonRefinement_exact_topological

end
end
end InvariantsAndUniversality.MeasureGeometry

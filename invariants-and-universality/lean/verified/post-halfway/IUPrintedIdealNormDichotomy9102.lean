import PrintedRawDyadicLotteryI844
import PrintedRawMissingFairSplit841
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Homeomorph.Lemmas
import IUMarkedSoleckiDichotomyStock
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import PrintedRawUltrafilterFlip845
import JPCube
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import IUMarkedSoleckiFinitePatternStock
import IUMarkedFreezeShaniStock

namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

/-- The literal closed test of one tail cost; there is no smoothness or
measurability assumption on the raw mass function. -/
def costTailLE (P : RawSubmeasure) (n : ℕ) (c : ℝ≥0∞) : Set Cantor :=
  {x | P.mass (support x ∩ Ici n) ≤ c}

theorem costPrefix_tail_isClosed (P : RawSubmeasure) (n m : ℕ) (c : ℝ≥0∞) :
    IsClosed {x : Cantor | P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let W := (Iio m : Set ℕ).pi (fun j => ({x j} : Set Bool))
  have hWO : IsOpen W := isOpen_set_pi (finite_Iio _) fun _ _=>isOpen_discrete _
  refine ⟨W,?_,hWO,fun j _=>mem_singleton _⟩
  intro z hz hBad
  apply hx
  have he : (support z ∩ Ici n) ∩ Iio m = (support x ∩ Ici n) ∩ Iio m := by
    ext j
    constructor
    · intro h
      exact ⟨⟨(mem_singleton_iff.mp (hz j h.2)).symm.trans h.1.1,h.1.2⟩,h.2⟩
    · intro h
      exact ⟨⟨(mem_singleton_iff.mp (hz j h.2)).trans h.1.1,h.1.2⟩,h.2⟩
  show P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c
  rw [←he]
  exact hBad

theorem costTailLE_isClosed (P : RawSubmeasure) (n : ℕ) (c : ℝ≥0∞) :
    IsClosed (costTailLE P n c) := by
  have he : costTailLE P n c =
      ⋂ m : ℕ,{x : Cantor | P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun _=>(P.mono inter_subset_left).trans hx
    · intro hx
      change P.mass (support x ∩ Ici n) ≤ c
      refine P.lower _ _ fun m=>?_
      have hm : x∈{z : Cantor | P.mass ((support z ∩ Ici n) ∩ Iio m) ≤ c} :=
        mem_iInter.mp hx m
      exact hm
  rw [he]
  exact isClosed_iInter fun m=>costPrefix_tail_isClosed P n m c


end
end InvariantsUniversality.MarkedFreeze.Submeasure

namespace InvariantsUniversality.StructuralCollision
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Compact maps send a norm-bounded weakly null sequence to a norm-null
sequence.  The adjoint turns the subsequence limit into zero exactly. -/
theorem compact_norm_null_of_inner_null (P : E →L[ℝ] F) (hP : IsCompactOperator P)
    (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hWeak : ∀ v : E,Tendsto (fun n => ⟪v,u n⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun n => P (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hf
  choose w hw hdist using hf
  have hwTop : Tendsto w atTop atTop := tendsto_atTop_mono hw tendsto_id
  have hK := hP.isCompact_closure_image_closedBall 1
  have hMem (n : ℕ) : P (u (w n)) ∈ closure (P '' Metric.closedBall 0 1) :=
    subset_closure (mem_image_of_mem P (by simpa only [Metric.mem_closedBall,dist_zero_right] using hu (w n)))
  obtain ⟨v,_,j,hj,hv⟩ := hK.tendsto_subseq hMem
  have hjTop : Tendsto j atTop atTop := hj.tendsto_atTop
  have hCont : Continuous (fun z : F => ⟪v,z⟫_ℝ) := continuous_const.inner continuous_id
  have hL : Tendsto (fun n => ⟪v,P (u (w (j n)))⟫_ℝ) atTop (𝓝 ⟪v,v⟫_ℝ) :=
    hCont.continuousAt.tendsto.comp hv
  have h0 : Tendsto (fun n => ⟪v,P (u (w (j n)))⟫_ℝ) atTop (𝓝 0) := by
    simp_rw [← P.adjoint_inner_left]
    exact (hWeak (P.adjoint v)).comp (hwTop.comp hjTop)
  have he : ⟪v,v⟫_ℝ = 0 := tendsto_nhds_unique hL h0
  have hv0 : v=0 := inner_self_eq_zero.mp he
  rw [hv0] at hv
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  exact (hdist (j N)).not_gt (hN N le_rfl)

end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def fstPull (π : Measure (X×Y)) :
    Lp ℝ 2 π.fst →L[ℝ] Lp ℝ 2 π :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2)
    Prod.fst (show MeasurePreserving Prod.fst π π.fst from ⟨measurable_fst,rfl⟩)).toContinuousLinearMap

def sndPull (π : Measure (X×Y)) :
    Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2)
    Prod.snd (show MeasurePreserving Prod.snd π π.snd from ⟨measurable_snd,rfl⟩)).toContinuousLinearMap

/-- The actual coupling operator is the adjoint first-coordinate pull
composed with the second-coordinate pull.  This definition does not
assume a Hilbert-space model or a compactly supported coupling. -/
def markovOp (π : Measure (X×Y)) :
    Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst :=
  (fstPull π).adjoint.comp (sndPull π)

end
end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section


theorem rawExh_of_subset_mask (P : RawSubmeasure) (A : Set ℕ) {B : Set ℕ}
    (hB : P.Exh B) (h : A⊆B) : P.Exh A := by
  intro ε hε
  obtain ⟨n,hn⟩ := hB ε hε
  exact ⟨n,(P.mono (inter_subset_inter_left _ h)).trans_lt hn⟩

theorem rawMass_biUnion_finset {I : Type*} (P : RawSubmeasure) (t : Finset I) (F : I→Set ℕ) :
    P.mass (⋃ i∈t,F i) ≤ ∑ i∈t,P.mass (F i) := by
  induction t using Finset.induction_on with
  | empty => simp [P.empty]
  | insert i t hi ih =>
    have e : (⋃ j∈insert i t,F j)=F i∪(⋃ j∈t,F j) := by
      ext x
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      constructor
      · rintro ⟨j,hj,hx⟩
        rcases hj with rfl|hj
        · exact Or.inl hx
        · exact Or.inr ⟨j,hj,hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨i,Or.inl rfl,hx⟩
        · exact ⟨j,Or.inr hj,hx⟩
    rw [e,Finset.sum_insert hi]
    exact (P.subadd _ _).trans (add_le_add le_rfl ih)

theorem rawExh_iUnion_of_dyadic_cost {P : RawSubmeasure} {A : ℕ→Set ℕ}
    (hA : ∀ k,P.Exh (A k))
    (hMass : ∀ k,P.mass (A k) ≤ ENNReal.ofReal (Solecki.dyadic (k+1))) :
    P.Exh (⋃ k,A k) := by
  intro ε hε
  have hhalf : 0<ε/2 := by positivity
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hhalf (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨m,hm⟩ := Solecki.rawExh_firstSets P A hA N (ε/2) hhalf
  let V : Set ℕ := ⋃ i : ℕ,A (i+N)
  have hV : P.mass V ≤ ENNReal.ofReal (Solecki.dyadic N) :=
    (Solecki.mass_iUnion P (fun i=>A (i+N))).trans
      ((ENNReal.tsum_le_tsum fun i=>hMass (i+N)).trans_eq (Solecki.dyadic_tsum_offset N))
  have hsubset : (⋃ k,A k)∩Ici m ⊆ (Solecki.firstSets A N∩Ici m)∪V := by
    rintro x ⟨hx,hxm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hlt : i<N
    · exact Or.inl ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hlt,hi⟩⟩,hxm⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i-N,by rwa [Nat.sub_add_cancel (Nat.le_of_not_gt hlt)]⟩)
  have hb : P.mass V < ENNReal.ofReal (ε/2) :=
    hV.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hhalf).mpr hN)
  have hh := ENNReal.add_lt_add hm hb
  rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves] at hh
  exact ⟨m,((P.mono hsubset).trans (P.subadd _ _)).trans_lt hh⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.Submeasure

open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal
noncomputable section

/-- The physical support section of a raw exhaustion ideal is Borel.
No assumption about the measurability of the submeasure is added. -/
theorem rawExhaustion_cantor_Borel (P : RawSubmeasure) :
    MeasurableSet {x : Cantor | P.Exh (support x)} := by
  have he : {x : Cantor | P.Exh (support x)} =
      ⋂ m : ℕ,⋃ n : ℕ, costTailLE P n (ENNReal.ofReal (Solecki.dyadic m)) := by
    ext x
    simp only [Set.mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro hx m
      obtain ⟨n,hn⟩ := hx (Solecki.dyadic m) (Solecki.dyadic_pos m)
      exact ⟨n,hn.le⟩
    · intro hx ε hε
      obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
      obtain ⟨n,hn⟩ := hx m
      exact ⟨n,hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hm)⟩
  rw [he]
  exact MeasurableSet.iInter fun m=>MeasurableSet.iUnion fun n=>
    (costTailLE_isClosed P n (ENNReal.ofReal (Solecki.dyadic m))).measurableSet

end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.rawExhaustion_cantor_Borel

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def sign (x : Bool) : ℝ := if x then -1 else 1

theorem sign_mul_self (b : Bool) : sign b * sign b=1 := by cases b <;> norm_num [sign]

def xor (x y : Cantor) : Cantor := fun i=>if x i then !y i else y i
def bit (i : ℕ) : Cantor := fun j=>decide (j=i)

def χ (F : Finset ℕ) : C(Cantor,ℝ) where
  toFun x := ∏ i∈F,sign (x i)
  continuous_toFun := continuous_finsetProd F fun i _=>
    (continuous_of_discreteTopology (f:=sign)).comp (continuous_apply i)

theorem χ_apply (F : Finset ℕ) (x : Cantor) : χ F x = ∏ i∈F,sign (x i) := rfl

theorem χ_empty : χ ∅ = 1 := by ext x; simp [χ_apply]

theorem χ_mult_xor (F : Finset ℕ) (x y : Cantor) : χ F (xor x y) = χ F x * χ F y := by
  simp only [χ_apply,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _=>?_ )
  change sign (if x i then !y i else y i)=sign (x i)*sign (y i)
  cases hx:x i <;> cases hy:y i <;> norm_num [sign]

theorem χ_mul_self (F : Finset ℕ) (x : Cantor) : χ F x * χ F x=1 := by
  simp [χ_apply,←Finset.prod_mul_distrib,sign_mul_self]

theorem χ_bit (F : Finset ℕ) (i : ℕ) : χ F (bit i) = if i∈F then -1 else 1 := by
  rw [χ_apply]
  by_cases hi : i∈F
  · rw [ite_eq_left hi,← Finset.mul_prod_erase F _ hi]
    have h : (∏ j∈F.erase i, sign (bit i j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [bit,sign,(Finset.mem_erase.mp hj).1]
    simp [bit,sign]
  · rw [ite_eq_right hi]
    apply Finset.prod_eq_one
    intro j hj
    have hj' : j≠i := fun h=>hi (h ▸ hj)
    simp [bit,sign,hj']

theorem χ_mul (F G : Finset ℕ) : χ F * χ G=χ ((F\G)∪(G\F)) := by
  have hF : (F\G) ∪ (F∩G)=F := by ext i; simp; tauto
  have hG : (G\F) ∪ (F∩G)=G := by ext i; simp; tauto
  have hd₁ : Disjoint (F\G) (F∩G) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h₂).2)
  have hd₂ : Disjoint (G\F) (F∩G) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h₂).1)
  have hd₃ : Disjoint (F\G) (G\F) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp h₂).1)
  ext x
  change χ F x * χ G x = χ ((F\G)∪(G\F)) x
  have eF : χ F x = χ (F\G) x * χ (F∩G) x := by
    calc
      χ F x = χ ((F\G)∪(F∩G)) x := congrArg (fun U=>χ U x) hF.symm
      _ = _ := by simp only [χ_apply,Finset.prod_union hd₁]
  have eG : χ G x = χ (G\F) x * χ (F∩G) x := by
    calc
      χ G x = χ ((G\F)∪(F∩G)) x := congrArg (fun U=>χ U x) hG.symm
      _ = _ := by simp only [χ_apply,Finset.prod_union hd₂]
  rw [eF,eG]
  calc
    _ = (χ (F\G) x * χ (G\F) x) * (χ (F∩G) x * χ (F∩G) x) := by ring
    _ = χ ((F\G)∪(G\F)) x := by
      rw [χ_mul_self,mul_one]
      simp only [χ_apply,Finset.prod_union hd₃]

def walshMonoid : Submonoid C(Cantor,ℝ) where
  carrier := range χ
  one_mem' := ⟨∅,χ_empty⟩
  mul_mem' := by
    rintro _ _ ⟨F,rfl⟩ ⟨G,rfl⟩
    exact ⟨_,(χ_mul F G).symm⟩

def walshAlgebra := Algebra.adjoin ℝ (range χ)

theorem walshAlgebra_toSubmodule :
    walshAlgebra.toSubmodule=Submodule.span ℝ (range χ) := by
  rw [walshAlgebra,Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid C(Cantor,ℝ)=>Submodule.span ℝ (S : Set C(Cantor,ℝ)))
    walshMonoid.closure_eq

theorem walshAlgebra_separates : walshAlgebra.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨(χ {i} : Cantor→ℝ),⟨χ {i},Algebra.subset_adjoin (mem_range_self _),rfl⟩,?_⟩
  simp only [χ_apply,Finset.prod_singleton]
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · norm_num [sign,hx,hy]
  · norm_num [sign,hx,hy]
  · exact (hi (hx.trans hy.symm)).elim

theorem walshSpan_dense : Dense (Submodule.span ℝ (range χ) : Set C(Cantor,ℝ)) := by
  rw [← walshAlgebra_toSubmodule]
  change Dense (walshAlgebra : Set C(Cantor,ℝ))
  rw [dense_iff_closure_eq]
  change (walshAlgebra.topologicalClosure : Set C(Cantor,ℝ))=univ
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ walshAlgebra_separates]
  rfl

abbrev HaarL2 := Lp ℝ 2 fairHaar

def χLp (F : Finset ℕ) : HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ (χ F)

theorem walshLpSpan_dense : Dense (Submodule.span ℝ (range χLp) : Set HaarL2) := by
  let L : C(Cantor,ℝ) →L[ℝ] HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ
  have hL : DenseRange L := ContinuousMap.toLp_denseRange ℝ fairHaar ℝ (by norm_num)
  apply hL.dense_of_mapsTo L.continuous walshSpan_dense
  have hMap : Submodule.map L.toLinearMap (Submodule.span ℝ (range χ)) =
      Submodule.span ℝ (range χLp) := by
    rw [Submodule.map_span, ←range_comp]
    rfl
  intro f hf
  rw [←hMap]
  exact ⟨f,hf,rfl⟩

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.walshLpSpan_dense

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

theorem xor_continuous (a : Cantor) : Continuous (xor a) :=
  continuous_pi fun i=>(continuous_of_discreteTopology (f:=fun b : Bool=>if a i then !b else b)).comp
    (continuous_apply i)

theorem integral_xor (a : Cantor) (f : C(Cantor,ℝ)) :
    (∫ x,f (xor a x) ∂fairHaar) = ∫ x,f x ∂fairHaar := by
  have he : fairHaar.map (xor a)=fairHaar := JPCube.fairHaar_translate a
  have hm : AEStronglyMeasurable (fun x=>f x) (fairHaar.map (xor a)) := by
    rw [he]
    exact f.continuous.aestronglyMeasurable
  have h := integral_map (xor_continuous a).measurable.aemeasurable hm
  rw [he] at h
  exact h.symm

theorem χLp_inner (F G : Finset ℕ) :
    ⟪χLp F,χLp G⟫_ℝ = (∫ x,(χ F x)*(χ G x) ∂fairHaar) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hF : (χLp F : Cantor→ℝ) =ᵐ[fairHaar] χ F := ContinuousMap.coeFn_toLp fairHaar (χ F)
  have hG : (χLp G : Cantor→ℝ) =ᵐ[fairHaar] χ G := ContinuousMap.coeFn_toLp fairHaar (χ G)
  filter_upwards [hF,hG] with x hx hy
  rw [hx,hy,Real.inner_apply]

theorem walsh_inner_eq_zero (F G : Finset ℕ) (hFG : F≠G) :
    (∫ x,(χ F x)*(χ G x) ∂fairHaar)=0 := by
  have hdiff : ∃ i : ℕ, (i∈F ∧ i∉G) ∨ (i∈G ∧ i∉F) := by
    by_contra! h
    apply hFG
    ext i
    specialize h i
    tauto
  obtain ⟨i,hi⟩ := hdiff
  let C : C(Cantor,ℝ) := χ F * χ G
  have hs (x : Cantor) : C (xor (bit i) x) = -(C x) := by
    change χ F (xor (bit i) x) * χ G (xor (bit i) x) = -(χ F x * χ G x)
    rw [χ_mult_xor,χ_mult_xor,χ_bit,χ_bit]
    rcases hi with h | h
    · rw [ite_eq_left h.1,ite_eq_right h.2]
      ring
    · rw [ite_eq_left h.1,ite_eq_right h.2]
      ring
  have he := integral_xor (bit i) C
  simp_rw [hs,integral_neg] at he
  change (∫ x,C x ∂fairHaar)=0
  linarith

theorem walsh_orthonormal : Orthonormal ℝ χLp := by
  rw [orthonormal_iff_ite]
  intro F G
  rw [χLp_inner]
  by_cases h : F=G
  · subst G
    simp [χ_mul_self]
  · rw [ite_eq_right h,walsh_inner_eq_zero F G h]

def masked (s w : Cantor) : Cantor := fun i=>if s i then w i else false

theorem mask_cont (s : Cantor) : Continuous (masked s) :=
  continuous_pi fun i=>(continuous_of_discreteTopology (f:=fun b : Bool=>if s i then b else false)).comp
    (continuous_apply i)

theorem masked_xor_bit (s w : Cantor) {i : ℕ} (hi : s i=true) :
    masked s (xor (bit i) w)=xor (bit i) (masked s w) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [masked,xor,bit,hi]
  · simp [masked,xor,bit,hj]

theorem integral_masked_walsh (s : Cantor) (F : Finset ℕ) :
    (∫ w,χ F (masked s w) ∂fairHaar) =
      if ∀ i∈F,s i=false then 1 else 0 := by
  by_cases h : ∀ i∈F,s i=false
  · rw [ite_eq_left h]
    have hOne (w : Cantor) : χ F (masked s w)=1 := by
      rw [χ_apply]
      exact Finset.prod_eq_one (fun i hi=>by simp [masked,sign,h i hi])
    simp [hOne]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hsi⟩ := h
    have hs : s i=true := by cases hz:s i <;> simp_all
    let C : C(Cantor,ℝ) := (χ F).comp ⟨masked s,mask_cont s⟩
    have hNeg (x : Cantor) : C (xor (bit i) x) = -(C x) := by
      change χ F (masked s (xor (bit i) x)) = -χ F (masked s x)
      rw [masked_xor_bit s x hs,χ_mult_xor,χ_bit,ite_eq_left hi]
      ring
    have he := integral_xor (bit i) C
    simp_rw [hNeg,integral_neg] at he
    change (∫ x,C x ∂fairHaar)=0
    linarith

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.walsh_orthonormal
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.integral_masked_walsh


namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace
open InnerProductSpace
open scoped Classical Topology BigOperators InnerProductSpace
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A useful finite-span diagonal estimate, without assuming a named
infinite-dimensional spectral theorem. -/
theorem diagonal_norm_le (e : I→H) (he : Orthonormal ℝ e)
    (hdense : Dense (Submodule.span ℝ (range e) : Set H))
    (T : H→L[ℝ]H) (D : I→ℝ) (hD : ∀ i,T (e i)=D i • e i)
    {δ : ℝ} (hδ : 0≤δ) (hbound : ∀ i,|D i|≤δ) : ‖T‖≤δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  let A : Set H := {x | ‖T x‖≤δ*‖x‖}
  have hA : IsClosed A := isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hspan : (Submodule.span ℝ (range e) : Set H) ⊆ A := by
    intro x hx
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    change (∑ i∈c.support,c i • e i)=x at hc
    let F := c.support
    have sqNorm (a : I→ℝ) :
        ‖∑ i∈F,a i • e i‖^2 = ∑ i∈F,(a i)^2 := by
      rw [← real_inner_self_eq_norm_sq,he.inner_sum]
      simp [pow_two]
    change ‖T x‖≤δ*‖x‖
    rw [←hc]
    have ht : T (∑ i∈F,c i • e i) = ∑ i∈F,(c i*D i) • e i := by
      simp only [map_sum,map_smul,hD,smul_smul]
    rw [ht]
    have hs : ‖∑ i∈F,(c i*D i) • e i‖^2 ≤ (δ*‖∑ i∈F,c i • e i‖)^2 := by
      rw [mul_pow,sqNorm,sqNorm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi : (D i)^2 ≤ δ^2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hbound i)
      rw [mul_pow,mul_comm (δ^2)]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    exact le_of_sq_le_sq hs (mul_nonneg hδ (norm_nonneg _))
  have hSub := closure_minimal hspan hA
  rw [hdense.closure_eq] at hSub
  exact fun x=>hSub (mem_univ x)

def partialDiagonal (e : I→H) (D : I→ℝ) (F : Finset I) : H→L[ℝ]H :=
  ∑ i∈F, D i • rankOne ℝ (e i) (e i)

theorem partialDiagonal_compact (e : I→H) (D : I→ℝ) (F : Finset I) :
    IsCompactOperator (partialDiagonal e D F) := by
  induction F using Finset.induction_on with
  | empty => simpa [partialDiagonal] using (isCompactOperator_zero : IsCompactOperator (0 : H→L[ℝ]H))
  | insert i F hi ih =>
    have hc : IsCompactOperator (rankOne ℝ (e i) (e i)) := by
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (e i))).comp_clm (innerSL ℝ (e i))
    rw [partialDiagonal,Finset.sum_insert hi]
    change IsCompactOperator (fun x=>D i • rankOne ℝ (e i) (e i) x + partialDiagonal e D F x)
    exact (hc.smul (D i)).add ih

theorem partialDiagonal_apply_basis (e : I→H) (he : Orthonormal ℝ e)
    (D : I→ℝ) (F : Finset I) (i : I) :
    partialDiagonal e D F (e i) = if i∈F then D i • e i else 0 := by
  simp only [partialDiagonal,sum_apply,smul_apply,
    rankOne_apply,orthonormal_iff_ite.mp he,ite_smul,one_smul,zero_smul]
  by_cases hi : i∈F
  · rw [ite_eq_left hi,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h=>False.elim (h hi)
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj=>by
      have hji : j≠i := fun h=>hi (h ▸ hj)
      simp [hji]

theorem compact_of_diagonal_small [CompleteSpace H] (e : I→H) (he : Orthonormal ℝ e)
    (hdense : Dense (Submodule.span ℝ (range e) : Set H))
    (T : H→L[ℝ]H) (D : I→ℝ) (hD : ∀ i,T (e i)=D i • e i)
    (hSmall : ∀ ε : ℝ,0<ε→∃ F : Finset I,∀ i∉F,|D i|≤ε) :
    IsCompactOperator T := by
  let S : Set (H→L[ℝ]H) := {A | IsCompactOperator A}
  have hC : IsClosed S := isClosed_setOfPred_isCompactOperator
  have hMem : T∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hHalf : 0<ε/2 := by positivity
    obtain ⟨F,hF⟩ := hSmall (ε/2) hHalf
    let C := partialDiagonal e D F
    let d (i : I) := if i∈F then 0 else D i
    have hDiag (i : I) : (T-C) (e i)=d i • e i := by
      change T (e i)-C (e i)=d i • e i
      rw [hD,partialDiagonal_apply_basis e he]
      by_cases hi : i∈F <;> simp [d,hi]
    have hB (i : I) : |d i|≤ε/2 := by
      by_cases hi : i∈F
      · simpa [d,hi] using hHalf.le
      · simpa [d,hi] using hF i hi
    refine ⟨C,partialDiagonal_compact e D F,?_⟩
    rw [dist_eq_norm]
    exact (diagonal_norm_le e he hdense (T-C) d hDiag hHalf.le hB).trans_lt (by linarith)
  rwa [hC.closure_eq] at hMem

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.diagonal_norm_le
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_of_diagonal_small

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem actual_pair_eval_continuous (i : ℕ) :
    Continuous (fun p : Cantor×Cantor => (p.1 i,p.2 i)) :=
  ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp continuous_fst).prodMk
    ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp continuous_snd)

theorem xor_joint_continuous : Continuous (fun p : Cantor×Cantor=>xor p.1 p.2) := by
  apply continuous_pi
  intro i
  let op (p : Bool×Bool) := if p.1 then !p.2 else p.2
  have hop : Continuous op := continuous_of_discreteTopology
  exact hop.comp (actual_pair_eval_continuous i)

theorem masked_joint_continuous : Continuous (fun p : Cantor×Cantor=>masked p.1 p.2) := by
  apply continuous_pi
  intro i
  let op (p : Bool×Bool) := if p.1 then p.2 else false
  have hop : Continuous op := continuous_of_discreteTopology
  exact hop.comp (actual_pair_eval_continuous i)

/-- Haar input and an independent physical difference sampled from ρ. -/
def convolutionPair (ρ : Measure Cantor) : Measure (Cantor×Cantor) :=
  (ρ.prod fairHaar).map (fun p=> (p.2,xor p.1 p.2))

theorem convolutionPair_measurable_map :
    Measurable (fun p : Cantor×Cantor=> (p.2,xor p.1 p.2)) :=
  measurable_snd.prodMk xor_joint_continuous.measurable

instance (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (convolutionPair ρ) :=
  by unfold convolutionPair; infer_instance

theorem convolutionPair_fst (ρ : Measure Cantor) [IsProbabilityMeasure ρ] :
    (convolutionPair ρ).fst = fairHaar := by
  unfold convolutionPair Measure.fst
  rw [Measure.map_map measurable_fst convolutionPair_measurable_map]
  change Measure.map Prod.snd (ρ.prod fairHaar) = fairHaar
  simp

theorem convolutionPair_snd (ρ : Measure Cantor) [IsProbabilityMeasure ρ] :
    (convolutionPair ρ).snd = fairHaar := by
  unfold convolutionPair Measure.snd
  rw [Measure.map_map measurable_snd convolutionPair_measurable_map]
  change Measure.map (fun p : Cantor×Cantor=>xor p.1 p.2) (ρ.prod fairHaar) = fairHaar
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply xor_joint_continuous.measurable hA,
      Measure.prod_apply (hA.preimage xor_joint_continuous.measurable)]
  have he (a : Cantor) :
      fairHaar (Prod.mk a ⁻¹' ((fun p : Cantor×Cantor=>xor p.1 p.2) ⁻¹' A)) = fairHaar A := by
    change fairHaar (xor a ⁻¹' A)=fairHaar A
    rw [← Measure.map_apply (xor_continuous a).measurable hA]
    exact congrArg (fun μ : Measure Cantor=>μ A) (JPCube.fairHaar_translate a)
  simp_rw [he,lintegral_const,measure_univ,mul_one]

/-- The independent fair increments on the selected physical coordinates. -/
def maskedDifferenceLaw (ρ : Measure Cantor) : Measure Cantor :=
  (ρ.prod fairHaar).map (fun p=>masked p.1 p.2)

instance (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (maskedDifferenceLaw ρ) :=
  by unfold maskedDifferenceLaw; infer_instance

theorem support_masked_subset (s w : Cantor) : support (masked s w) ⊆ support s := by
  intro i hi
  change masked s w i=true at hi
  change s i=true
  cases h : s i <;> simp_all [masked]

theorem difference_xor_support (x a : Cantor) :
    {i | x i ≠ xor a x i} = support a := by
  ext i
  change (x i ≠ if a i then !x i else x i) ↔ a i=true
  cases ha : a i <;> cases hx : x i <;> simp_all

theorem convolutionPair_diff_ae (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    {Q : Set Cantor} (hQ : MeasurableSet Q) (hq : ∀ᵐ a ∂ρ,a∈Q) :
    ∀ᵐ p ∂convolutionPair ρ, (fun i=>decide (p.1 i≠p.2 i))∈Q := by
  have hc : Continuous (fun p : Cantor×Cantor=> fun i=>decide (p.1 i≠p.2 i)) := by
    apply continuous_pi
    intro i
    let op (z : Bool×Bool) : Bool := decide (z.1 ≠ z.2)
    exact (continuous_of_discreteTopology : Continuous op).comp (actual_pair_eval_continuous i)
  have hA := hQ.preimage hc.measurable
  apply (ae_map_iff convolutionPair_measurable_map.aemeasurable hA).mpr
  have hfst : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) (ρ.prod fairHaar) ρ :=
    ⟨measurable_fst,by simp⟩
  filter_upwards [hfst.quasiMeasurePreserving.ae hq] with p hp
  have hRead : (fun i=>decide (p.2 i≠xor p.1 p.2 i))=p.1 := by
    funext i
    cases ha : p.1 i <;> cases hx : p.2 i <;> simp [xor,ha,hx]
  exact hRead.symm ▸ hp

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_fst
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_snd
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_diff_ae

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def markovWith (π : Measure (Cantor×Cantor)) (μ ν : Measure Cantor)
    (hf : π.fst=μ) (hs : π.snd=ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2) Prod.fst
    (show MeasurePreserving Prod.fst π μ from ⟨measurable_fst,hf⟩)).toContinuousLinearMap).adjoint.comp
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2) Prod.snd
    (show MeasurePreserving Prod.snd π ν from ⟨measurable_snd,hs⟩)).toContinuousLinearMap

theorem markovWith_compact_iff (π : Measure (Cantor×Cantor)) (μ ν : Measure Cantor)
    (hf : π.fst=μ) (hs : π.snd=ν) :
    IsCompactOperator (markovWith π μ ν hf hs) ↔
      IsCompactOperator (InvariantsUniversality.StructuralCollision.markovOp π) := by
  subst μ
  subst ν
  rfl

def convolutionMarkov (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : HaarL2→L[ℝ]HaarL2 :=
  markovWith (convolutionPair ρ) fairHaar fairHaar (convolutionPair_fst ρ) (convolutionPair_snd ρ)

def l2Lift (f : C(Cantor,ℝ)) : HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ f

theorem markovWith_inner (π : Measure (Cantor×Cantor))
    (hf0 : π.fst=fairHaar) (hs0 : π.snd=fairHaar)
    (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,markovWith π fairHaar fairHaar hf0 hs0 (l2Lift f)⟫_ℝ =
      ∫ p,g p.1 * f p.2 ∂π := by
  have hf : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) π fairHaar :=
    ⟨measurable_fst,hf0⟩
  have hs : MeasurePreserving (Prod.snd : Cantor×Cantor→Cantor) π fairHaar :=
    ⟨measurable_snd,hs0⟩
  unfold markovWith
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  change ⟪Lp.compMeasurePreserving Prod.fst hf (l2Lift g),
    Lp.compMeasurePreserving Prod.snd hs (l2Lift f)⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hg₂ : (l2Lift g : Cantor→ℝ) =ᵐ[fairHaar] g :=
    ContinuousMap.coeFn_toLp fairHaar g
  have hf₂ : (l2Lift f : Cantor→ℝ) =ᵐ[fairHaar] f :=
    ContinuousMap.coeFn_toLp fairHaar f
  filter_upwards [Lp.coeFn_compMeasurePreserving (l2Lift g) hf,
      Lp.coeFn_compMeasurePreserving (l2Lift f) hs,hf.quasiMeasurePreserving.ae hg₂,hs.quasiMeasurePreserving.ae hf₂] with p h1 h2 h3 h4
  rw [h1,h2,Real.inner_apply]
  change l2Lift g p.1 * l2Lift f p.2 = _
  rw [h3,h4]

theorem convolutionMarkov_inner (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,convolutionMarkov ρ (l2Lift f)⟫_ℝ =
      ∫ p,g p.1 * f p.2 ∂convolutionPair ρ :=
  markovWith_inner (convolutionPair ρ) (convolutionPair_fst ρ) (convolutionPair_snd ρ) f g

theorem lift_inner (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,l2Lift f⟫_ℝ = ∫ x,g x*f x ∂fairHaar := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hG : (l2Lift g : Cantor→ℝ) =ᵐ[fairHaar] g := ContinuousMap.coeFn_toLp fairHaar g
  have hF : (l2Lift f : Cantor→ℝ) =ᵐ[fairHaar] f := ContinuousMap.coeFn_toLp fairHaar f
  filter_upwards [hG,hF] with x hg hf
  rw [hg,hf,Real.inner_apply]

theorem convolutionMarkov_walsh (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (F : Finset ℕ) :
    convolutionMarkov ρ (χLp F) = (∫ z,χ F z ∂ρ) • χLp F := by
  let D := convolutionMarkov ρ (χLp F) - (∫ z,χ F z ∂ρ) • χLp F
  have hLift (g : C(Cantor,ℝ)) : ⟪l2Lift g,D⟫_ℝ=0 := by
    have hf : Continuous (fun p : Cantor×Cantor=>g p.1 * χ F p.2) :=
      (g.continuous.comp continuous_fst).mul ((χ F).continuous.comp continuous_snd)
    have hi : Integrable (fun p : Cantor×Cantor=>g p.2 * χ F (xor p.1 p.2)) (ρ.prod fairHaar) :=
      (hf.comp (continuous_snd.prodMk xor_joint_continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ⟪l2Lift g,convolutionMarkov ρ (l2Lift (χ F)) -
      (∫ z,χ F z ∂ρ) • l2Lift (χ F)⟫_ℝ = 0
    rw [inner_sub_right,inner_smul_right,convolutionMarkov_inner,lift_inner]
    have hm := integral_map (μ:=ρ.prod fairHaar) convolutionPair_measurable_map.aemeasurable
      (hf.aestronglyMeasurable (μ:=convolutionPair ρ))
    change (∫ p,g p.1* χ F p.2 ∂convolutionPair ρ)=
      ∫ p,g p.2* χ F (xor p.1 p.2) ∂ρ.prod fairHaar at hm
    rw [hm,integral_prod _ hi]
    have he (a x : Cantor) :
        g x * χ F (xor a x) = χ F a * (g x * χ F x) := by rw [χ_mult_xor]; ring
    simp only [he,integral_const_mul,integral_mul_const,sub_self]
  let C : Set HaarL2 := {x | ⟪x,D⟫_ℝ = 0}
  have hC : IsClosed C := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hC' : range l2Lift ⊆ C := range_subset_iff.mpr hLift
  have hd : DenseRange l2Lift := ContinuousMap.toLp_denseRange ℝ fairHaar ℝ (by norm_num)
  have hT := closure_minimal hC' hC
  rw [hd.closure_range] at hT
  have hInner : ⟪D,D⟫_ℝ=0 := hT (mem_univ D)
  have hZ : D=0 := inner_self_eq_zero.mp hInner
  exact sub_eq_zero.mp hZ

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.markovWith_compact_iff
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionMarkov_walsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

structure HaarSelfCoupling where
  law : Measure (Cantor×Cantor)
  fst : law.fst=fairHaar
  snd : law.snd=fairHaar

instance (C : HaarSelfCoupling) : IsProbabilityMeasure C.law :=
  ⟨by rw [←Measure.fst_univ,C.fst,measure_univ]⟩

def HaarSelfCoupling.markov (C : HaarSelfCoupling) : HaarL2→L[ℝ]HaarL2 :=
  markovWith C.law fairHaar fairHaar C.fst C.snd

def differenceTape (p : Cantor×Cantor) : Cantor := fun i=>decide (p.1 i≠p.2 i)

theorem differenceTape_continuous : Continuous differenceTape := by
  apply continuous_pi
  intro i
  let op (z : Bool×Bool) : Bool := decide (z.1≠z.2)
  exact (continuous_of_discreteTopology : Continuous op).comp (actual_pair_eval_continuous i)

def HaarSelfCoupling.differenceLaw (C : HaarSelfCoupling) : Measure Cantor :=
  C.law.map differenceTape

instance (C : HaarSelfCoupling) : IsProbabilityMeasure C.differenceLaw :=
  by unfold HaarSelfCoupling.differenceLaw; infer_instance

def HaarSelfCoupling.carried (C : HaarSelfCoupling) (P : RawSubmeasure) : Prop :=
  ∀ᵐ p ∂C.law,P.Exh (support (differenceTape p))

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Submeasure (rawExhaustion_cantor_Borel)
open IdealChoice (rawExh_of_subset_mask)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def avoids (F : Finset ℕ) : Set Cantor := {s | ∀ i∈F,s i=false}

theorem avoids_measurable (F : Finset ℕ) : MeasurableSet (avoids F) := by
  have e : avoids F = ⋂ i : ℕ,⋂ (_ : i∈F),{s : Cantor | s i=false} := by
    ext s
    simp [avoids]
  rw [e]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem maskedDifference_walsh (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (F : Finset ℕ) : ∫ w,χ F w ∂maskedDifferenceLaw ρ = ρ.real (avoids F) := by
  have hm : AEStronglyMeasurable ((χ F) : Cantor→ℝ) (maskedDifferenceLaw ρ) :=
    (χ F).continuous.aestronglyMeasurable
  have hi : Integrable (fun p : Cantor×Cantor=>χ F (masked p.1 p.2)) (ρ.prod fairHaar) :=
    ((χ F).continuous.comp masked_joint_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold maskedDifferenceLaw
  rw [integral_map masked_joint_continuous.measurable.aemeasurable hm,integral_prod _ hi]
  simp only [integral_masked_walsh]
  have he (x : Cantor) :
      (if ∀ i∈F,x i=false then (1:ℝ) else 0) = (avoids F).indicator (fun _=>1) x := by
    by_cases hx : x∈avoids F
    · have hh : ∀ i∈F,x i=false := hx
      rw [ite_eq_left hh,Set.indicator_of_mem hx]
    · have hh : ¬∀ i∈F,x i=false := hx
      rw [ite_eq_right hh,Set.indicator_of_notMem hx]
  simp_rw [he]
  rw [integral_indicator (avoids_measurable F)]
  simp [measureReal_def]

theorem maskedDifference_carried {P : RawSubmeasure} (ρ : Measure Cantor)
    [IsProbabilityMeasure ρ] (h : ∀ᵐ s ∂ρ,P.Exh (support s)) :
    ∀ᵐ w ∂maskedDifferenceLaw ρ,P.Exh (support w) := by
  apply (ae_map_iff masked_joint_continuous.measurable.aemeasurable
    (rawExhaustion_cantor_Borel P)).mpr
  have hF : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) (ρ.prod fairHaar) ρ :=
    measurePreserving_fst
  filter_upwards [hF.quasiMeasurePreserving.ae h] with p hp
  exact rawExh_of_subset_mask P _ hp (support_masked_subset p.1 p.2)

/-- Exact compactness from actual tail omission, via a finite Fourier cutoff. -/
theorem compact_resampling_of_vanishing_omission (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Tendsto (fun n : ℕ=>ρ.real {s : Cantor | s n=false}) atTop (𝓝 0)) :
    IsCompactOperator (convolutionMarkov (maskedDifferenceLaw ρ)) := by
  apply compact_of_diagonal_small χLp walsh_orthonormal walshLpSpan_dense _
    (fun F=>∫ w,χ F w ∂maskedDifferenceLaw ρ) (convolutionMarkov_walsh _)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hε)
  refine ⟨(Finset.range N).powerset,fun F hF=>?_⟩
  have he : ∃ i : ℕ, i ∈ F ∧ N ≤ i := by
    by_contra h'
    exact hF (Finset.mem_powerset.mpr
      (fun i hi=>Finset.mem_range.mpr (lt_of_not_ge (fun hn=>h' ⟨i,hi,hn⟩))))
  obtain ⟨i,hi,hiN⟩ := he
  rw [maskedDifference_walsh,abs_of_nonneg
    (show 0≤ρ.real (avoids F) from ENNReal.toReal_nonneg)]
  exact ((measureReal_mono (show avoids F ⊆ {s : Cantor | s i=false} from fun _ hz=>hz i hi)).trans_lt
    (hN i hiN)).le

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_resampling_of_vanishing_omission

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def resamplingCoupling (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : HaarSelfCoupling :=
  ⟨convolutionPair (maskedDifferenceLaw ρ),convolutionPair_fst _,convolutionPair_snd _⟩

theorem resamplingCoupling_carried {P : RawSubmeasure} (ρ : Measure Cantor)
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ s ∂ρ,P.Exh (support s)) :
    (resamplingCoupling ρ).carried P := by
  have h := convolutionPair_diff_ae (maskedDifferenceLaw ρ) (rawExhaustion_cantor_Borel P)
    (maskedDifference_carried ρ hρ)
  exact h

theorem resamplingCoupling_compact (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Tendsto (fun n : ℕ=>ρ.real {s : Cantor | s n=false}) atTop (𝓝 0)) :
    IsCompactOperator (resamplingCoupling ρ).markov :=
  compact_resampling_of_vanishing_omission ρ h


end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.resamplingCoupling_carried
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.resamplingCoupling_compact


namespace InvariantsUniversality.MarkedFreeze.Submeasure

open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal
noncomputable section

theorem support_rawXor_tail {a x : Cantor} {n : ℕ} (h : ∀ i≥n,a i=false) :
    support (rawXor a x)∩Ici n=support x ∩Ici n := by
  ext i
  constructor
  · intro hi
    exact ⟨by simpa [support,rawXor,h i hi.2] using hi.1,hi.2⟩
  · intro hi
    exact ⟨by simpa [support,rawXor,h i hi.2] using hi.1,hi.2⟩

theorem rawExh_support_finite_flip (P : RawSubmeasure) (a x : Cantor)
    (ha : ∃ n : ℕ,∀ i≥n,a i=false) :
    P.Exh (support (rawXor a x)) ↔ P.Exh (support x) := by
  obtain ⟨n₀,h₀⟩ := ha
  have he (n : ℕ) :
      support (rawXor a x)∩Ici (max n n₀)=support x∩Ici (max n n₀) :=
    support_rawXor_tail (fun i hi=>h₀ i ((le_max_right _ _).trans hi))
  constructor
  · intro hc ε hε
    obtain ⟨n,hn⟩ := hc ε hε
    refine ⟨max n n₀,?_⟩
    rw [←he]
    exact (P.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_left _ _)))).trans_lt hn
  · intro hc ε hε
    obtain ⟨n,hn⟩ := hc ε hε
    refine ⟨max n n₀,?_⟩
    rw [he]
    exact (P.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_left _ _)))).trans_lt hn

/-- Haar-nullity uses the actual finite-flip zero-one law and the
fact that one ideal cannot contain both a set and its complement. -/
theorem rawExhaustion_cantor_Haar_null (P : RawSubmeasure) (hp : ¬P.Exh univ) :
    fairHaar {x : Cantor | P.Exh (support x)} = 0 := by
  let A : Set Cantor := {x | P.Exh (support x)}
  have mA : MeasurableSet A := rawExhaustion_cantor_Borel P
  have hInv (a : Cantor) (ha : ∃ n : ℕ,∀ i≥n,a i=false) : rawXor a ⁻¹' A=A := by
    ext x
    exact rawExh_support_finite_flip P a x ha
  rcases InvariantsUniversality.Chapter8.UltrafilterRepresentation.finite_flip_zero_one A mA.nullMeasurableSet hInv with h0 | h1
  · exact h0
  let a : Cantor := fun _=>true
  have hA : ∀ᵐ x ∂fairHaar, x ∈ A :=
    (ae_iff_measure_eq mA.nullMeasurableSet).mpr (by
      change fairHaar A = fairHaar univ
      rw [measure_univ]
      exact h1)
  have hT : MeasurePreserving (rawXor a) fairHaar fairHaar :=
    ⟨(rawXor_translate_cont a).measurable, JPCube.fairHaar_translate a⟩
  obtain ⟨x,hx,hy⟩ := (hA.and (hT.quasiMeasurePreserving.ae hA)).exists
  apply (hp ?_).elim
  have hUnion : support x ∪ support (rawXor a x) = (univ : Set ℕ) := by
    ext i
    cases hx' : x i <;> simp [a,support,rawXor,hx']
  rw [←hUnion]
  exact Solecki.rawExh_union P hx hy

end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.rawExhaustion_cantor_Haar_null


namespace InvariantsUniversality.MarkedFreeze.HaarWalsh

open Set Function Filter Topology
open scoped Classical Topology InnerProductSpace
noncomputable section

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v}

omit [CompleteSpace H] in
theorem orthonormal_real_inner_tendsto_zero {e : ℕ→H} (he : Orthonormal ℝ e)
    (v : H) : Tendsto (fun n=>⟪v,e n⟫_ℝ) atTop (𝓝 0) := by
  have h := (he.inner_products_summable (x:=v)).tendsto_atTop_zero
  have ha := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have ht : Tendsto (fun n=>‖⟪e n,v⟫_ℝ‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ha
  have hn : Tendsto (fun n=>‖⟪v,e n⟫_ℝ‖) atTop (𝓝 0) := by
    simpa only [real_inner_comm v] using ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

theorem compact_on_orthonormal_tendsto_zero (T : H→L[ℝ]H) (hT : IsCompactOperator T)
    {e : ℕ→H} (he : Orthonormal ℝ e) :
    Tendsto (fun n=>T (e n)) atTop (𝓝 0) :=
  StructuralCollision.compact_norm_null_of_inner_null T hT e
    (fun n=>(he.norm_eq_one n).le) (orthonormal_real_inner_tendsto_zero he)

/-- A compact self-operator's diagonal vanishes along the cofinite
filter of an arbitrary indexed orthonormal family. -/
theorem compact_orthonormal_diagonal_finite (T : H→L[ℝ]H) (hT : IsCompactOperator T)
    {e : I→H} (he : Orthonormal ℝ e) {ε : ℝ} (hε : 0<ε) :
    {i | ε≤|⟪e i,T (e i)⟫_ℝ|}.Finite := by
  by_contra hi
  let A := {i | ε≤|⟪e i,T (e i)⟫_ℝ|}
  let : Infinite A := (show A.Infinite from hi).to_subtype
  let f := (Infinite.natEmbedding A).trans (Function.Embedding.subtype A)
  have hf : Orthonormal ℝ (e ∘ f) := he.comp f f.injective
  have ht := compact_on_orthonormal_tendsto_zero T hT hf
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  have hsmall := hN N le_rfl
  rw [dist_zero_right] at hsmall
  have hd : |⟪e (f N),T (e (f N))⟫_ℝ| ≤ ‖T (e (f N))‖ := by
    rw [←Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans_eq
      (by rw [he.norm_eq_one,one_mul])
  exact (not_lt_of_ge (show ε≤|⟪e (f N),T (e (f N))⟫_ℝ| from
    (Infinite.natEmbedding A N).property)) (hd.trans_lt hsmall)

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_orthonormal_diagonal_finite

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def compactErrors (T : H→L[ℝ]H) : Set ℝ :=
  {d | ∃ K : H→L[ℝ]H,IsCompactOperator K ∧ d=‖T-K‖}

def essentialNorm (T : H→L[ℝ]H) : ℝ := sInf (compactErrors T)

omit [CompleteSpace H] in
theorem essentialNorm_lt_iff (T : H→L[ℝ]H) (r : ℝ) :
    essentialNorm T < r ↔ ∃ K : H→L[ℝ]H,IsCompactOperator K ∧ ‖T-K‖<r := by
  have nb : (compactErrors T).Nonempty := ⟨‖T-0‖,0,isCompactOperator_zero,rfl⟩
  have lb : BddBelow (compactErrors T) := ⟨0,fun d ⟨_,_,h⟩=>h.symm ▸ norm_nonneg _⟩
  change sInf (compactErrors T)<r ↔ _
  rw [csInf_lt_iff lb nb]
  constructor
  · rintro ⟨d,⟨K,hK,rfl⟩,hd⟩
    exact ⟨K,hK,hd⟩
  · rintro ⟨K,hK,hn⟩
    exact ⟨_,⟨K,hK,rfl⟩,hn⟩

omit [CompleteSpace H] in
theorem essentialNorm_lt_one_of_compact (T : H→L[ℝ]H) (hT : IsCompactOperator T) :
    essentialNorm T < 1 :=
  (essentialNorm_lt_iff T 1).mpr ⟨T,hT,by rw [sub_self,norm_zero]; norm_num⟩

theorem essentialNorm_lt_one_late_diagonal (T : H→L[ℝ]H)
    (hT : essentialNorm T<1) (e : ℕ→H) (he : Orthonormal ℝ e) :
    ∃ η : ℝ,0<η ∧ ∀ᶠ n in atTop, |⟪e n,T (e n)⟫_ℝ| ≤ 1-η := by
  obtain ⟨K,hK,hTK⟩ := (essentialNorm_lt_iff T 1).mp hT
  let δ := (1-‖T-K‖)/2
  have hd : 0<δ := by dsimp [δ]; linarith
  have hKsmall : Tendsto (fun n=>‖K (e n)‖) atTop (𝓝 0) :=
    by simpa only [norm_zero] using (compact_on_orthonormal_tendsto_zero K hK he).norm
  refine ⟨δ,hd,?_⟩
  filter_upwards [hKsmall.eventually_lt_const hd] with n hn
  have hv : ‖e n‖=1 := he.norm_eq_one n
  have hsplit : T (e n)=(T-K) (e n)+K (e n) := by
    simp only [sub_apply,sub_add_cancel]
  have hbound : ‖T (e n)‖ ≤ ‖T-K‖+‖K (e n)‖ := by
    calc
      _ ≤ ‖(T-K) (e n)‖+‖K (e n)‖ := by rw [hsplit]; apply norm_add_le
      _ ≤ _ := by simpa [hv] using add_le_add ((T-K).le_opNorm (e n)) (show ‖K (e n)‖≤‖K (e n)‖ from le_rfl)
  have hI : |⟪e n,T (e n)⟫_ℝ| ≤ ‖T (e n)‖ := by
    simpa [Real.norm_eq_abs,hv] using norm_inner_le_norm (𝕜:=ℝ) (e n) (T (e n))
  exact hI.trans (hbound.trans (by dsimp [δ] at *; linarith))

theorem HaarSelfCoupling.diagonal_walsh (C : HaarSelfCoupling) (F : Finset ℕ) :
    ⟪χLp F,C.markov (χLp F)⟫_ℝ = ∫ a,χ F a ∂C.differenceLaw := by
  change ⟪l2Lift (χ F),markovWith C.law fairHaar fairHaar C.fst C.snd (l2Lift (χ F))⟫_ℝ=_
  rw [markovWith_inner,HaarSelfCoupling.differenceLaw,
    integral_map differenceTape_continuous.measurable.aemeasurable (χ F).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  have h : differenceTape p=xor p.1 p.2 := by
    funext i
    change decide (p.1 i≠p.2 i)=(if p.1 i then !p.2 i else p.2 i)
    cases a:p.1 i <;> cases b:p.2 i <;> simp_all
  change χ F p.1 * χ F p.2 = χ F (differenceTape p)
  rw [h,χ_mult_xor]

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.essentialNorm_lt_one_late_diagonal
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.HaarSelfCoupling.diagonal_walsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def coordinateTrue (i : ℕ) : Set Cantor := (fun a : Cantor=>a i) ⁻¹' {true}

theorem coordinateTrue_measurable (i : ℕ) : MeasurableSet (coordinateTrue i) :=
  (measurableSet_singleton _).preimage (measurable_pi_apply i)

theorem singleton_character_probability (ρ : Measure Cantor) [IsProbabilityMeasure ρ] (i : ℕ) :
    (∫ a,χ {i} a ∂ρ) = 1-2*ρ.real (coordinateTrue i) := by
  let f : Cantor→ℝ := (coordinateTrue i).indicator (fun _=>1)
  have hf : Integrable f ρ := (integrable_const (1:ℝ)).indicator (coordinateTrue_measurable i)
  have he (a : Cantor) : χ {i} a = 1-2*f a := by
    rw [χ_apply,Finset.prod_singleton]
    cases hi : a i <;> norm_num [sign,f,coordinateTrue,hi]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hf.const_mul _),integral_const_mul,integral_const]
  unfold f
  rw [integral_indicator (coordinateTrue_measurable i)]
  simp [measureReal_def]

theorem HaarSelfCoupling.essentialNorm_late_difference_positive (C : HaarSelfCoupling)
    (hC : essentialNorm C.markov<1) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ i in atTop, δ≤C.differenceLaw.real (coordinateTrue i) := by
  let v (i : ℕ) : HaarL2 := χLp {i}
  have hi : Injective (fun i : ℕ=>({i} : Finset ℕ)) := fun i j e=>
    Finset.singleton_injective e
  have hv : Orthonormal ℝ v := walsh_orthonormal.comp _ hi
  obtain ⟨η,hη,hLate⟩ := essentialNorm_lt_one_late_diagonal C.markov hC v hv
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [hLate] with i hi'
  dsimp [v] at hi'
  rw [C.diagonal_walsh,singleton_character_probability] at hi'
  linarith [le_abs_self (1-2*C.differenceLaw.real (coordinateTrue i))]

theorem HaarSelfCoupling.difference_carried (C : HaarSelfCoupling) {P : RawSubmeasure}
    (h : C.carried P) : ∀ᵐ a ∂C.differenceLaw,P.Exh (support a) :=
  (ae_map_iff differenceTape_continuous.measurable.aemeasurable
    (Submeasure.rawExhaustion_cantor_Borel P)).mpr h

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.HaarSelfCoupling.essentialNorm_late_difference_positive

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

/-- The actual carrier of Solecki's ideal in the printed statement. -/
structure HalfClopen where
  carrier : Set Cantor
  clopen : IsClopen carrier
  mass : fairHaar carrier = 1/2

/-- Finite actual points meeting every chosen half-measure clopen. -/
def soleckiSmall (A : Set HalfClopen) : Prop :=
  ∃ t : Finset Cantor,∀ U∈A,∃ x∈t,x∈U.carrier

/-- One literal Katětov map; the condition is on every small family
of half-measure clopens, not just a countable collection of tests. -/
def katetov (small : Set ℕ→Prop) : Prop :=
  ∃ b : ℕ→HalfClopen,∀ A : Set HalfClopen,soleckiSmall A→small (b ⁻¹' A)

def generatorTape (b : ℕ→HalfClopen) (x : Cantor) : Cantor :=
  fun i=>decide (x∈(b i).carrier)

theorem generatorTape_support (b : ℕ→HalfClopen) (x : Cantor) :
    support (generatorTape b x)=b ⁻¹' {U : HalfClopen | x∈U.carrier} := by
  ext i
  simp [support,generatorTape]

theorem generatorTape_continuous (b : ℕ→HalfClopen) : Continuous (generatorTape b) := by
  apply continuous_pi
  intro i
  apply (continuous_bool_rng true).mpr
  have e : (fun x=>generatorTape b x i) ⁻¹' ({true} : Set Bool)=(b i).carrier := by
    ext x
    simp [generatorTape]
  rw [e]
  exact (b i).clopen

theorem generatorTape_coordinate_mass (b : ℕ→HalfClopen) (i : ℕ) :
    fairHaar {x | generatorTape b x i=true} = (1/2:ℝ≥0∞) := by
  have e : {x | generatorTape b x i=true}=(b i).carrier := by
    ext x
    simp [generatorTape]
  rw [e]
  exact (b i).mass

theorem generatorTape_exhausted {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (hb : ∀ A : Set HalfClopen,soleckiSmall A→P.Exh (b ⁻¹' A)) (x : Cantor) :
    P.Exh (support (generatorTape b x)) := by
  rw [generatorTape_support]
  apply hb
  refine ⟨{x},fun U hU=>⟨x,Finset.mem_singleton.mpr rfl,?_⟩⟩
  exact hU

theorem rawExh_mono (P : RawSubmeasure) (A : Set ℕ) {B : Set ℕ}
    (hB : P.Exh B) (hA : A⊆B) : P.Exh A :=
  rawExh_of_subset_mask P A hB hA

theorem rawExh_biUnion_finset {I : Type*} (P : RawSubmeasure) (t : Finset I)
    (F : I→Set ℕ) (hF : ∀ i∈t,P.Exh (F i)) : P.Exh (⋃ i∈t,F i) := by
  induction t using Finset.induction_on with
  | empty =>
    have h : P.Exh (∅ : Set ℕ) :=
      (Submeasure.regularize_preserves_exh P _).mp
        ((Submeasure.regularize P).exh_finite (Set.finite_empty : (∅ : Set ℕ).Finite))
    simpa using h
  | insert i t hi ih =>
    have e : (⋃ j∈insert i t,F j)=F i∪(⋃ j∈t,F j) := by
      ext x
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      constructor
      · rintro ⟨j,hj,hx⟩
        rcases hj with rfl|hj
        · exact Or.inl hx
        · exact Or.inr ⟨j,hj,hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨i,Or.inl rfl,hx⟩
        · exact ⟨j,Or.inr hj,hx⟩
    rw [e]
    exact Solecki.rawExh_union P (hF i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj)))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.generatorTape_exhausted
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.generatorTape_coordinate_mass


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure costTailLE costTailLE_isClosed)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def normMaskBudget (k : ℕ) : ℝ := Solecki.dyadic (k+1)/(k+1:ℝ)

theorem normMaskBudget_pos (k : ℕ) : 0<normMaskBudget k :=
  div_pos (Solecki.dyadic_pos _) (by positivity)

def goodGeneratorTail (P : RawSubmeasure) (b : ℕ→HalfClopen) (k N : ℕ) : Set Cantor :=
  generatorTape b ⁻¹' costTailLE P N (ENNReal.ofReal (normMaskBudget k))

theorem goodGeneratorTail_borel (P : RawSubmeasure) (b : ℕ→HalfClopen) (k N : ℕ) :
    MeasurableSet (goodGeneratorTail P b k N) :=
  (costTailLE_isClosed P N _).measurableSet.preimage (generatorTape_continuous b).measurable

theorem goodGeneratorTail_mono (P : RawSubmeasure) (b : ℕ→HalfClopen) (k : ℕ) :
    Monotone (goodGeneratorTail P b k) := by
  intro N M h x hx
  exact (P.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr h))).trans hx

private theorem normOfRealSevenEighths :
    ENNReal.ofReal ((7 : ℝ) / 8) = (7 / 8 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat 7,
    ENNReal.ofReal_ofNat 8]

private theorem normOfRealOneEighth :
    ENNReal.ofReal ((1 : ℝ) / 8) = (1 / 8 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat 8]

private theorem normOfRealOneHalf :
    ENNReal.ofReal ((1 : ℝ) / 2) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat 2]

private theorem normOfRealFiveEighths :
    ENNReal.ofReal ((5 : ℝ) / 8) = (5 / 8 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat 5,
    ENNReal.ofReal_ofNat 8]

private theorem normSevenEighthsLt : (7 / 8 : ℝ≥0∞) < 1 := by
  rw [← normOfRealSevenEighths, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)

private theorem normGoodComplement : (1 : ℝ≥0∞) - 7 / 8 = 1 / 8 := by
  rw [← normOfRealSevenEighths, ← normOfRealOneEighth, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 7 / 8)]
  exact congrArg ENNReal.ofReal (by norm_num)

private theorem normMissSum : (1 / 8 : ℝ≥0∞) + 1 / 2 = 5 / 8 := by
  rw [← normOfRealOneEighth, ← normOfRealOneHalf, ← normOfRealFiveEighths,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact congrArg ENNReal.ofReal (by norm_num)

private theorem normFiveEighthsLe : (5 / 8 : ℝ≥0∞) ≤ 1 := by
  rw [← normOfRealFiveEighths, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem exists_large_goodGeneratorTail (P : RawSubmeasure) (b : ℕ→HalfClopen)
    (hgen : ∀ x : Cantor,P.Exh (support (generatorTape b x))) (k : ℕ) :
    ∃ N,(7/8:ℝ≥0∞)<fairHaar (goodGeneratorTail P b k N) := by
  have hU : (⋃ N,goodGeneratorTail P b k N)=univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨N,hN⟩ := hgen x _ (normMaskBudget_pos k)
    exact mem_iUnion.mpr ⟨N,hN.le⟩
  have ht : Tendsto (fairHaar ∘ goodGeneratorTail P b k) atTop
      (𝓝 (fairHaar (⋃ N, goodGeneratorTail P b k N))) :=
    tendsto_measure_iUnion_atTop (μ:=fairHaar) (goodGeneratorTail_mono P b k)
  rw [hU, measure_univ] at ht
  obtain ⟨N,hN⟩ := ((tendsto_order.mp ht).1 _ normSevenEighthsLt).exists
  exact ⟨N,hN⟩

structure GoodMaskBatches (P : RawSubmeasure) (b : ℕ→HalfClopen) where
  cut : ℕ→ℕ
  strict_cut : StrictMono cut
  large : ∀ k,(7/8:ℝ≥0∞)<fairHaar (goodGeneratorTail P b k (cut k))

theorem goodMaskBatches_exist (P : RawSubmeasure) (b : ℕ→HalfClopen)
    (hgen : ∀ x : Cantor,P.Exh (support (generatorTape b x))) :
    Nonempty (GoodMaskBatches P b) := by
  choose N hN using exists_large_goodGeneratorTail P b hgen
  let q : ℕ→ℕ := Nat.rec (N 0) (fun n j=>max (j+1) (N (n+1)))
  have hq : StrictMono q := strictMono_nat_of_lt_succ
    (fun n=>(Nat.lt_succ_self _).trans_le (le_max_left _ _))
  have hn (k : ℕ) : N k≤q k := by cases k <;> first | exact le_rfl | exact le_max_right _ _
  exact ⟨⟨q,hq,fun k=>(hN k).trans_le (measure_mono (goodGeneratorTail_mono P b k (hn k)))⟩⟩

def GoodMaskBatches.one {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b)
    (k : ℕ) (x : Cantor) : Cantor := fun i=>
  if x∈goodGeneratorTail P b k (D.cut k) ∧ i∈Ico (D.cut k) (D.cut (k+1))
  then generatorTape b x i else false

theorem GoodMaskBatches.one_measurable {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) : Measurable (D.one k) := by
  refine measurable_pi_iff.mpr fun i=>measurable_to_bool ?_
  by_cases hi : i∈Ico (D.cut k) (D.cut (k+1))
  · have e : (fun x=>D.one k x i) ⁻¹' ({true} : Set Bool) =
        goodGeneratorTail P b k (D.cut k)∩{x | generatorTape b x i=true} := by
      ext x
      by_cases hx : x∈goodGeneratorTail P b k (D.cut k) <;> simp [GoodMaskBatches.one,hi,hx]
    rw [e]
    exact (goodGeneratorTail_borel P b k _).inter
      ((measurable_pi_apply i).comp (generatorTape_continuous b).measurable (measurableSet_singleton true))
  · have e : (fun x=>D.one k x i) ⁻¹' ({true} : Set Bool) = ∅ := by
      ext x
      simp [GoodMaskBatches.one,hi]
    rw [e]
    exact MeasurableSet.empty

theorem GoodMaskBatches.one_subset {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b)
    (k : ℕ) (x : Cantor) : support (D.one k x) ⊆ Ico (D.cut k) (D.cut (k+1)) := by
  intro i hi
  by_contra h
  have hn : D.one k x i=false := by simp [GoodMaskBatches.one,h]
  exact Bool.false_ne_true (hn.symm.trans hi)

theorem GoodMaskBatches.one_cost {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b)
    (k : ℕ) (x : Cantor) : P.mass (support (D.one k x))≤ENNReal.ofReal (normMaskBudget k) := by
  by_cases hx : x∈goodGeneratorTail P b k (D.cut k)
  · have hS : support (D.one k x)⊆support (generatorTape b x)∩Ici (D.cut k) := by
      intro i hi
      have hV := D.one_subset k x hi
      refine ⟨?_,hV.1⟩
      have he : D.one k x i = generatorTape b x i := by simp [GoodMaskBatches.one,hx,hV]
      exact he.symm.trans hi
    exact (P.mono hS).trans hx
  · have e : support (D.one k x)=∅ := by ext i; simp [support,GoodMaskBatches.one,hx]
    rw [e,P.empty]
    exact bot_le

theorem GoodMaskBatches.one_miss {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b)
    (k i : ℕ) (hi : i∈Ico (D.cut k) (D.cut (k+1))) :
    fairHaar {x | D.one k x i=false}≤(5/8:ℝ≥0∞) := by
  let G := goodGeneratorTail P b k (D.cut k)
  let U : Set Cantor := {x | generatorTape b x i=true}
  have mG : MeasurableSet G := goodGeneratorTail_borel P b k _
  have mU : MeasurableSet U :=
    (measurable_pi_apply i).comp (generatorTape_continuous b).measurable (measurableSet_singleton true)
  have hG : fairHaar Gᶜ≤(1/8:ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub₀ mG.nullMeasurableSet]
    exact (tsub_le_tsub_left (D.large k).le _).trans_eq normGoodComplement
  have hU : fairHaar Uᶜ=(1/2:ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub₀ mU.nullMeasurableSet,show fairHaar U=1/2 from generatorTape_coordinate_mass b i]
    norm_num
  have hSub : {x | D.one k x i=false}⊆Gᶜ∪Uᶜ := by
    intro x hx
    by_cases h : x∈G
    · right
      intro hx'
      have he : D.one k x i=generatorTape b x i := by simp [GoodMaskBatches.one,G,h,hi]
      exact Bool.false_ne_true (hx.symm.trans (he.trans hx'))
    · exact Or.inl h
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add hG hU.le).trans_eq normMissSum))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.goodMaskBatches_exist
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.GoodMaskBatches.one_cost
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.GoodMaskBatches.one_miss


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

abbrev FairReplayBank := (k : ℕ) → Fin (k+1) → Cantor

def fairReplayLaw : Measure FairReplayBank :=
  Measure.infinitePi (fun k=>Measure.pi (fun _ : Fin (k+1)=>fairHaar))

instance fairReplayLaw_probability : IsProbabilityMeasure fairReplayLaw := by
  unfold fairReplayLaw
  infer_instance

def GoodMaskBatches.row {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) (x : FairReplayBank) : Cantor :=
  fun i=>decide (∃ j : Fin (k+1),D.one k (x k j) i=true)

theorem GoodMaskBatches.row_support {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) (x : FairReplayBank) :
    support (D.row k x)=⋃ j : Fin (k+1),support (D.one k (x k j)) := by
  ext i
  simp [support,GoodMaskBatches.row]

theorem GoodMaskBatches.row_measurable {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) : Measurable (D.row k) := by
  refine measurable_pi_iff.mpr fun i=>measurable_to_bool ?_
  have e : (fun x=>D.row k x i) ⁻¹' ({true} : Set Bool) =
      ⋃ j : Fin (k+1), {x : FairReplayBank | D.one k (x k j) i=true} := by
    ext x
    simp [GoodMaskBatches.row]
  rw [e]
  exact MeasurableSet.iUnion fun j=>
    (((measurable_pi_apply i).comp (D.one_measurable k)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply k))) (measurableSet_singleton true)

theorem normMaskBudget_scaled (k : ℕ) :
    (k+1:ℝ≥0∞)*ENNReal.ofReal (normMaskBudget k) = ENNReal.ofReal (Solecki.dyadic (k+1)) := by
  have hk : (0:ℝ)<(k+1:ℝ) := by positivity
  have h : (k+1:ℝ)*normMaskBudget k = Solecki.dyadic (k+1) := by
    unfold normMaskBudget
    field_simp [hk.ne']
  have hh := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_mul hk.le,ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hh
  exact hh

theorem GoodMaskBatches.row_cost {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) (x : FairReplayBank) :
    P.mass (support (D.row k x))≤ENNReal.ofReal (Solecki.dyadic (k+1)) := by
  rw [D.row_support]
  calc
    _ ≤ ∑ j : Fin (k+1),P.mass (support (D.one k (x k j))) := by
      simpa using rawMass_biUnion_finset P (Finset.univ : Finset (Fin (k+1)))
        (fun j=>support (D.one k (x k j)))
    _ ≤ ∑ _j : Fin (k+1),ENNReal.ofReal (normMaskBudget k) :=
      Finset.sum_le_sum (fun j _=>D.one_cost k (x k j))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact normMaskBudget_scaled k

theorem GoodMaskBatches.row_support_subset {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k : ℕ) (x : FairReplayBank) :
    support (D.row k x)⊆Ico (D.cut k) (D.cut (k+1)) := by
  rw [D.row_support]
  exact iUnion_subset fun j=>D.one_subset k (x k j)

theorem GoodMaskBatches.row_miss {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k i : ℕ) (hi : i∈Ico (D.cut k) (D.cut (k+1))) :
    fairReplayLaw {x | D.row k x i=false}≤(5/8:ℝ≥0∞)^(k+1) := by
  let V : Set Cantor := {x | D.one k x i=false}
  have mV : MeasurableSet V :=
    (measurable_pi_apply i).comp (D.one_measurable k) (measurableSet_singleton false)
  let W : Set (Fin (k+1)→Cantor) := univ.pi (fun _=>V)
  have mW : MeasurableSet W := MeasurableSet.univ_pi fun _=>mV
  have e : {x : FairReplayBank | D.row k x i=false} = (fun x=>x k) ⁻¹' W := by
    ext x
    change (decide (∃ j : Fin (k+1),D.one k (x k j) i=true)=false) ↔ x k∈W
    rw [decide_eq_false_iff_not]
    constructor
    · intro h j _
      exact Bool.eq_false_of_not_eq_true (fun a=>h ⟨j,a⟩)
    · intro h h'
      obtain ⟨j,hj⟩ := h'
      have h' : D.one k (x k j) i=false := h j (mem_univ _)
      simp [h'] at hj
  rw [e,fairReplayLaw,←Measure.map_apply (measurable_pi_apply k) mW,
    Measure.infinitePi_map_eval,Measure.pi_pi]
  calc
    (∏ _j : Fin (k+1),fairHaar V)≤∏ _j : Fin (k+1),(5/8:ℝ≥0∞) :=
      Finset.prod_le_prod (fun _ _=>D.one_miss k i hi)
    _ = _ := by simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]

def GoodMaskBatches.mask {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (x : FairReplayBank) : Cantor :=
  fun i=>decide (∃ k : ℕ,D.row k x i=true)

theorem GoodMaskBatches.mask_support {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (x : FairReplayBank) :
    support (D.mask x)=⋃ k,support (D.row k x) := by
  ext i
  simp [support,GoodMaskBatches.mask]

theorem GoodMaskBatches.mask_measurable {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) : Measurable D.mask := by
  refine measurable_pi_iff.mpr fun i=>measurable_to_bool ?_
  have e : (fun x=>D.mask x i) ⁻¹' ({true} : Set Bool) =
      ⋃ k : ℕ,{x : FairReplayBank | D.row k x i=true} := by
    ext x
    simp [GoodMaskBatches.mask]
  rw [e]
  exact MeasurableSet.iUnion fun k=>
    ((measurable_pi_apply i).comp (D.row_measurable k)) (measurableSet_singleton true)

theorem GoodMaskBatches.mask_exh {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (x : FairReplayBank) : P.Exh (support (D.mask x)) := by
  rw [D.mask_support]
  apply rawExh_iUnion_of_dyadic_cost
  · intro k
    exact (Submeasure.regularize_preserves_exh P _).mp ((Submeasure.regularize P).exh_finite
      ((finite_Ico (D.cut k) (D.cut (k+1))).subset (D.row_support_subset k x)))
  · exact fun k=>D.row_cost k x

def GoodMaskBatches.maskLaw {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b) :
    Measure Cantor := fairReplayLaw.map D.mask

instance {P : RawSubmeasure} {b : ℕ→HalfClopen} (D : GoodMaskBatches P b) :
    IsProbabilityMeasure D.maskLaw := by unfold GoodMaskBatches.maskLaw; infer_instance

theorem GoodMaskBatches.maskLaw_ae_exh {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (_hgen : ∀ x : Cantor,P.Exh (support (generatorTape b x))) :
    ∀ᵐ w ∂D.maskLaw,P.Exh (support w) :=
  (ae_map_iff D.mask_measurable.aemeasurable (rawExhaustion_cantor_Borel P)).mpr
    (Eventually.of_forall D.mask_exh)

theorem GoodMaskBatches.row_of_late {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) {k i : ℕ} (h : D.cut k ≤ i) :
    ∃ j : ℕ, k ≤ j ∧ i ∈ Ico (D.cut j) (D.cut (j + 1)) := by
  have he : ∃ n : ℕ, i < D.cut (k + n + 1) :=
    ⟨i,(Nat.lt_succ_self i).trans_le
      ((Nat.succ_le_succ (Nat.le_add_left i k)).trans (D.strict_cut.id_le _))⟩
  let n := Nat.find he
  have hn : i < D.cut (k + n + 1) := Nat.find_spec he
  refine ⟨k + n,Nat.le_add_right _ _,?_,hn⟩
  have hn' (j : ℕ) (hj : j < n) : D.cut (k + j + 1) ≤ i := not_lt.mp (Nat.find_min he hj)
  cases hN : n with
  | zero => simpa only [Nat.add_zero] using h
  | succ j =>
    have hJ : j < n := by rw [hN]; exact Nat.lt_succ_self _
    simpa only [Nat.add_succ] using hn' j hJ

theorem GoodMaskBatches.maskLaw_omit {P : RawSubmeasure} {b : ℕ→HalfClopen}
    (D : GoodMaskBatches P b) (k i : ℕ) (hi : D.cut k ≤ i) :
    D.maskLaw {s : Cantor | s i = false} ≤ (5 / 8 : ℝ≥0∞) ^ (k + 1) := by
  obtain ⟨j,hkj,hj⟩ := D.row_of_late hi
  have mL : MeasurableSet {s : Cantor | s i=false} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [GoodMaskBatches.maskLaw,Measure.map_apply D.mask_measurable mL]
  have hs : D.mask ⁻¹' {s : Cantor | s i=false}⊆{x | D.row j x i=false} := by
    intro x hx
    change (decide (∃ k,D.row k x i=true)=false) at hx
    exact Bool.eq_false_of_not_eq_true (fun h=>(decide_eq_false_iff_not.mp hx) ⟨j,h⟩)
  exact (measure_mono hs).trans ((D.row_miss j i hj).trans
    (pow_le_pow_of_le_one bot_le normFiveEighthsLe (Nat.succ_le_succ hkj)))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.GoodMaskBatches.maskLaw_ae_exh
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.GoodMaskBatches.maskLaw_omit

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal
noncomputable section

def replaceOnMask (s x w : Cantor) : Cantor := fun i=>if s i then w i else x i

theorem xor_masked_eq_true_replacement (s x w : Cantor) :
    xor (masked s (xor x w)) x = replaceOnMask s x w := by
  funext i
  cases a : s i <;> cases b : x i <;> cases c : w i <;>
    simp [xor,masked,replaceOnMask,a,b,c]

/-- This comparison is an equality of actual joint probability laws,
not just their Walsh spectra. The direct reader replaces each chosen
bit by the independent second tape. The XOR-increment law is the same
by conditional Haar translation. -/
theorem resamplingCoupling_law_is_literal_replacement (ρ : Measure Cantor)
    [IsProbabilityMeasure ρ] :
    (resamplingCoupling ρ).law =
      (fairHaar.prod (ρ.prod fairHaar)).map (fun p : Cantor×(Cantor×Cantor)=>
        (p.1,replaceOnMask p.2.1 p.1 p.2.2)) := by
  let g (x : Cantor) (sw : Cantor×Cantor) := (sw.1,xor x sw.2)
  have mg : Measurable (Function.uncurry g) :=
    (measurable_fst.comp measurable_snd).prodMk
      (xor_joint_continuous.measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hg (x : Cantor) : MeasurePreserving (g x) (ρ.prod fairHaar) (ρ.prod fairHaar) :=
    (MeasurePreserving.id ρ).prod
      ⟨(xor_continuous x).measurable,JPCube.fairHaar_translate x⟩
  let m := fairHaar.prod (ρ.prod fairHaar)
  let spin (p : Cantor×(Cantor×Cantor)) := (p.1,g p.1 p.2)
  have hs : MeasurePreserving spin m m :=
    (MeasurePreserving.id fairHaar).skew_product mg (Eventually.of_forall fun x=>(hg x).map_eq)
  have hMask : MeasurePreserving (fun q : Cantor×Cantor=>masked q.1 q.2)
      (ρ.prod fairHaar) (maskedDifferenceLaw ρ) :=
    ⟨masked_joint_continuous.measurable,rfl⟩
  let feed (p : (Cantor×Cantor)×Cantor) := (masked p.1.1 p.1.2,p.2)
  have hFeed : MeasurePreserving feed ((ρ.prod fairHaar).prod fairHaar)
      ((maskedDifferenceLaw ρ).prod fairHaar) :=
    hMask.prod (MeasurePreserving.id fairHaar)
  let join (p : Cantor×Cantor) := (p.2,xor p.1 p.2)
  have hJoin : MeasurePreserving join ((maskedDifferenceLaw ρ).prod fairHaar)
      (resamplingCoupling ρ).law :=
    ⟨convolutionPair_measurable_map,rfl⟩
  have hSwitch : MeasurePreserving (Prod.swap : Cantor×(Cantor×Cantor)→(Cantor×Cantor)×Cantor)
      m ((ρ.prod fairHaar).prod fairHaar) := ⟨measurable_swap,Measure.prod_swap⟩
  have hFull := ((hJoin.comp (hFeed.comp hSwitch)).comp hs).map_eq
  have e : ((join ∘ (feed ∘ Prod.swap)) ∘ spin) =
      (fun p : Cantor×(Cantor×Cantor)=>(p.1,replaceOnMask p.2.1 p.1 p.2.2)) := by
    funext p
    change (p.1,xor (masked p.2.1 (xor p.1 p.2.2)) p.1) =
      (p.1,replaceOnMask p.2.1 p.1 p.2.2)
    rw [xor_masked_eq_true_replacement]
  change m.map ((join ∘ (feed ∘ Prod.swap)) ∘ spin)=(resamplingCoupling ρ).law at hFull
  rw [e] at hFull
  exact hFull.symm

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.resamplingCoupling_law_is_literal_replacement

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open HaarWalsh (resamplingCoupling resamplingCoupling_compact)
open scoped Classical Topology ENNReal
noncomputable section

/-- The finite-replay clipping construction is an actual carried
selected-coordinate resampling law, whose essential tail vanishes. -/
theorem has_compactResampling_of_katetov (P : RawSubmeasure) (h : katetov P.Exh) :
    ∃ (ρ : Measure Cantor) (_ : IsProbabilityMeasure ρ),
      (∀ᵐ s ∂ρ, P.Exh (support s)) ∧ IsCompactOperator (resamplingCoupling ρ).markov := by
  obtain ⟨b,hb⟩ := h
  have hgen (x : Cantor) : P.Exh (support (generatorTape b x)) :=
    generatorTape_exhausted hb x
  obtain ⟨D⟩ := goodMaskBatches_exist P b hgen
  refine ⟨D.maskLaw,inferInstance,D.maskLaw_ae_exh hgen,resamplingCoupling_compact _ ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun _ => hε.trans_le ENNReal.toReal_nonneg
  · intro ε hε
    have ht : Tendsto (fun k : ℕ => (5/8 : ℝ)^k) atTop (𝓝 0) :=
      _root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k,hk⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    refine eventually_atTop.mpr ⟨D.cut k,fun n hn => ?_⟩
    have hf : (5/8 : ℝ≥0∞) ≠ ⊤ := normOfRealFiveEighths ▸ ENNReal.ofReal_ne_top
    have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hf) (D.maskLaw_omit k n hn)
    have hto : (5/8 : ℝ≥0∞).toReal = (5/8 : ℝ) := by
      rw [← normOfRealFiveEighths, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5/8)]
    rw [ENNReal.toReal_pow,hto] at h'
    exact h'.trans_lt ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5/8)
      (by norm_num) (Nat.le_succ k)).trans_lt hk)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.has_compactResampling_of_katetov


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter MeasureTheory Topology TopologicalSpace
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests (bitCylinder bitCylinder_isClopen originalFairPrefix844)
open Chapter8.MissingMass (bitCylinder_center bitCylinder_of_mem)
open scoped Classical ENNReal Topology BigOperators
noncomputable section

/-- One common finite prefix length for all points of an actual clopen. -/
theorem clopen_cantor_uniform_prefix {U : Set Cantor} (cU : IsClopen U) :
    ∃ n : ℕ,∀ x∈U,PiNat.cylinder x (n+1)⊆U := by
  have h (x : U) : ∃ n,PiNat.cylinder x.1 n⊆U := by
    obtain ⟨n,_,hn⟩ := JPCube.exists_prefix cU.2 x.2 0
    exact ⟨n,hn⟩
  choose d hd using h
  let V (x : U) := PiNat.cylinder x.1 (d x)
  have openV (x : U) : IsOpen (V x) := PiNat.isOpen_cylinder (fun _ : ℕ=>Bool) _ _
  have cover : U⊆⋃ x : U,V x := by
    intro x h
    exact mem_iUnion.mpr ⟨⟨x,h⟩,PiNat.mem_cylinder_iff.mpr (fun _ _=>rfl)⟩
  obtain ⟨t,ht⟩ := cU.1.isCompact.elim_finite_subcover V openV cover
  refine ⟨t.sup d,fun x hx=>?_⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
  have he : V y = PiNat.cylinder x (d y) := by
    change x∈PiNat.cylinder y.1 (d y) at hxy
    change PiNat.cylinder y.1 (d y) = _
    rw [←bitCylinder_center y.1 (d y)] at hxy ⊢
    exact bitCylinder_of_mem hxy
  have hsub : V y⊆U := hd y
  rw [he] at hsub
  exact (PiNat.cylinder_anti x ((Finset.le_sup hyt).trans (Nat.le_succ _))).trans hsub

theorem clopen_cantor_finite_words {U : Set Cantor} (cU : IsClopen U) :
    ∃ (n : ℕ) (S : Finset (Fin (n+1)→Bool)),
      U = ⋃ w∈S,bitCylinder w := by
  obtain ⟨n,hn⟩ := clopen_cantor_uniform_prefix cU
  let S := (Finset.univ : Finset (Fin (n+1)→Bool)).filter (fun w=>bitCylinder w⊆U)
  refine ⟨n,S,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    let w : Fin (n+1)→Bool := fun i=>x i
    have hw : bitCylinder w⊆U := by
      rw [bitCylinder_center x (n+1)]
      exact hn x hx
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,
      fun _=>rfl⟩⟩
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨hS,hwx⟩ := mem_iUnion.mp hw
    exact (Finset.mem_filter.mp hS).2 hwx

/-- The catalogue here is the whole countable carrier of half-clopens,
not a selected dense list or a subfamily. -/
theorem halfClopen_countable : Countable HalfClopen := by
  let code (z : Σ n : ℕ,Finset (Fin (n+1)→Bool)) : Set Cantor :=
    ⋃ w∈z.2,bitCylinder w
  let _ : Countable (range code) := (Set.countable_range code).to_subtype
  have hs (T : HalfClopen) : T.carrier∈range code := by
    obtain ⟨n,S,hS⟩ := clopen_cantor_finite_words T.clopen
    exact ⟨⟨n,S⟩,hS.symm⟩
  let f (T : HalfClopen) : range code := ⟨T.carrier,hs T⟩
  have hinj : Injective f := by
    intro T U h
    have he : T.carrier = U.carrier := congrArg Subtype.val h
    cases T
    cases U
    cases he
    rfl
  exact hinj.countable

theorem fairHaar_finite_bitCylinders {n : ℕ} (S : Finset (Fin n→Bool)) :
    fairHaar (⋃ w∈S,bitCylinder w) = (S.card:ℝ≥0∞)*((2:ℝ≥0∞)^n)⁻¹ := by
  have disj : Set.PairwiseDisjoint (S : Set (Fin n→Bool)) bitCylinder := by
    intro a _ b _ hn
    exact Set.disjoint_left.mpr (fun x hx hy=>hn (funext fun i=>(hx i).symm.trans (hy i)))
  rw [measure_biUnion_finset disj (fun w _=>(bitCylinder_isClopen w).2.measurableSet)]
  simp only [show ∀ w : Fin n→Bool,fairHaar (bitCylinder w)=((2:ℝ≥0∞)^n)⁻¹ from originalFairPrefix844 n,
    Finset.sum_const,nsmul_eq_mul]

/-- At a common positive length every physical cylinder has the same
dyadic mass. Take exactly half of the full bank inside the given clopen. -/
theorem half_clopen_inside {U : Set Cantor} (cU : IsClopen U)
    (hU : (1/2:ℝ≥0∞)≤fairHaar U) :
    ∃ W : Set Cantor,IsClopen W ∧ W⊆U ∧ fairHaar W=1/2 := by
  obtain ⟨n,S,hS⟩ := clopen_cantor_finite_words cU
  let p : ℝ≥0∞ := (2:ℝ≥0∞)^(n+1)
  have hp0 : p≠0 := by unfold p; positivity
  have hpfin : p≠⊤ := by unfold p; finiteness
  have hhalf : (1/2:ℝ≥0∞)*p=(2:ℝ≥0∞)^n := by
    rw [one_div,show p=(2:ℝ≥0∞)^n*2 from pow_succ _ _]
    calc
      _ = (2:ℝ≥0∞)^n*2*2⁻¹ := by ac_rfl
      _ = _ := ENNReal.mul_inv_cancel_right (by norm_num) (by norm_num)
  have hcancel (v : ℝ≥0∞) : v*p⁻¹*p=v := by
    calc
      _ = v*p*p⁻¹ := by ac_rfl
      _ = _ := ENNReal.mul_inv_cancel_right hp0 hpfin
  have hMass : fairHaar U = (S.card:ℝ≥0∞)*p⁻¹ := by
    rw [hS]
    exact fairHaar_finite_bitCylinders S
  have hc' := mul_le_mul' hU (show p≤p from le_rfl)
  rw [hMass,hhalf,hcancel] at hc'
  have hcard : 2^n≤S.card := by exact_mod_cast hc'
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨⋃w∈T,bitCylinder w,isClopen_biUnion_finset (fun w _=>bitCylinder_isClopen w),?_,?_⟩
  · rw [hS]
    exact biUnion_subset_biUnion_left hTS
  · apply (ENNReal.mul_left_inj hp0 hpfin).mp
    rw [fairHaar_finite_bitCylinders]
    change (T.card:ℝ≥0∞)*p⁻¹*p = (1/2:ℝ≥0∞)*p
    rw [hcancel,hhalf,hT]
    push_cast
    rfl

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.half_clopen_inside

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter MeasureTheory Topology TopologicalSpace
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open HaarWalsh (coordinateTrue coordinateTrue_measurable)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def unionTape (r : ℕ) (w : Fin r → Cantor) : Cantor :=
  fun i => decide (∃ j : Fin r, w j i = true)

theorem unionTape_measurable (r : ℕ) : Measurable (unionTape r) := by
  refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  have e : (fun w => unionTape r w i) ⁻¹' ({true} : Set Bool) =
      ⋃ j : Fin r, {w : Fin r → Cantor | w j i = true} := by
    ext w
    simp [unionTape]
  rw [e]
  refine MeasurableSet.iUnion fun j => ?_
  have h : Measurable (fun w : Fin r → Cantor => w j i) :=
    (measurable_pi_apply (X:=fun _ : ℕ => Bool) i).comp
      (measurable_pi_apply (X:=fun _ : Fin r => Cantor) j)
  exact h (measurableSet_singleton true)

def unionTapeLaw (ν : Measure Cantor) (r : ℕ) : Measure Cantor :=
  (Measure.pi fun _ : Fin r => ν).map (unionTape r)

instance (ν : Measure Cantor) [IsProbabilityMeasure ν] (r : ℕ) :
    IsProbabilityMeasure (unionTapeLaw ν r) := by
  unfold unionTapeLaw
  infer_instance

theorem unionTapeLaw_carried {P : RawSubmeasure} (ν : Measure Cantor) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ a ∂ν, P.Exh (support a)) (r : ℕ) :
    ∀ᵐ a ∂unionTapeLaw ν r, P.Exh (support a) := by
  apply (ae_map_iff (unionTape_measurable r).aemeasurable (rawExhaustion_cantor_Borel P)).mpr
  have h : ∀ᵐ w : Fin r → Cantor ∂Measure.pi (fun _ : Fin r => ν),
      ∀ j : Fin r, P.Exh (support (w j)) := by
    apply ae_all_iff.mpr
    intro j
    exact (measurePreserving_eval (μ:=fun _ : Fin r => ν) j).quasiMeasurePreserving.ae hν
  filter_upwards [h] with w hw
  have e : support (unionTape r w) = ⋃ j : Fin r, support (w j) := by
    ext i
    simp [unionTape,support]
  rw [e]
  simpa only [Finset.mem_univ, iUnion_true] using
    rawExh_biUnion_finset P (Finset.univ : Finset (Fin r)) (fun j => support (w j)) (fun j _ => hw j)

theorem unionTapeLaw_coordinateMiss (ν : Measure Cantor) [IsProbabilityMeasure ν] (r i : ℕ) :
    unionTapeLaw ν r (coordinateTrue i)ᶜ = (1 - ν (coordinateTrue i)) ^ r := by
  let W : Set (Fin r → Cantor) := univ.pi (fun _ => (coordinateTrue i)ᶜ)
  have e : unionTape r ⁻¹' (coordinateTrue i)ᶜ = W := by
    ext w
    change (¬ decide (∃ j : Fin r, w j i = true) = true) ↔
      ∀ j : Fin r, j ∈ (univ : Set (Fin r)) → ¬ w j i = true
    simp [not_exists]
  rw [unionTapeLaw,Measure.map_apply (unionTape_measurable r) (coordinateTrue_measurable i).compl,
    e,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    prob_compl_eq_one_sub₀ (coordinateTrue_measurable i).nullMeasurableSet]

private theorem normOneEighthPos : (0 : ℝ≥0∞) < 1/8 := by
  exact ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top

theorem actual_union_mask_below_eighth {P : RawSubmeasure} (ν : Measure Cantor)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, P.Exh (support a)) {δ : ℝ} (hδ : 0 < δ)
    (hLate : ∀ᶠ i in atTop, δ ≤ ν.real (coordinateTrue i)) :
    ∃ r : ℕ, (∀ᵐ a ∂unionTapeLaw ν r, P.Exh (support a)) ∧
      ∀ᶠ i in atTop, (7/8 : ℝ≥0∞) < unionTapeLaw ν r (coordinateTrue i) := by
  let b : ℝ≥0∞ := ENNReal.ofReal δ
  have hb0 : b ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hδ)
  have hb : (1 : ℝ≥0∞) - b < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hb0
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb
  obtain ⟨r,hr⟩ := ((tendsto_order.mp ht).2 (1/8) normOneEighthPos).exists
  refine ⟨r,unionTapeLaw_carried ν hν r,?_⟩
  filter_upwards [hLate] with i hi
  have he : b ≤ ν (coordinateTrue i) :=
    (ENNReal.ofReal_le_ofReal hi).trans ENNReal.ofReal_toReal_le
  have hmiss := (pow_le_pow_left' (tsub_le_tsub_left he (1 : ℝ≥0∞)) r).trans_lt hr
  rw [← unionTapeLaw_coordinateMiss ν r i] at hmiss
  rw [prob_compl_eq_one_sub₀ (coordinateTrue_measurable i).nullMeasurableSet] at hmiss
  have hgt := ENNReal.sub_lt_of_sub_lt (show (1/8 : ℝ≥0∞) ≤ 1 from by
      rw [← normGoodComplement]
      exact tsub_le_self) (Or.inl ENNReal.one_ne_top) hmiss
  rw [← normGoodComplement, ENNReal.sub_sub_cancel ENNReal.one_ne_top normSevenEighthsLt.le] at hgt
  exact hgt

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.unionTapeLaw_carried
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.unionTapeLaw_coordinateMiss
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.actual_union_mask_below_eighth

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter MeasureTheory Topology TopologicalSpace
open JPCube (Cantor fairHaar fairHaar_translate)
open scoped Classical Topology ENNReal
noncomputable section

private theorem normFairSingleton_eq (x y : Cantor) :
    fairHaar {x} = fairHaar {y} := by
  let a (n : ℕ) := decide (x n ≠ y n)
  let flip (z : Cantor) (n : ℕ) := if a n then !z n else z n
  have hf : Continuous flip := by
    apply continuous_pi
    intro i
    by_cases h : a i
    · change Continuous (fun z : Cantor => if a i then !z i else z i)
      simp only [h,ite_true]
      exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
    · change Continuous (fun z : Cantor => if a i then !z i else z i)
      simpa [h] using (continuous_apply i : Continuous (fun z : Cantor => z i))
  have hx : flip x = y := by
    funext n
    change (if decide (x n ≠ y n) then !(x n) else x n) = y n
    cases x n <;> cases y n <;> decide
  have hinj : Injective flip := by
    intro p q hp
    funext n
    have hh := congrFun hp n
    change (if a n then !p n else p n) = (if a n then !q n else q n) at hh
    by_cases h : a n <;> simpa [h] using hh
  have ht := fairHaar_translate a
  change fairHaar.map flip = fairHaar at ht
  have pre : flip ⁻¹' {y} = {x} := by
    rw [← hx]
    ext z
    exact ⟨fun hz => hinj hz,fun hz => congrArg flip hz⟩
  have ht' := congrArg (fun v : Measure Cantor => v {y}) ht
  rwa [Measure.map_apply hf.measurable (measurableSet_singleton y),pre] at ht'

private theorem normFairHaar_nullSingleton : NullSingletonClass fairHaar := by
  constructor
  intro x
  by_contra hn
  let f (i : ℕ) : Cantor := fun j => decide (i=j)
  have hf : Injective f := by
    intro i j hij
    have hh := congrFun hij i
    simpa [f,eq_comm] using hh.symm
  have hi : (range f).Infinite := infinite_range_of_injective hf
  have htop : fairHaar (range f) = ∞ :=
    hi.meas_eq_top ⟨_, hn, fun y _ => (normFairSingleton_eq x y).le⟩
  exact (measure_ne_top _ _) htop





private theorem normBoolPolish : PolishSpace Bool :=
  ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
    (show Injective Bool.toNat by decide)).polishSpace

attribute [local instance] normBoolPolish

theorem fairTape_samples (ν : Measure Cantor) [IsProbabilityMeasure ν] :
    ∃ σ : Cantor → Cantor, Measurable σ ∧ fairHaar.map σ = ν := by
  let _ : NullSingletonClass fairHaar := normFairHaar_nullSingleton
  obtain ⟨u,mu,hu⟩ := InvariantsUniversality.Transport.ConditionalRead.exists_uniform_read fairHaar
  obtain ⟨v,mv,hv⟩ := InvariantsUniversality.Transport.ConditionalRead.exists_uniform_sample ν
  exact ⟨v ∘ u,mv.comp mu,by rw [← Measure.map_map mv mu,hu,hv]⟩

/-- The compact graph proof of the precise Lusin step, restricted to
the full-measure good-input set. There is no assumed Lusin field. -/
theorem fairTape_compact_lusin_seven_eighths {σ : Cantor → Cantor} {G : Set Cantor}
    (mσ : Measurable σ) (mG : MeasurableSet G) (hG : fairHaar G = 1) :
    ∃ L : Set Cantor, IsCompact L ∧ L ⊆ G ∧ (7/8 : ℝ≥0∞) < fairHaar L ∧ ContinuousOn σ L := by
  let g (x : Cantor) : Cantor × Cantor := (x,σ x)
  let ν : Measure (Cantor × Cantor) := fairHaar.map g
  let S : Set (Cantor × Cantor) := {z | z.1 ∈ G ∧ z.2 = σ z.1}
  have mg : Measurable g := measurable_id.prodMk mσ
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have mS : MeasurableSet S :=
    (measurable_fst mG).inter (measurableSet_eq_fun measurable_snd (mσ.comp measurable_fst))
  have hS : ν S = 1 := by
    rw [show ν = fairHaar.map g from rfl,Measure.map_apply mg mS]
    have e : g ⁻¹' S = G := by ext x; simp [g,S]
    rw [e,hG]
  obtain ⟨K,hKS,cK,hKM⟩ := mS.exists_lt_isCompact
    (μ:=ν) (show (7/8 : ℝ≥0∞) < ν S by rw [hS]; exact normSevenEighthsLt)
  let L : Set Cantor := Prod.fst '' K
  have cL : IsCompact L := cK.image continuous_fst
  have hLG : L ⊆ G := by
    rintro x ⟨z,hz,rfl⟩
    exact (hKS hz).1
  have hLM : (7/8 : ℝ≥0∞) < fairHaar L := by
    apply hKM.trans_le
    change fairHaar.map g K ≤ _
    rw [Measure.map_apply mg cK.measurableSet]
    exact measure_mono (fun x hx => ⟨g x,hx,rfl⟩)
  refine ⟨L,cL,hLG,hLM,?_⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp cK
  let p (z : K) : L := ⟨z.1.1,⟨z.1,z.2,rfl⟩⟩
  have hp : Continuous p := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hpi : Injective p := by
    intro a b h
    have ha := (hKS a.2).2
    have hb := (hKS b.2).2
    have hf : a.1.1 = b.1.1 := congrArg Subtype.val h
    apply Subtype.ext
    exact Prod.ext hf (ha.trans ((congrArg σ hf).trans hb.symm))
  have hps : Surjective p := by
    rintro ⟨x,⟨z,hz,rfl⟩⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  let e : K ≃ L := Equiv.ofBijective p ⟨hpi,hps⟩
  let E : K ≃ₜ L := hp.homeoOfEquivCompactToT2 (f:=e)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hcomp : Continuous (fun x : L => (E.symm x).1.2) :=
    (continuous_snd.comp continuous_subtype_val).comp E.symm.continuous
  convert hcomp using 1
  funext x
  have hx : (E.symm x).1.1 = x.1 := congrArg Subtype.val (E.apply_symm_apply x)
  exact ((hKS (E.symm x).2).2.trans (congrArg σ hx)).symm

theorem closed_nonempty_Cantor_is_continuous_retract {L : Set Cantor}
    (hL : IsClosed L) (hN : L.Nonempty) :
    ∃ r : Cantor → Cantor, Continuous r ∧ (∀ x, r x ∈ L) ∧ ∀ x ∈ L, r x = x := by
  let _ : MetricSpace Cantor := PiNat.metricSpace (E:=fun _ : ℕ => Bool)
  obtain ⟨r,hfix,hr,hLip⟩ := PiNat.exists_lipschitz_retraction_of_isClosed hL hN
  refine ⟨r,hLip.continuous,fun x => ?_,hfix⟩
  rw [← hr]
  exact ⟨x,rfl⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.fairTape_samples
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.fairTape_compact_lusin_seven_eighths
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.closed_nonempty_Cantor_is_continuous_retract

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open HaarWalsh (coordinateTrue coordinateTrue_measurable HaarSelfCoupling essentialNorm)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

private theorem katetov_of_continuous_half_tails {P : RawSubmeasure} (F : Cantor → Cantor)
    (cF : Continuous F) (hF : ∀ x, P.Exh (support (F x))) (N : ℕ)
    (hLarge : ∀ i : ℕ, N ≤ i →
      (1/2 : ℝ≥0∞) ≤ fairHaar ((fun x : Cantor => F x i) ⁻¹' ({true} : Set Bool))) :
    katetov P.Exh := by
  let V (i : ℕ) : Set Cantor := (fun x : Cantor => F x i) ⁻¹' ({true} : Set Bool)
  have Vcl (i : ℕ) : IsClopen (V i) :=
    (continuous_bool_rng true).mp ((continuous_apply i).comp cF)
  have gate (i : ℕ) : ∃ U : Set Cantor,
      IsClopen U ∧ fairHaar U = 1/2 ∧ (N ≤ i → U ⊆ V i) := by
    by_cases hi : N ≤ i
    · obtain ⟨U,cU,hU,mU⟩ := half_clopen_inside (Vcl i) (hLarge i hi)
      exact ⟨U,cU,mU,fun _ => hU⟩
    · have hhalf : (1 / 2 : ℝ≥0∞) ≤ fairHaar (univ : Set Cantor) := by
        rw [measure_univ, ← normOfRealOneHalf, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      obtain ⟨U,cU,_,mU⟩ := half_clopen_inside (U:=univ) isClopen_univ hhalf
      exact ⟨U,cU,mU,fun h => False.elim (hi h)⟩
  choose U cU mU hU using gate
  let b (n : ℕ) : HalfClopen := ⟨U n,cU n,mU n⟩
  refine ⟨b,fun A hA => ?_⟩
  obtain ⟨t,ht⟩ := hA
  have hSmall : P.Exh (Iio N ∪ ⋃ x ∈ t, support (F x)) :=
    Solecki.rawExh_union P ((Submeasure.regularize_preserves_exh P _).mp
      ((Submeasure.regularize P).exh_finite (finite_Iio N)))
      (rawExh_biUnion_finset _ _ _ (fun x _ => hF x))
  apply rawExh_mono P _ hSmall
  intro i hi
  by_cases h : i < N
  · exact Or.inl h
  · obtain ⟨x,hx,hxi⟩ := ht (b i) hi
    have hhit : i ∈ support (F x) := hU i (Nat.le_of_not_gt h) hxi
    exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hhit⟩⟩)

set_option maxHeartbeats 900000 in
/-- The exact half-clopen Katětov witness read from the actual sampled
mask law. Outside the Lusin compact a true continuous retraction
continues to have supports in the ideal. -/
theorem katetov_of_large_mask_law {P : RawSubmeasure} (ν : Measure Cantor)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ a ∂ν, P.Exh (support a))
    (hLarge : ∀ᶠ i in atTop, (7/8 : ℝ≥0∞) < ν (coordinateTrue i)) :
    katetov P.Exh := by
  obtain ⟨σ,mσ,hσ⟩ := fairTape_samples ν
  let G₀ : Set Cantor := {x | P.Exh (support x)}
  let G : Set Cantor := σ ⁻¹' G₀
  have m₀ : MeasurableSet G₀ := rawExhaustion_cantor_Borel P
  have mG : MeasurableSet G := m₀.preimage mσ
  have hmap : ∀ᵐ x ∂fairHaar.map σ, x ∈ G₀ := by
    rw [hσ]
    exact hν
  have hr : ∀ᵐ x ∂fairHaar, x ∈ G := (ae_map_iff (μ:=fairHaar) mσ.aemeasurable m₀).mp hmap
  have hG : fairHaar G = 1 :=
    ((ae_iff_measure_eq mG.nullMeasurableSet).mp hr).trans measure_univ
  obtain ⟨L,hLC,hLG,hLM,hcont⟩ := fairTape_compact_lusin_seven_eighths mσ mG hG
  have hLne : L.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hLM
    exact not_lt_of_ge bot_le hLM
  obtain ⟨r,cr,hr,fix⟩ := closed_nonempty_Cantor_is_continuous_retract hLC.isClosed hLne
  let F : Cantor → Cantor := σ ∘ r
  have cF : Continuous F := hcont.comp_continuous cr hr
  have hF (x : Cantor) : P.Exh (support (F x)) := hLG (hr x)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hLarge
  apply katetov_of_continuous_half_tails F cF hF N
  intro i hi
  let V : Set Cantor := (fun x : Cantor => F x i) ⁻¹' ({true} : Set Bool)
  change (1 / 2 : ℝ≥0∞) ≤ fairHaar V
  let A := σ ⁻¹' coordinateTrue i
  have he : fairHaar A = ν (coordinateTrue i) := by
    rw [← hσ,Measure.map_apply mσ (coordinateTrue_measurable i)]
  have hAL : A ⊆ V ∪ Lᶜ := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inl (show F x i = true from by
        change σ (r x) i = true
        rw [fix x h]
        exact hx)
    · exact Or.inr h
  have hLc : fairHaar Lᶜ ≤ 1/8 := by
    rw [prob_compl_eq_one_sub₀ hLC.measurableSet.nullMeasurableSet]
    exact (tsub_le_tsub_left hLM.le _).trans_eq normGoodComplement
  by_contra! hV
  have hh : ν (coordinateTrue i) ≤ (1/2 : ℝ≥0∞) + 1/8 :=
    (he.symm.le.trans (measure_mono hAL)).trans
      ((measure_union_le _ _).trans (add_le_add hV.le hLc))
  rw [add_comm, normMissSum] at hh
  have h57 : (5 / 8 : ℝ≥0∞) ≤ 7 / 8 := by
    rw [← normOfRealFiveEighths, ← normOfRealSevenEighths]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact not_le_of_gt (hN i hi) (hh.trans h57)

theorem katetov_of_essentialNorm_lt_one {P : RawSubmeasure} (C : HaarSelfCoupling)
    (hC : C.carried P) (h : essentialNorm C.markov<1) :
    katetov P.Exh := by
  obtain ⟨δ,hδ,hLate⟩ := C.essentialNorm_late_difference_positive h
  obtain ⟨r,hr,hR⟩ := actual_union_mask_below_eighth C.differenceLaw
    (C.difference_carried hC) hδ hLate
  exact katetov_of_large_mask_law (unionTapeLaw C.differenceLaw r) hr hR

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.katetov_of_essentialNorm_lt_one

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology
noncomputable section

/-- The only descriptive hypothesis is analyticity of the literal bit tape. -/
structure AnalyticNatIdeal where
  small : Set ℕ → Prop
  finite : ∀ s : Set ℕ, s.Finite → small s
  mono : ∀ a b, a ⊆ b → small b → small a
  union : ∀ a b, small a → small b → small (a ∪ b)
  proper : ¬ small univ
  analytic : AnalyticSet {x : Cantor | small (support x)}

def RKRowMap (I : AnalyticNatIdeal) (r : ℕ→ℕ×ℕ) : Prop :=
  ∀ D : Set (ℕ×ℕ), ExhaustionRoster.FiniteRows D ↔ I.small (r ⁻¹' D)

theorem idealCode_finite_invariant (I : AnalyticNatIdeal) {x y : Cantor} (h : CubeTrace.E0 x y) :
    I.small (support x) ↔ I.small (support y) := by
  have go {a b : Cantor} (hd : {j | a j ≠ b j}.Finite) (hA : I.small (support a)) :
      I.small (support b) := by
    apply I.mono _ _ ?_ (I.union _ _ hA (I.finite _ hd))
    intro j hj
    by_cases he : a j = b j
    · exact Or.inl (he.trans hj)
    · exact Or.inr he
  exact ⟨go h,go (h.subset fun _ hn he => hn he.symm)⟩

theorem e0_bp_zero_one {A : Set Cantor} (hA : BaireMeasurableSet A)
    (hInv : ∀ x y : Cantor, CubeTrace.E0 x y → (x∈A ↔ y∈A)) :
    IsMeagre A ∨ A ∈ residual Cantor := by
  let e := Homeomorph.funUnique Unit Cantor
  have hB : BaireMeasurableSet (e ⁻¹' A) :=
    BaireMeasurableSet.preimage e.continuous e.isOpenMap hA
  rcases bank_zero_one hB (fun x y h => hInv (e x) (e y) (h ())) with h | h
  · left
    have hp := h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
    have hset : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp
    rwa [hset] at hp
  · right
    have hp := (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually h
    have hset : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp
    change e.symm ⁻¹' (e ⁻¹' A) ∈ residual Cantor at hp
    rwa [hset] at hp

theorem idealCodes_meagre (I : AnalyticNatIdeal) : IsMeagre {x : Cantor | I.small (support x)} := by
  let : PolishSpace Cantor := PolishSpace.mk
  let A := {x : Cantor | I.small (support x)}
  have hf : BaireMeasurableSet A := Chapter4.AnalyticBaire.analytic_baire I.analytic
  rcases e0_bp_zero_one hf (fun _ _ h => idealCode_finite_invariant I h) with hm | hr
  · exact hm
  · have hr' := residual_preimage_open bitComplement.continuous bitComplement.isOpenMap hr
    let : Nonempty Cantor := ⟨fun _ => false⟩
    obtain ⟨a,ha,hac⟩ := (dense_of_mem_residual (inter_mem hr hr')).nonempty
    have hBoth := I.union _ _ ha hac
    rw [support_complement,union_compl_self] at hBoth
    exact (I.proper hBoth).elim

structure IdealBlocks (I : AnalyticNatIdeal) where
  cut : ℕ → ℕ
  cut_zero : cut 0 = 0
  strict_cut : StrictMono cut
  finite_whole : ∀ s : Set ℕ, I.small s → {i | Ico (cut i) (cut (i+1)) ⊆ s}.Finite

theorem exists_idealBlocks (I : AnalyticNatIdeal) : Nonempty (IdealBlocks I) := by
  classical
  let A := {x : Cantor | I.small (support x)}
  have hM : IsMeagre A := idealCodes_meagre I
  obtain ⟨C,hC,hCG,hCd⟩ := mem_residual.mp hM
  obtain ⟨U,hU,hUC⟩ := hCG.eq_iInter_nat
  have hUd (i : ℕ) : Dense (U i) := hCd.mono (hUC ▸ iInter_subset U i)
  let V (i : ℕ) := ⋂ j ∈ (Finset.range (i+1) : Set ℕ), U j
  have hV (i : ℕ) : IsOpen (V i) :=
    (Finset.range (i+1)).finite_toSet.isOpen_biInter (fun j _ => hU j)
  have hVd (i : ℕ) : Dense (V i) :=
    dense_biInter_of_isOpen (fun j _ => hU j)
      (Finset.range (i+1)).finite_toSet.countable (fun j _ => hUd j)
  choose w l hl hW using fun i n => finite_common_block (V i) (hV i) (hVd i) n
  let cut : ℕ → ℕ := Nat.rec 0 fun i n => n + l i n
  have ht (i : ℕ) : cut (i+1) = cut i + l i (cut i) := rfl
  have hs : StrictMono cut := strictMono_nat_of_lt_succ fun i => by rw [ht]; exact Nat.lt_add_of_pos_right (hl i _)
  refine ⟨⟨cut,rfl,hs,?_⟩⟩
  intro s hsI
  let B := {i | Ico (cut i) (cut (i+1)) ⊆ s}
  by_contra hi
  let g : Cantor := fun j => @decide (∃ i ∈ B,
    j ∈ Ico (cut i) (cut (i+1)) ∧ w i (cut i) (j - cut i) = true) (Classical.propDecidable _)
  have hgs : support g ⊆ s := by
    intro j hj
    simp only [support,mem_ofPred_eq,g,decide_eq_true_eq] at hj
    obtain ⟨i,hi,hj',_⟩ := hj
    exact hi hj'
  have hgI : I.small (support g) := I.mono _ _ hgs hsI
  have hgV (i : ℕ) (hiB : i ∈ B) : g ∈ V i := by
    apply hW i (cut i) g
    intro k hk
    have hin : cut i + k ∈ Ico (cut i) (cut (i+1)) := ⟨by omega,by rw [ht]; omega⟩
    cases hval : w i (cut i) k
    · simp only [g,decide_eq_false_iff_not]
      rintro ⟨j,hj,hj',hw⟩
      have he : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hj'.1)) hin.2
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hin.1)) hj'.2
      subst j
      simp only [Nat.add_sub_cancel_left,hval,Bool.false_eq_true] at hw
    · simp only [g,decide_eq_true_eq]
      exact ⟨i,hiB,hin,by simpa only [Nat.add_sub_cancel_left] using hval⟩
  have hCg : g ∈ C := by
    rw [hUC]
    apply mem_iInter.mpr
    intro j
    obtain ⟨i,hiB,hji⟩ := (show B.Infinite from hi).exists_notMem_finset (Finset.range j)
    exact mem_iInter.mp (mem_iInter.mp (hgV i hiB) j) (Finset.mem_range.mpr (by
      have hje : j ≤ i := Nat.le_of_not_gt fun h => hji (Finset.mem_range.mpr h)
      omega))
  exact (hC hCg) hgI

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.idealCodes_meagre
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_idealBlocks

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def project (S : Set ℕ) (x : Cantor) : S→Bool := fun i=>x i.val

def Small (I : AnalyticNatIdeal) (A : Set Cantor) : Prop :=
  ∃ S : Set ℕ,I.small S ∧ IsMeagre (project S '' A)

structure SmallWitness (I : AnalyticNatIdeal) (A : Set Cantor) where
  S : Set ℕ
  ideal : I.small S
  tests : ℕ→Set (S→Bool)
  open_test : ∀ n,IsOpen (tests n)
  dense_test : ∀ n,Dense (tests n)
  decreasing : Antitone tests
  avoid : Disjoint (project S '' A) (⋂ n,tests n)

theorem smallWitness_exists (I : AnalyticNatIdeal) {A : Set Cantor} (h : Small I A) :
    Nonempty (SmallWitness I A) := by
  obtain ⟨S,hS,hM⟩ := h
  obtain ⟨U,hU,gU,dU⟩ := mem_residual.mp hM
  obtain ⟨V,oV,rfl⟩ := gU.eq_iInter_nat
  let W (n : ℕ) := ⋂ k ∈ (Finset.range (n+1) : Set ℕ),V k
  have oW n : IsOpen (W n) := (Finset.range (n+1)).finite_toSet.isOpen_biInter fun j _=>oV j
  have dW n : Dense (W n) := dU.mono (fun _ hy=>mem_iInter.mpr
      (fun j=>mem_iInter.mpr fun _=>mem_iInter.mp hy j))
  have hW : Antitone W := fun n m hnm x hx=>mem_iInter.mpr fun k=>mem_iInter.mpr fun hk=>
    mem_iInter.mp (mem_iInter.mp hx k)
      (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hnm)))
  apply Nonempty.intro
  refine ⟨S,hS,W,oW,dW,hW,?_⟩
  refine disjoint_left.mpr fun x hA hW=>hU (mem_iInter.mpr fun j=>?_ ) hA
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hW j) j)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))

structure ForcingPattern (S : Set ℕ) (U : Set (S→Bool)) where
  sites : Finset ℕ
  bits : ℕ→Bool
  in_support : (↑sites : Set ℕ) ⊆ S
  forces : ∀ y : S→Bool,(∀ i : S,i.val∈sites→y i=bits i.val) → y∈U

theorem forcingPattern_exists (S : Set ℕ) (F : Finset ℕ) {U : Set (S→Bool)}
    (oU : IsOpen U) (dU : Dense U) :
    ∃ P : ForcingPattern S U,Disjoint P.sites F := by
  let E : Finset S := F.preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨D,hDE,a,hD⟩ := finite_pattern_away E oU dU
  let val (i : ℕ) := if h : i∈S then a ⟨i,h⟩ else false
  let sites := D.image Subtype.val
  refine ⟨⟨sites,val,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro y hy
    apply hD
    intro i hi
    have he := hy i (Finset.mem_image_of_mem Subtype.val hi)
    simpa [val,i.property] using he
  · refine Finset.disjoint_left.mpr fun i hi hf=>?_ 
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.disjoint_left.mp hDE hj (Finset.mem_preimage.mpr hf)

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

structure Cell (r : ℕ) where
  patterns : ∀ i : Fin (r+1), ForcingPattern (W i.val).S ((W i.val).tests r)

namespace Cell
def sites {r : ℕ} (C : Cell W r) : Finset ℕ := Finset.univ.biUnion (fun i=>(C.patterns i).sites)

theorem pattern_sites {r : ℕ} (C : Cell W r) (i : Fin (r+1)) :
    (C.patterns i).sites ⊆ C.sites W :=
  fun _ hk=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hk⟩

theorem exists_avoiding (r : ℕ) (F : Finset ℕ) :
    ∃ C : Cell W r,Disjoint (C.sites W) F := by
  choose C hC using fun i : Fin (r+1)=>
    forcingPattern_exists (W i.val).S F ((W i.val).open_test r) ((W i.val).dense_test r)
  refine ⟨⟨C⟩,Finset.disjoint_left.mpr fun i hi hF=>?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact Finset.disjoint_left.mp (hC j) hj hF

theorem sites_support {r : ℕ} (C : Cell W r) :
    (↑(C.sites W) : Set ℕ) ⊆ ⋃ n ∈ (Finset.range (r+1) : Set ℕ),(W n).S := by
  intro j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨Finset.mem_range.mpr i.isLt,
    (C.patterns i).in_support hi⟩⟩
end Cell

def pickedCell (r : ℕ) (F : Finset ℕ) : Cell W r := (Cell.exists_avoiding W r F).choose

def priorSites : ℕ→Finset ℕ :=
  Nat.rec ∅ fun n F=>F∪(pickedCell W (Nat.unpair n).1 F).sites W

def stageCell (n : ℕ) : Cell W (Nat.unpair n).1 := pickedCell W (Nat.unpair n).1 (priorSites W n)

theorem priorSites_succ (n : ℕ) : priorSites W (n+1)=priorSites W n ∪ (stageCell W n).sites W := rfl

theorem priorSites_mono : Monotone (priorSites W) := by
  apply monotone_nat_of_le_succ
  intro n i hi
  rw [priorSites_succ]
  exact Finset.mem_union_left _ hi

theorem stage_disjoint {n m : ℕ} (h : n<m) :
    Disjoint ((stageCell W n).sites W) ((stageCell W m).sites W) := by
  have hd := (Cell.exists_avoiding W (Nat.unpair m).1 (priorSites W m)).choose_spec
  apply hd.symm.mono_left
  intro i hi
  apply priorSites_mono W (Nat.succ_le_of_lt h)
  rw [priorSites_succ]
  exact Finset.mem_union_right _ hi

def cellFor (p : ℕ×ℕ) : Cell W p.1 :=
  (congrArg Prod.fst (Nat.unpair_pair p.1 p.2)) ▸ stageCell W (Nat.pair p.1 p.2)

theorem Cell.sites_cast {r r' : ℕ} (h : r=r') (C : Cell W r) :
    Cell.sites W (h ▸ C : Cell W r') = C.sites W := by subst r'; rfl

theorem cellFor_sites (p : ℕ×ℕ) :
    (cellFor W p).sites W=(stageCell W (Nat.pair p.1 p.2)).sites W :=
  Cell.sites_cast W _ _

theorem cells_disjoint {p q : ℕ×ℕ} (h : p≠q) :
    Disjoint ((cellFor W p).sites W) ((cellFor W q).sites W) := by
  rw [cellFor_sites,cellFor_sites]
  have he : Nat.pair p.1 p.2≠Nat.pair q.1 q.2 := Nat.pairEquiv.injective.ne h
  rcases lt_or_gt_of_ne he with hlt | hgt
  · exact stage_disjoint W hlt
  · exact (stage_disjoint W hgt).symm

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.smallWitness_exists
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.cells_disjoint

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows)
open scoped Classical Topology
noncomputable section

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

private theorem ideal_finiteUnion (F : Finset ℕ) (S : ℕ→Set ℕ) (h : ∀ i,I.small (S i)) :
    I.small (⋃ n ∈ (↑F : Set ℕ),S n) := by
  induction F using Finset.induction_on with
  | empty => simpa using I.finite ∅ finite_empty
  | insert n F hn ih =>
    have e : (⋃ j ∈ (↑(insert n F) : Set ℕ),S j)=S n ∪ ⋃ j∈(↑F : Set ℕ),S j := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨hj,hS⟩ := mem_iUnion.mp hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hS
        · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hS⟩⟩)
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          obtain ⟨hj,hs⟩ := mem_iUnion.mp hj
          exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hj,hs⟩⟩
    rw [e]
    exact I.union _ _ (h n) ih

def cellUnion (D : Set (ℕ×ℕ)) : Set ℕ := ⋃ p∈D,(↑((cellFor W p).sites W) : Set ℕ)

theorem cellUnion_small_of_bounded {D : Set (ℕ×ℕ)} (hD : FiniteRows D) :
    I.small (cellUnion W D) := by
  obtain ⟨n,hn⟩ := hD
  apply I.mono _ _ ?_ (ideal_finiteUnion (Finset.range n) (fun i=>(W i).S) (fun i=>(W i).ideal))
  intro j hj
  obtain ⟨p,hp⟩ := mem_iUnion.mp hj
  obtain ⟨hp,hj⟩ := mem_iUnion.mp hp
  obtain ⟨l,hl⟩ := mem_iUnion.mp (Cell.sites_support W _ hj)
  obtain ⟨hl,hkl⟩ := mem_iUnion.mp hl
  exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans_lt (hn p hp)),hkl⟩⟩

theorem cell_site_unique (p q : ℕ×ℕ) (j : ℕ)
    (hp : j∈(cellFor W p).sites W) (hq : j∈(cellFor W q).sites W) : p=q := by
  by_contra h
  exact Finset.disjoint_left.mp (cells_disjoint W h) hp hq

theorem high_cell_avoids_finite {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D)
    (L : Finset ℕ) (n : ℕ) :
    ∃ p∈D,n≤p.1 ∧ Disjoint L ((cellFor W p).sites W) := by
  let r (j : ℕ) : ℕ :=
    if h : ∃ p : ℕ×ℕ,j∈(cellFor W p).sites W then h.choose.1 else 0
  let k := max n (L.sup r+1)
  have he : ∃ p∈D,k≤p.1 := by
    by_contra! h
    exact hD ⟨k,h⟩
  obtain ⟨p,hp,hp'⟩ := he
  refine ⟨p,hp,(le_max_left _ _).trans hp',Finset.disjoint_left.mpr fun j hj hcell=>?_⟩
  have hExists : ∃ q : ℕ×ℕ,j∈(cellFor W q).sites W := ⟨p,hcell⟩
  have heq := cell_site_unique W p hExists.choose j hcell hExists.choose_spec
  have hle := Finset.le_sup (f:=r) hj
  have hr : r j=hExists.choose.1 := dite_eq_left hExists
  rw [hr,←heq] at hle
  exact Nat.not_succ_le_self _ ((le_max_right _ _).trans (hp'.trans hle))

def cellReadSet {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (_hp : p∈D) (n : Fin (p.1+1)) :
    Set (cellUnion W D→Bool) :=
  let P := (cellFor W p).patterns n
  {z | ∀ i : cellUnion W D,i.val∈P.sites → z i=P.bits i.val}

theorem cellReadSet_open {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (hp : p∈D) (n : Fin (p.1+1)) :
    IsOpen (cellReadSet W hp n) := by
  let P := (cellFor W p).patterns n
  let F := P.sites.preimage (Subtype.val : cellUnion W D→ℕ) Subtype.val_injective.injOn
  have he : cellReadSet W hp n = (F : Set (cellUnion W D)).pi (fun j=>{P.bits j.val}) := by
    ext z
    change (∀ i : cellUnion W D,i.val∈P.sites→z i=P.bits i.val) ↔ _
    exact ⟨fun h i hi=>h i (Finset.mem_preimage.mp hi),
      fun h i hi=>h i (Finset.mem_preimage.mpr hi)⟩
  rw [he]
  exact isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _

def readHigh (D : Set (ℕ×ℕ)) (n k : ℕ) : Set (cellUnion W D→Bool) :=
  ⋃ p : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1},
    cellReadSet W p.property.1 ⟨n,Nat.lt_succ_of_le p.property.2.1⟩

theorem readHigh_open (D : Set (ℕ×ℕ)) (n k : ℕ) : IsOpen (readHigh W D n k) :=
  isOpen_iUnion fun _=>cellReadSet_open W _ _

theorem readHigh_dense {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) (n k : ℕ) :
    Dense (readHigh W D n k) := by
  apply dense_iff_inter_open.mpr
  intro U oU hU
  obtain ⟨x,hx⟩ := hU
  obtain ⟨L,V,oV,hV⟩ := isOpen_pi_iff.mp oU x hx
  let L' := L.image (Subtype.val : cellUnion W D→ℕ)
  obtain ⟨p,hp,hbound,havoid⟩ := high_cell_avoids_finite W hD L' (max n k)
  let pp : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1} :=
    ⟨p,hp,(le_max_left n k).trans hbound,(le_max_right n k).trans hbound⟩
  let j : Fin (p.1+1) := ⟨n,Nat.lt_succ_of_le pp.property.2.1⟩
  let P := (cellFor W p).patterns j
  let z (i : cellUnion W D) := if i.val∈P.sites then P.bits i.val else x i
  have hJ : z∈(L : Set (cellUnion W D)).pi V := by
    intro i hi
    have hn : i.val∉P.sites := fun hh=>
      Finset.disjoint_left.mp havoid (Finset.mem_image_of_mem _ hi) (Cell.pattern_sites W _ j hh)
    simpa [z,hn] using (oV i hi).2
  refine ⟨z,hV hJ,mem_iUnion.mpr ⟨pp,?_⟩⟩
  exact fun i hi=>ite_eq_left hi

theorem cellUnion_not_small_of_unbounded (hA : ¬ Small I (⋃ n,A n))
    {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) :
    ¬ I.small (cellUnion W D) := by
  intro hc
  let Z := cellUnion W D
  have hn : ¬ IsMeagre (project Z '' ⋃ n,A n) := fun hm=>hA ⟨Z,hc,hm⟩
  have hr : (⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k) ∈ residual (Z→Bool) :=
    countable_iInter_mem.mpr fun n=>countable_iInter_mem.mpr fun k=>
      residual_of_dense_open (readHigh_open W D n k) (readHigh_dense W hD n k)
  have hMeet : ((project Z '' ⋃ n,A n) ∩ ⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k).Nonempty := by
    by_contra h
    apply hn
    change (project Z '' ⋃ n,A n)ᶜ ∈ residual _
    exact mem_of_superset hr (fun y hy hA=>h ⟨y,hA,hy⟩)
  obtain ⟨y,⟨x,hx,rfl⟩,hAll⟩ := hMeet
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  apply (disjoint_left.mp (W n).avoid) (mem_image_of_mem _ hn)
  apply mem_iInter.mpr
  intro k
  have hk := mem_iInter.mp (mem_iInter.mp hAll n) k
  obtain ⟨p,hp⟩ := mem_iUnion.mp hk
  let j : Fin (p.val.1+1) := ⟨n,Nat.lt_succ_of_le p.property.2.1⟩
  let P := (cellFor W p.val).patterns j
  refine (W n).decreasing p.property.2.2 (P.forces (project (W n).S x) ?_)
  intro i hi
  have hZ : i.val∈Z := mem_iUnion.mpr ⟨p.val,mem_iUnion.mpr ⟨p.property.1,
    Cell.pattern_sites W _ j hi⟩⟩
  exact hp ⟨i.val,hZ⟩ hi

theorem cellUnion_exact (hA : ¬ Small I (⋃ n,A n)) (D : Set (ℕ×ℕ)) :
    FiniteRows D ↔ I.small (cellUnion W D) :=
  ⟨cellUnion_small_of_bounded W,fun h=> Classical.byContradiction fun hD=>
    cellUnion_not_small_of_unbounded W hA hD h⟩

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.cellUnion_exact

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows)
open scoped Classical Topology
noncomputable section

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

def completeCellIndex (i : ℕ) : ℕ×ℕ :=
  if h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W then h.choose else (i,0)

theorem completeCellIndex_actual {i : ℕ} {p : ℕ×ℕ} (h : i∈(cellFor W p).sites W) :
    completeCellIndex W i=p := by
  have h' : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W := ⟨p,h⟩
  rw [completeCellIndex,dite_eq_left h']
  exact cell_site_unique W _ _ i h'.choose_spec h

theorem completeCellIndex_finite (p : ℕ×ℕ) :
    ((completeCellIndex W) ⁻¹' {p}).Finite := by
  refine ((cellFor W p).sites W).finite_toSet.union (finite_singleton p.1) |>.subset ?_
  intro i hi
  have he : completeCellIndex W i=p := hi
  by_cases h : ∃ q : ℕ×ℕ,i∈(cellFor W q).sites W
  · rw [completeCellIndex,dite_eq_left h] at he
    exact Or.inl (he ▸ h.choose_spec)
  · rw [completeCellIndex,dite_eq_right h] at he
    exact Or.inr (congrArg Prod.fst he)

theorem cellUnion_sub_preimage (D : Set (ℕ×ℕ)) :
    cellUnion W D ⊆ completeCellIndex W ⁻¹' D := by
  intro i hi
  obtain ⟨p,hp⟩ := mem_iUnion.mp hi
  obtain ⟨hp,hi⟩ := mem_iUnion.mp hp
  change completeCellIndex W i∈D
  rwa [completeCellIndex_actual W hi]

theorem completeCellIndex_preimage_cover (D : Set (ℕ×ℕ)) :
    completeCellIndex W ⁻¹' D ⊆ cellUnion W D ∪ {i | (i,0)∈D} := by
  intro i hi
  change completeCellIndex W i∈D at hi
  by_cases h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W
  · rw [completeCellIndex,dite_eq_left h] at hi
    exact Or.inl (mem_iUnion.mpr ⟨h.choose,mem_iUnion.mpr ⟨hi,h.choose_spec⟩⟩)
  · rw [completeCellIndex,dite_eq_right h] at hi
    exact Or.inr hi

theorem completeCellIndex_RK (hA : ¬ Small I (⋃ n,A n)) :
    RKRowMap I (completeCellIndex W) := by
  intro D
  constructor
  · intro hD
    have hC := (cellUnion_exact W hA D).mp hD
    obtain ⟨n,hn⟩ := hD
    have hm : {i : ℕ | (i,0)∈D}.Finite :=
      (Set.finite_Iio n).subset fun i hi=>hn (i,0) hi
    exact I.mono _ _ (completeCellIndex_preimage_cover W D) (I.union _ _ hC (I.finite _ hm))
  · intro h
    exact (cellUnion_exact W hA D).mpr (I.mono _ _ (cellUnion_sub_preimage W D) h)

theorem small_union_or_rk (I : AnalyticNatIdeal)
    (A : ℕ→Set Cantor) (hA : ∀ n,Small I (A n)) :
    Small I (⋃ n,A n) ∨ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r ∧ ∀ p, (r ⁻¹' {p}).Finite := by
  by_cases h : Small I (⋃ n,A n)
  · exact Or.inl h
  · let W := fun n=>(smallWitness_exists I (hA n)).some
    exact Or.inr ⟨completeCellIndex W,completeCellIndex_RK W h,completeCellIndex_finite W⟩

def PIdeal (I : AnalyticNatIdeal) : Prop :=
  ∀ S : ℕ→Set ℕ,(∀ n,I.small (S n)) → ∃ T : Set ℕ,I.small T ∧ ∀ n,(S n\T).Finite

theorem rkRowMap_not_pIdeal (I : AnalyticNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    ¬ PIdeal I := by
  intro hP
  let S (n : ℕ) := r ⁻¹' {p : ℕ×ℕ | p.1=n}
  have hs (n : ℕ) : I.small (S n) :=
    (hr _).mp ⟨n+1,fun p hp=>(show p.1=n from hp).symm ▸ Nat.lt_succ_self n⟩
  obtain ⟨T,hT,hrest⟩ := hP S hs
  have exists_col (n : ℕ) : ∃ m : ℕ, ∀ i : ℕ,r i=(n,m) → i∈T := by
    let bad := (fun i : ℕ=>(r i).2) '' (S n\T)
    have hBad : bad.Finite := (hrest n).image _
    obtain ⟨k,hk⟩ := hBad.bddAbove
    refine ⟨k+1,fun i hi=>?_⟩
    by_contra h
    have hb : k+1∈bad := ⟨i,⟨congrArg Prod.fst hi,h⟩,congrArg Prod.snd hi⟩
    exact Nat.not_succ_le_self _ (hk hb)
  choose m hm using exists_col
  let D : Set (ℕ×ℕ) := range (fun n : ℕ=>(n,m n))
  have hDT : r ⁻¹' D⊆T := by
    intro i hi
    obtain ⟨n,hn⟩ := hi
    exact hm n i hn.symm
  obtain ⟨n,hn⟩ := (hr D).mpr (I.mono _ _ hDT hT)
  exact Nat.lt_irrefl n (hn (n,m n) (mem_range_self n))

theorem small_iUnion_of_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) (A : ℕ→Set Cantor)
    (hA : ∀ n,Small I (A n)) : Small I (⋃ n,A n) := by
  rcases small_union_or_rk I A hA with hs | ⟨r,hr,_⟩
  · exact hs
  · exact (rkRowMap_not_pIdeal I hr hI).elim

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.small_union_or_rk
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rkRowMap_not_pIdeal

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def encodeSet (S : Set ℕ) : Cantor := fun i=>decide (i∈S)
@[simp] theorem support_encodeSet (S : Set ℕ) : support (encodeSet S)=S := by
  ext i
  simp [support,encodeSet]

theorem encode_support (a : Cantor) : encodeSet (support a)=a := by
  funext i
  cases h : a i <;> simp [encodeSet,support,h]

def tailCut (n : ℕ) (a : Cantor) : Cantor := fun i=>if i<n then false else a i
theorem tailCut_support (n : ℕ) (a : Cantor) : support (tailCut n a)=support a∩Ici n := by
  ext i
  by_cases h : i<n <;> simp [support,tailCut,h,not_le.mpr,not_lt.mp]

theorem tailCut_continuous (n : ℕ) : Continuous (tailCut n) := by
  apply continuous_pi
  intro i
  by_cases h : i<n
  · simpa [tailCut,h] using (continuous_const : Continuous (fun _ : Cantor=>false))
  · simpa [tailCut,h] using (continuous_apply i : Continuous (fun x : Cantor=>x i))

theorem project_continuous (S : Set ℕ) : Continuous (project S) :=
  continuous_pi fun i=>continuous_apply i.val

theorem small_mono {I : AnalyticNatIdeal} {A B : Set Cantor} (h : A⊆B) (hB : Small I B) :
    Small I A := by
  obtain ⟨S,hS,hM⟩ := hB
  exact ⟨S,hS,hM.mono (image_mono h)⟩

def togglePrefix {S : Set ℕ} {n : ℕ} (a : Fin n→Bool) : (S→Bool) ≃ₜ (S→Bool) where
  toFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  invFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  left_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  right_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
  continuous_invFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))

theorem small_of_truncated {I : AnalyticNatIdeal} (n : ℕ) (A : Set Cantor)
    (h : Small I (tailCut n '' A)) : Small I A := by
  obtain ⟨S,hS,hM⟩ := h
  let Z := project S '' (tailCut n '' A)
  let W := ⋃ a : Fin n→Bool,(togglePrefix (S:=S) a) '' Z
  have hW : IsMeagre W := isMeagre_iUnion (fun a=>(togglePrefix (S:=S) a).isInducing.isMeagre_image hM)
  refine ⟨S,hS,hW.mono ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine mem_iUnion.mpr ⟨fun i=>x i.val,project S (tailCut n x),⟨tailCut n x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  funext i
  by_cases h : i.val<n
  · cases b : x i.val <;> simp [togglePrefix,project,tailCut,h,b]
  · simp [togglePrefix,project,tailCut,h]

def Hereditary (K : Set Cantor) : Prop :=
  ∀ ⦃x y : Cantor⦄,support x⊆support y → y∈K → x∈K

def Absorbs (I : AnalyticNatIdeal) (K : Set Cantor) : Prop :=
  ∀ S : Set ℕ,I.small S → ∃ n : ℕ,encodeSet (S∩Ici n)∈K

def BigCompact (I : AnalyticNatIdeal) (K : Set Cantor) : Prop :=
  IsCompact K ∧ Hereditary K ∧ Absorbs I K

theorem nonsmall_iff_absorbs (I : AnalyticNatIdeal) {K : Set Cantor}
    (cK : IsCompact K) (hK : Hereditary K) : ¬Small I K ↔ Absorbs I K := by
  constructor
  · intro h S hS
    let J := project S '' K
    have nc : ¬IsMeagre J := fun hM=>h ⟨S,hS,hM⟩
    have cJ : IsClosed J := (cK.image (project_continuous S)).isClosed
    have ne : (interior J).Nonempty := by
      by_contra hne
      exact nc ((cJ.isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp hne)).isMeagre)
    obtain ⟨v,hv⟩ := ne
    obtain ⟨F,V,oV,hV⟩ := isOpen_pi_iff.mp isOpen_interior v hv
    let n := F.sup (fun i : S=>i.val)+1
    let w (i : S) := if i.val<n then v i else true
    have hF : ∀ i∈F,i.val<n := fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=fun i : S=>i.val) hi)
    have hw : w∈(F : Set S).pi V := fun i hi=>by simpa [w,hF i hi] using (oV i hi).2
    have hwJ : w∈J := interior_subset (hV hw)
    obtain ⟨b,hb,hEq⟩ := hwJ
    refine ⟨n,hK ?_ hb⟩
    rw [support_encodeSet]
    rintro i ⟨hi,hn⟩
    have e : b i=w ⟨i,hi⟩ := congrFun hEq ⟨i,hi⟩
    exact e.trans (ite_eq_right (not_lt.mpr hn))
  · intro h
    rintro ⟨S,hS,hM⟩
    obtain ⟨n,hn⟩ := h S hS
    let F := (Finset.range n).preimage (Subtype.val : S→ℕ) Subtype.val_injective.injOn
    let V : Set (S→Bool) := (F : Set S).pi (fun _=>{false})
    have oV : IsOpen V := isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _
    have vV : V.Nonempty := ⟨fun _=>false,fun _ _=>mem_singleton _⟩
    apply not_isMeagre_of_isOpen oV vV (hM.mono ?_)
    intro w hw
    let x : Cantor := fun i=>if h : i∈S then w ⟨i,h⟩ else false
    have hX : support x⊆support (encodeSet (S∩Ici n)) := by
      rw [support_encodeSet]
      intro i hi
      by_cases hS' : i∈S
      · refine ⟨hS',?_⟩
        change n ≤ i
        apply not_lt.mp
        intro hlt
        have hf : (⟨i,hS'⟩ : S)∈F := Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)
        have he : w ⟨i,hS'⟩=false := hw ⟨i,hS'⟩ hf
        have he' : x i=false := (dite_eq_left hS').trans he
        exact Bool.false_ne_true (he'.symm.trans hi)
      · exact (Bool.false_ne_true ((dite_eq_right hS' : x i=false).symm.trans hi)).elim
    have hxK := hK hX hn
    exact ⟨x,hxK,funext fun i=>dite_eq_left i.property⟩

def hereditaryHull (A : Set Cantor) : Set Cantor := {x | ∃ y∈A,support x⊆support y}

theorem hereditaryHull_mono {A B : Set Cantor} (h : A⊆B) : hereditaryHull A⊆hereditaryHull B :=
  fun _ ⟨y,hy,hxy⟩=>⟨y,h hy,hxy⟩

theorem subset_hereditaryHull (A : Set Cantor) : A⊆hereditaryHull A :=
  fun x hx=>⟨x,hx,Subset.rfl⟩

theorem hereditary_hereditaryHull (A : Set Cantor) : Hereditary (hereditaryHull A) :=
  by
    intro x y hxy hY
    obtain ⟨z,hz,hyz⟩ := hY
    exact ⟨z,hz,hxy.trans hyz⟩

theorem closure_hereditary {K : Set Cantor} (hK : Hereditary K) : Hereditary (closure K) := by
  intro x y hx hy
  let f (a : Cantor) (i : ℕ) := x i && a i
  have hf : Continuous f := continuous_pi fun i=>
    (continuous_of_discreteTopology (f:=fun b : Bool=>x i && b)).comp (continuous_apply i)
  have hm : f '' K⊆K := by
    rintro _ ⟨a,ha,rfl⟩
    refine hK (show support (f a)⊆support a from ?_) ha
    intro i hi
    exact (Bool.and_eq_true_iff.mp hi).2
  have he : f y=x := by
    funext i
    by_cases h : x i=true
    · have hy' := hx h
      simpa [f,h] using (show y i=true from hy')
    · have he : x i=false := Bool.eq_false_iff.mpr h
      simp [f,he]
  exact he ▸ closure_mono hm (image_closure_subset_closure_image hf (mem_image_of_mem f hy))

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.small_of_truncated
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.nonsmall_iff_absorbs
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.closure_hereditary

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Chapter4.AnalyticBaire (PrefixWord firstWord wordCylinder wordCylinder_first)
open PolishOrbitObstruction (wordCylinder_open)
open scoped Classical Topology
noncomputable section

def NoRK (I : AnalyticNatIdeal) := ¬ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r

theorem small_empty (I : AnalyticNatIdeal) : Small I ∅ :=
  ⟨∅,I.finite _ finite_empty,by rw [image_empty]; exact IsMeagre.empty⟩

theorem small_iUnion_countable {J : Type*} [Countable J] (I : AnalyticNatIdeal) (hI : NoRK I)
    (A : J→Set Cantor) (hA : ∀ j,Small I (A j)) : Small I (⋃ j,A j) := by
  rcases isEmpty_or_nonempty J with hm | hm
  · rw [iUnion_of_empty]
    exact small_empty I
  · let : Nonempty J := hm
    obtain ⟨e,he⟩ := exists_surjective_nat J
    have hEq : (⋃ j,A j) = ⋃ n,A (e n) := by rw [he.iUnion_comp]
    rw [hEq]
    rcases small_union_or_rk I (A ∘ e) (fun n=>hA (e n)) with hs | ⟨r,hr,_⟩
    · exact hs
    · exact (hI ⟨r,hr⟩).elim

theorem small_union (I : AnalyticNatIdeal) (hI : NoRK I) {A B : Set Cantor}
    (hA : Small I A) (hB : Small I B) : Small I (A∪B) := by
  let C (b : Bool) := if b then A else B
  have hEq : (⋃ b : Bool,C b)=A∪B := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨true,hx⟩
      · exact mem_iUnion.mpr ⟨false,hx⟩
  rw [←hEq]
  exact small_iUnion_countable I hI C (fun b=>by cases b <;> assumption)

def idealTape (I : AnalyticNatIdeal) : Set Cantor := {x | I.small (support x)}

theorem idealTape_nonsmall (I : AnalyticNatIdeal) : ¬Small I (idealTape I) := by
  rintro ⟨S,hS,hM⟩
  have he : project S '' idealTape I=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      let y : Cantor := fun i=>if h : i∈S then x ⟨i,h⟩ else false
      have hy : support y⊆S := by
        intro i hi
        by_contra hn
        exact Bool.false_ne_true ((dite_eq_right hn : y i=false).symm.trans hi)
      exact ⟨y,I.mono _ _ hy hS,funext fun i=>dite_eq_left i.property⟩
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (he ▸ hM)

theorem wordCylinder_basis_inside {U : Set (ℕ→ℕ)} (oU : IsOpen U) {x : ℕ→ℕ} (hx : x∈U) :
    ∃ p : PrefixWord,x∈wordCylinder p ∧ wordCylinder p⊆U := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hx oU
  let p : PrefixWord := ⟨n,fun i=>y i.val⟩
  exact ⟨p,fun i=>hy i.val i.isLt,fun z hz=>hsub (fun i hi=>hz ⟨i,hi⟩)⟩

theorem exists_cofinal_bigCompacts (I : AnalyticNatIdeal) (hI : NoRK I) :
    ∃ K : ℕ→Set Cantor,(∀ i,BigCompact I (K i)) ∧
      (∀ L : Set Cantor,BigCompact I L→∃ i,K i⊆L) := by
  let : PolishSpace Cantor := PolishSpace.mk
  have hfSet : AnalyticSet (idealTape I) := I.analytic
  rw [AnalyticSet] at hfSet
  have hn : idealTape I≠∅ := fun h=>idealTape_nonsmall I (h.symm ▸ small_empty I)
  obtain ⟨f,hf,rf⟩ := hfSet.resolve_left hn
  let B := {p : PrefixWord | Small I (f '' wordCylinder p)}
  let C : Set (ℕ→ℕ) := (⋃ p : B,wordCylinder p.val)ᶜ
  have cC : IsClosed C := (isOpen_iUnion fun p : B=>wordCylinder_open p.val).isClosed_compl
  have hRemoved : Small I (f '' Cᶜ) := by
    change Small I (f '' (⋃ p : B,wordCylinder p.val)ᶜᶜ)
    rw [compl_compl,image_iUnion]
    exact small_iUnion_countable I hI _ (fun p : B=>p.property)
  have live (p : PrefixWord) (h : (C∩wordCylinder p).Nonempty) :
      ¬Small I (f '' (C∩wordCylinder p)) := by
    intro hh
    have hfSub : f '' wordCylinder p ⊆ f '' (C∩wordCylinder p) ∪ f '' Cᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases hc : x∈C
      · exact Or.inl ⟨x,⟨hc,hx⟩,rfl⟩
      · exact Or.inr ⟨x,hc,rfl⟩
    have hp : p∈B := small_mono hfSub (small_union I hI hh hRemoved)
    obtain ⟨x,hxC,hxp⟩ := h
    exact hxC (mem_iUnion.mpr ⟨⟨p,hp⟩,hxp⟩)
  have lC : C.Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    exact idealTape_nonsmall I (by rwa [he,compl_empty,image_univ,rf] at hRemoved)
  let J := {p : PrefixWord | (C∩wordCylinder p).Nonempty} × ℕ
  let : Nonempty J := ⟨⟨firstWord,by
    change (C∩wordCylinder firstWord).Nonempty
    rwa [wordCylinder_first,inter_univ]⟩,0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let L (j : J) := closure (hereditaryHull (tailCut j.2 '' (f '' (C∩wordCylinder j.1.val))))
  have big (j : J) : BigCompact I (L j) := by
    have cL : IsCompact (L j) := isClosed_closure.isCompact
    have hL : Hereditary (L j) := closure_hereditary (hereditary_hereditaryHull _)
    have hN : ¬Small I (L j) := fun h=>
      live j.1.val j.1.property (small_of_truncated j.2 _
        (small_mono ((subset_hereditaryHull _).trans subset_closure) h))
    exact ⟨cL,hL,(nonsmall_iff_absorbs I cL hL).mp hN⟩
  refine ⟨L ∘ e,fun i=>big (e i),?_⟩
  intro K hK
  let : PolishSpace C := cC.polishSpace
  let : Nonempty C := lC.to_subtype
  let E (n : ℕ) : Set C := {x | tailCut n (f x.val)∈K}
  have cE (n : ℕ) : IsClosed (E n) :=
    hK.1.isClosed.preimage ((tailCut_continuous n).comp (hf.comp continuous_subtype_val))
  have Ecover : ⋃ n,E n=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      have hfx : f x.val∈idealTape I := rf ▸ mem_range_self x.val
      obtain ⟨n,hn⟩ := hK.2.2 (support (f x.val)) hfx
      have heq : encodeSet (support (f x.val)∩Ici n)=tailCut n (f x.val) := by
        rw [←tailCut_support,encode_support]
      have hEn : x∈E n := by change tailCut n (f x.val)∈K; rwa [←heq]
      exact mem_iUnion.mpr ⟨n,hEn⟩
  have lE : ∃ n,(interior (E n)).Nonempty := by
    by_contra! h
    have hm : IsMeagre (⋃ n,E n) := isMeagre_iUnion fun n=>
      ((cE n).isNowhereDense_iff.mpr (h n)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (Ecover ▸ hm)
  obtain ⟨n,x,hx⟩ := lE
  obtain ⟨U,oU,hU⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (E n)))
  have hxU : x.val∈U := by
    change x∈Subtype.val ⁻¹' U
    rwa [hU]
  obtain ⟨p,hxp,hpU⟩ := wordCylinder_basis_inside oU hxU
  let j : J := (⟨p,⟨x.val,x.property,hxp⟩⟩,n)
  obtain ⟨i,hi⟩ := he j
  refine ⟨i,?_⟩
  change L (e i)⊆K
  rw [hi]
  apply closure_minimal _ hK.1.isClosed
  rintro y ⟨z,⟨_,⟨a,⟨haC,hap⟩,rfl⟩,rfl⟩,hyz⟩
  apply hK.2.1 hyz
  have haU : (⟨a,haC⟩ : C)∈Subtype.val ⁻¹' U := hpU hap
  have hEm : (⟨a,haC⟩ : C)∈interior (E n) := hU ▸ haU
  exact (show (⟨a,haC⟩ : C)∈E n from interior_subset hEm)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_cofinal_bigCompacts

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def bitJoin (a b : Cantor) : Cantor := fun i=>a i || b i
theorem bitJoin_continuous : Continuous (fun q : Cantor×Cantor=>bitJoin q.1 q.2) := by
  apply continuous_pi
  intro i
  let f : Bool×Bool→Bool := fun q=>q.1 || q.2
  have hf : Continuous f := continuous_of_discreteTopology
  have hx : Continuous (fun q : Cantor×Cantor=>q.1 i) := (continuous_apply i).comp continuous_fst
  have hy : Continuous (fun q : Cantor×Cantor=>q.2 i) := (continuous_apply i).comp continuous_snd
  exact hf.comp (hx.prodMk hy)

@[simp] theorem support_bitJoin (a b : Cantor) : support (bitJoin a b)=support a∪support b := by
  ext i
  simp [support,bitJoin,Bool.or_eq_true]
theorem bitJoin_self (a : Cantor) : bitJoin a a=a := by funext i; simp [bitJoin]
theorem support_inj : Function.Injective support := by
  intro a b h
  simpa only [encode_support] using congrArg encodeSet h
theorem tailCut_join (n : ℕ) (a b : Cantor) :
    bitJoin (tailCut n a) (tailCut n b)=tailCut n (bitJoin a b) := by
  funext i
  by_cases hi : i<n <;> simp [bitJoin,tailCut,hi]
theorem tailCut_encode (n : ℕ) (S : Set ℕ) : tailCut n (encodeSet S)=encodeSet (S∩Ici n) := by
  apply support_inj
  rw [tailCut_support,support_encodeSet,support_encodeSet]

namespace BigCompact

theorem inter {I : AnalyticNatIdeal} {K L : Set Cantor} (hK : BigCompact I K) (hL : BigCompact I L) :
    BigCompact I (K∩L) := by
  refine ⟨hK.1.inter_right hL.1.isClosed,?hHer,?_⟩
  case hHer =>
    intro x y h hY
    exact ⟨hK.2.1 h hY.1,hL.2.1 h hY.2⟩
  intro S hS
  obtain ⟨n,hn⟩ := hK.2.2 S hS
  obtain ⟨m,hm⟩ := hL.2.2 S hS
  refine ⟨max n m,⟨hK.2.1 ?_ hn,hL.2.1 ?_ hm⟩⟩
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_left _ _))
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_right _ _))

theorem tail_image {I : AnalyticNatIdeal} {K : Set Cantor} (hK : BigCompact I K) (n : ℕ) :
    BigCompact I (tailCut n '' K) := by
  refine ⟨hK.1.image (tailCut_continuous n),?_,?_⟩
  · rintro x _ hxy ⟨a,ha,rfl⟩
    have hxa : support x⊆support a := hxy.trans (by rw [tailCut_support]; exact inter_subset_left)
    have fix : tailCut n x=x := by
      apply support_inj
      rw [tailCut_support]
      refine inter_eq_left.mpr (hxy.trans ?_)
      rw [tailCut_support]
      exact inter_subset_right
    exact ⟨x,hK.2.1 hxa ha,fix⟩
  · intro S hS
    obtain ⟨m,hm⟩ := hK.2.2 S hS
    refine ⟨max m n,encodeSet (S∩Ici m),hm,?_⟩
    rw [tailCut_encode,inter_assoc,Ici_inter_Ici]
end BigCompact

theorem smaller_pair_closed (I : AnalyticNatIdeal) (hNo : NoRK I)
    {K : Set Cantor} (hK : BigCompact I K) :
    ∃ L : Set Cantor,BigCompact I L ∧ ∀ x∈L,∀ y∈L,bitJoin x y∈K := by
  obtain ⟨B,bB,cof⟩ := exists_cofinal_bigCompacts I hNo
  let E (n : ℕ) (x : Cantor) : Set Cantor := {y | tailCut n (bitJoin x y)∈K}
  have cE (n : ℕ) (x : Cantor) : IsClosed (E n x) := hK.1.isClosed.preimage
    ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_const.prodMk continuous_id)))
  have hE (n : ℕ) (x : Cantor) : Hereditary (E n x) := by
    intro y z h hZ
    apply hK.2.1 _ hZ
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_right _ h)
  have absorbSections (x : Cantor) (hx : x∈idealTape I) : idealTape I ⊆ ⋃ n,E n x := by
    intro y hy
    obtain ⟨n,hn⟩ := hK.2.2 (support x∪support y) (I.union _ _ hx hy)
    have he : encodeSet ((support x∪support y)∩Ici n)=tailCut n (bitJoin x y) := by
      rw [←support_bitJoin,←tailCut_support,encode_support]
    exact mem_iUnion.mpr ⟨n,(show tailCut n (bitJoin x y)∈K from he ▸ hn)⟩
  let D (n i : ℕ) : Set Cantor := {x | B i ⊆ E n x}
  have cD (n i : ℕ) : IsClosed (D n i) := by
    have he : D n i = ⋂ a : B i,{x | tailCut n (bitJoin x a.val)∈K} := by
      ext x
      constructor
      · intro h
        exact mem_iInter.mpr fun a=>h a.property
      · intro h y hy
        exact mem_iInter.mp h ⟨y,hy⟩
    rw [he]
    exact isClosed_iInter fun a=>hK.1.isClosed.preimage
      ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_id.prodMk continuous_const)))
  have hD (n i : ℕ) : Hereditary (D n i) := by
    intro x y h hy a ha
    have hh := hy ha
    apply hK.2.1 _ hh
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_left _ h)
  have covers : idealTape I ⊆ ⋃ p : ℕ×ℕ,D p.1 p.2 := by
    intro x hx
    have hn : ∃ n,¬Small I (E n x) := by
      by_contra! h
      exact idealTape_nonsmall I (small_mono (absorbSections x hx)
        (small_iUnion_countable I hNo (fun n=>E n x) h))
    obtain ⟨n,hn⟩ := hn
    have hbig : BigCompact I (E n x) := ⟨(cE n x).isCompact,hE n x,
      (nonsmall_iff_absorbs I (cE n x).isCompact (hE n x)).mp hn⟩
    obtain ⟨i,hi⟩ := cof _ hbig
    exact mem_iUnion.mpr ⟨(n,i),hi⟩
  have hp : ∃ p : ℕ×ℕ,¬Small I (D p.1 p.2) := by
    by_contra! h
    exact idealTape_nonsmall I (small_mono covers
      (small_iUnion_countable I hNo (fun p : ℕ×ℕ=>D p.1 p.2) h))
  obtain ⟨⟨n,i⟩,hp⟩ := hp
  have dbig : BigCompact I (D n i) :=
    ⟨(cD n i).isCompact,hD n i,(nonsmall_iff_absorbs I (cD n i).isCompact (hD n i)).mp hp⟩
  let L := D n i∩B i
  have hL : BigCompact I L := dbig.inter (bB i)
  refine ⟨tailCut n '' L,hL.tail_image n,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (tailCut_join n x y).symm ▸ (hx.1 hy.2)

structure DyadicBank (I : AnalyticNatIdeal) where
  cells : ℕ→Set Cantor
  big : ∀ n,BigCompact I (cells n)
  zero : cells 0=univ
  descending : Antitone cells
  triple : ∀ n,∀ x∈cells (n+1),∀ y∈cells (n+1),∀ z∈cells (n+1),
    bitJoin (bitJoin x y) z∈cells n
  cofinal : ∀ L : Set Cantor,BigCompact I L → ∃ n,cells n⊆L

theorem exists_dyadicBank (I : AnalyticNatIdeal) (hNo : NoRK I) : Nonempty (DyadicBank I) := by
  obtain ⟨B,hB,cof⟩ := exists_cofinal_bigCompacts I hNo
  have root : BigCompact I univ :=
    ⟨isCompact_univ,(by intro x y hxy hy; trivial),fun _ _=>⟨0,trivial⟩⟩
  have step (K L : Set Cantor) (hK : BigCompact I K) (hL : BigCompact I L) :
      ∃ Q : {Q : Set Cantor | BigCompact I Q}, Q.val⊆K∩L ∧
        ∀ x∈Q.val,∀ y∈Q.val,∀ z∈Q.val,bitJoin (bitJoin x y) z∈K := by
    obtain ⟨P,hP,hPP⟩ := smaller_pair_closed I hNo (hK.inter hL)
    obtain ⟨Q,hQ,hQQ⟩ := smaller_pair_closed I hNo hP
    have hp : P⊆K∩L := fun x hx=>bitJoin_self x ▸ hPP x hx x hx
    have hq : Q⊆P := fun x hx=>bitJoin_self x ▸ hQQ x hx x hx
    exact ⟨⟨Q,hQ⟩,hq.trans hp,fun x hx y hy z hz=>(hPP _ (hQQ x hx y hy) z (hq hz)).1⟩
  let S (n : ℕ) (x : {Q : Set Cantor | BigCompact I Q}) :=
    (step x.val (B n) x.property (hB n)).choose
  let run : ℕ→{Q : Set Cantor | BigCompact I Q} := Nat.rec ⟨univ,root⟩ S
  have hstep (n : ℕ) : (run (n+1)).val⊆(run n).val∩B n :=
    (step (run n).val (B n) (run n).property (hB n)).choose_spec.1
  refine ⟨⟨fun n=>(run n).val,fun n=>(run n).property,rfl,?_,?_,?_⟩⟩
  · apply antitone_nat_of_succ_le
    intro n
    exact (hstep n).trans inter_subset_left
  · intro n
    exact (step (run n).val (B n) (run n).property (hB n)).choose_spec.2
  · intro L hL
    obtain ⟨n,hn⟩ := cof L hL
    exact ⟨n+1,(hstep n).trans (inter_subset_right.trans hn)⟩

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.smaller_pair_closed
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_dyadicBank

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

theorem bitJoin_assoc (a b c : Cantor) : bitJoin (bitJoin a b) c=bitJoin a (bitJoin b c) := by
  funext i
  exact Bool.or_assoc _ _ _
theorem bitJoin_zero_left (a : Cantor) : bitJoin (fun _=>false) a=a := rfl

variable {I : AnalyticNatIdeal} (D : DyadicBank I)
structure Token where
  level : ℕ
  word : Cantor
  member : word∈D.cells level

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem dyadic_pos (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity
theorem dyadic_antitone : Antitone dyadic := by
  intro n m hnm
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
theorem dyadic_twice (n : ℕ) : 2*dyadic (n+1)=dyadic n := by simp [dyadic,pow_succ]; ring

def Token.weight (t : Token D) : ℝ := dyadic t.level
def coverCost (L : List (Token D)) : ℝ := (L.map (Token.weight D)).sum
def coverWord : List (Token D) → Cantor
  | [] => fun _=>false
  | t::L => bitJoin t.word (coverWord L)

@[simp] theorem coverCost_nil : coverCost D []=0 := rfl
@[simp] theorem coverCost_cons (t : Token D) (L : List (Token D)) :
    coverCost D (t::L)=t.weight D+coverCost D L := rfl
theorem coverCost_append (L Q : List (Token D)) :
    coverCost D (L++Q)=coverCost D L+coverCost D Q := by
  simp [coverCost,List.sum_append]
theorem coverCost_nonneg (L : List (Token D)) : 0≤coverCost D L := by
  induction L with
  | nil => exact le_rfl
  | cons t L ih => exact add_nonneg (dyadic_pos _).le ih
@[simp] theorem coverWord_nil : coverWord D []=(fun _=>false) := rfl
@[simp] theorem coverWord_cons (t : Token D) (L : List (Token D)) :
    coverWord D (t::L)=bitJoin t.word (coverWord D L) := rfl
theorem coverWord_append (L Q : List (Token D)) :
    coverWord D (L++Q)=bitJoin (coverWord D L) (coverWord D Q) := by
  induction L with
  | nil => rw [List.nil_append,coverWord_nil,bitJoin_zero_left]
  | cons t L ih => simp only [List.cons_append,coverWord_cons,ih,bitJoin_assoc]

private theorem split_budget (L : List (Token D)) {a : ℝ} (ha : 0<a) (hl : L≠[]) :
    ∃ (P : List (Token D)) (t : Token D) (Q : List (Token D)),L=P++t::Q ∧ coverCost D P<a ∧
      (Q=[] ∨ a≤coverCost D P+t.weight D) := by
  induction L generalizing a with
  | nil => exact (hl rfl).elim
  | cons t L ih =>
    by_cases hW : a≤t.weight D
    · exact ⟨[],t,L,rfl,ha,Or.inr (by simpa using hW)⟩
    · by_cases hL : L=[]
      · exact ⟨[],t,L,rfl,ha,Or.inl hL⟩
      · obtain ⟨P,b,Q,hEq,hP,hQ⟩ := ih (a:=a-t.weight D) (by linarith) hL
        refine ⟨t::P,b,Q,by rw [hEq]; rfl,?_ ,?_⟩
        · rw [coverCost_cons]
          linarith
        · rcases hQ with hQ|hQ
          · exact Or.inl hQ
          · rw [coverCost_cons]
            exact Or.inr (by linarith)

private theorem zeroWord_in_bank (n : ℕ) : (fun _=>false)∈D.cells n := by
  obtain ⟨j,h⟩ := (D.big n).2.2 ∅ (I.finite _ finite_empty)
  have he : encodeSet (∅∩Ici j)=(fun _=>false) := by funext i; simp [encodeSet]
  rwa [he] at h

theorem tiny_cover_in_bank (n : ℕ) (L : List (Token D))
    (hL : coverCost D L<dyadic n) : coverWord D L∈D.cells n := by
  generalize hk : L.length=k
  induction k using Nat.strong_induction_on generalizing L n with
  | h k ih =>
    by_cases hn : L=[]
    · subst L
      exact zeroWord_in_bank D n
    · obtain ⟨P,t,Q,he,hP,hQ⟩ := split_budget D L (dyadic_pos (n+1)) hn
      have hCost : coverCost D P + (t.weight D + coverCost D Q) < dyadic n := by
        simpa only [he,coverCost_append,coverCost_cons] using hL
      have hTwice := dyadic_twice n
      have hQ' : coverCost D Q<dyadic (n+1) := by
        rcases hQ with hQ|hQ
        · simpa [hQ] using dyadic_pos (n+1)
        · linarith
      have hPLen : P.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hQLen : Q.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hA := ih P.length hPLen (n+1) P hP rfl
      have hB := ih Q.length hQLen (n+1) Q hQ' rfl
      have hT : n+1≤t.level := by
        by_contra! ht
        have hw := dyadic_antitone (Nat.le_of_lt_succ ht)
        change dyadic n ≤ t.weight D at hw
        linarith [coverCost_nonneg D P,coverCost_nonneg D Q]
      have hm := D.triple n _ hA _ (D.descending hT t.member) _ hB
      simpa only [he,coverWord_append,coverWord_cons,bitJoin_assoc] using hm

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.tiny_cover_in_bank

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def embeddedIdeal (I : AnalyticNatIdeal) (e : ℕ↪ℕ) (h : ¬I.small (range e)) : AnalyticNatIdeal where
  small s := I.small (e '' s)
  finite s hs := I.finite _ (hs.image e)
  mono s t hst ht := I.mono _ _ (image_mono hst) ht
  union s t hs ht := by rw [image_union]; exact I.union _ _ hs ht
  proper := by simpa only [image_univ] using h
  analytic := by
    let : PolishSpace Cantor := PolishSpace.mk
    let fill := slotPaste (fun _=>false) e
    have eH (x : Cantor) : support (fill x)=e '' support x := by
      ext i
      by_cases h : ∃ j,e j=i
      · obtain ⟨j,rfl⟩ := h
        simp only [support,mem_ofPred_eq,fill,slotPaste,e.injective.extend_apply,mem_image]
        exact ⟨fun h=>⟨j,h,rfl⟩,fun ⟨k,hk,hEq⟩=>e.injective hEq ▸ hk⟩
      · have hf : fill x i=false := Function.extend_apply' _ _ _ h
        simp only [support,mem_ofPred_eq,hf,Bool.false_eq_true,false_iff,mem_image]
        rintro ⟨j,_,hj⟩
        exact h ⟨j,hj⟩
    convert I.analytic.preimage (continuous_slotPaste (fun _=>false) e) using 1
    ext x
    simp only [mem_preimage,mem_ofPred_eq]
    rw [eH]

def blockAvoid (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) : Set Cantor :=
  {x | ∀ n : ℕ,¬ Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' support x}

theorem blockAvoid_closed (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    IsClosed (blockAvoid e P) := by
  let U (n : ℕ) : Set Cantor := (Ico (P.cut n) (P.cut (n+1))).pi
    (fun j=>{true}) 
  have eU : blockAvoid e P = ⋂ n : ℕ,((fun x : Cantor=>x ∘ e) ⁻¹' U n)ᶜ := by
    ext x
    simp only [blockAvoid,mem_ofPred_eq,mem_iInter,mem_compl_iff,mem_preimage]
    rfl
  rw [eU]
  apply isClosed_iInter
  intro n
  apply IsOpen.isClosed_compl
  have hu : IsOpen (U n) := isOpen_set_pi (Set.finite_Ico _ _) fun _ _=>isOpen_discrete _
  exact hu.preimage (continuous_pi (fun j=>continuous_apply (e j)))

theorem blockAvoid_absorbs (I : AnalyticNatIdeal) (e : ℕ↪ℕ) (hr : ¬I.small (range e))
    (P : IdealBlocks (embeddedIdeal I e hr)) : Absorbs I (blockAvoid e P) := by
  intro S hS
  have h : (embeddedIdeal I e hr).small (e ⁻¹' S) :=
    I.mono _ _ (image_preimage_subset _ _) hS
  let B := {n | Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' S}
  have hB : B.Finite := P.finite_whole (e ⁻¹' S) h
  let F := ⋃ n∈B,e '' Ico (P.cut n) (P.cut (n+1))
  have hF : F.Finite := hB.biUnion fun _ _=>(Set.finite_Ico _ _).image _
  obtain ⟨m,hm⟩ := hF.bddAbove
  refine ⟨m+1,fun n hn=>?_⟩
  rw [support_encodeSet] at hn
  have hnB : n∈B := hn.trans (preimage_mono inter_subset_left)
  have hcell : P.cut n∈Ico (P.cut n) (P.cut (n+1)) := ⟨le_rfl,P.strict_cut (Nat.lt_succ_self _)⟩
  have hmem : e (P.cut n)∈F := mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnB,mem_image_of_mem _ hcell⟩⟩
  exact Nat.not_succ_le_self m ((hn hcell).2.trans (hm hmem))

theorem blockAvoid_hereditary (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    Hereditary (blockAvoid e P) :=
  by intro x y h hy n hn; exact hy n (hn.trans (preimage_mono h))

theorem blockAvoid_rejects_range (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    ∀ m : ℕ, encodeSet (range e∩Ici m)∉blockAvoid e P := by
  intro m h
  have hf : (e ⁻¹' Iio m).Finite := (Set.finite_Iio m).preimage e.injective.injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  apply h (b+1)
  rw [support_encodeSet]
  intro j hj
  have hle : b+1≤j := (P.strict_cut.id_le (b+1)).trans hj.1
  refine ⟨mem_range_self _,?_⟩
  change m ≤ e j
  exact not_lt.mp (fun hlt=>Nat.not_succ_le_self b (hle.trans (hb hlt)))

theorem ideal_iff_all_big_tails (I : AnalyticNatIdeal) (S : Set ℕ) :
    I.small S ↔ ∀ K : Set Cantor,BigCompact I K→∃ n,encodeSet (S∩Ici n)∈K := by
  constructor
  · intro h K hK
    exact hK.2.2 S h
  · intro hS
    by_contra hn
    have hInf : S.Infinite := fun hF=>hn (I.finite _ hF)
    let : Infinite S := hInf.to_subtype
    let : Denumerable S := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
    let e : ℕ↪ℕ := (Denumerable.eqv S).symm.toEmbedding.trans (Function.Embedding.subtype S)
    have he : range e=S := by
      ext i
      constructor
      · rintro ⟨j,rfl⟩
        exact ((Denumerable.eqv S).symm j).property
      · intro hi
        exact ⟨Denumerable.eqv S ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv S).symm_apply_apply _)⟩
    let J := embeddedIdeal I e (he.symm ▸ hn)
    obtain ⟨P⟩ := exists_idealBlocks J
    have hK : BigCompact I (blockAvoid e P) := ⟨(blockAvoid_closed e P).isCompact,
      blockAvoid_hereditary e P,blockAvoid_absorbs I e _ P⟩
    obtain ⟨n,hnK⟩ := hS _ hK
    exact blockAvoid_rejects_range e P n (he.symm ▸ hnK)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.ideal_iff_all_big_tails

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

variable {I : AnalyticNatIdeal} (D : DyadicBank I)

def WeightedCover (S : Set ℕ) := {L : List (Token D) // S⊆support (coverWord D L)}

def infCover (S : Set ℕ) : ℝ≥0∞ :=
  ⨅ c : WeightedCover D S, ENNReal.ofReal (coverCost D c.val)

theorem infCover_le_of_cover {S : Set ℕ} {L : List (Token D)}
    (h : S⊆support (coverWord D L)) :
    infCover D S ≤ ENNReal.ofReal (coverCost D L) :=
  iInf_le (fun c : WeightedCover D S=>ENNReal.ofReal (coverCost D c.val)) ⟨L,h⟩

theorem infCover_empty : infCover D ∅ = 0 :=
  bot_unique ((infCover_le_of_cover D (L:=[]) (empty_subset _)).trans_eq (by simp))

theorem infCover_mono {S T : Set ℕ} (h : S⊆T) : infCover D S ≤ infCover D T :=
  le_iInf fun c=>infCover_le_of_cover D (h.trans c.property)

theorem infCover_union (S T : Set ℕ) : infCover D (S∪T) ≤ infCover D S+infCover D T := by
  unfold infCover
  rw [ENNReal.iInf_add]
  refine le_iInf fun c=>?_ 
  rw [ENNReal.add_iInf]
  refine le_iInf fun d=>?_ 
  have hc : S∪T⊆support (coverWord D (c.val++d.val)) := by
    rw [coverWord_append,support_bitJoin]
    exact union_subset_union c.property d.property
  exact (infCover_le_of_cover D hc).trans_eq (by rw [coverCost_append,
    ENNReal.ofReal_add (coverCost_nonneg D _) (coverCost_nonneg D _)])

theorem infCover_one {S : Set ℕ} {x : Cantor} (n : ℕ) (h : x∈D.cells n) (hS : S⊆support x) :
    infCover D S ≤ ENNReal.ofReal (dyadic n) := by
  let t : Token D := ⟨n,x,h⟩
  have he : support (coverWord D [t])=support x := by
    rw [show coverWord D [t]=bitJoin t.word (fun _=>false) by rfl, support_bitJoin]
    simp [support,t]
  have hc := infCover_le_of_cover D (he.symm ▸ hS)
  simpa [Token.weight,t] using hc

theorem infCover_lt_forces {S : Set ℕ} {n : ℕ} (h : infCover D S < ENNReal.ofReal (dyadic n)) :
    encodeSet S∈D.cells n := by
  obtain ⟨c,hc⟩ := iInf_lt_iff.mp h
  have hh := (ENNReal.ofReal_lt_ofReal_iff (dyadic_pos n)).mp hc
  exact (D.big n).2.1 (by simpa only [support_encodeSet] using c.property) (tiny_cover_in_bank D n c.val hh)

def bankMass : Submeasure.RawSubmeasure where
  mass S := ⨆ n : ℕ,infCover D (S∩Iio n)
  empty := by simp [infCover_empty]
  mono := fun {S T} h =>
    iSup_le fun n=>(infCover_mono D (inter_subset_inter_left (Iio n) h)).trans
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n)
  subadd S T := by
    refine iSup_le fun n=>?_ 
    rw [union_inter_distrib_right]
    exact (infCover_union D _ _).trans (add_le_add (le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n)
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n))
  lower S c h := by
    refine iSup_le fun n=>?_
    have hn := (le_iSup (fun m : ℕ=>infCover D ((S∩Iio n)∩Iio m)) n).trans (h n)
    simpa only [inter_assoc,inter_self] using hn

theorem infCover_le_bankMass (S : Set ℕ) (n : ℕ) :
    infCover D (S∩Iio n) ≤ (bankMass D).mass S := le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n

theorem bankMass_finite (S : Set ℕ) : (bankMass D).mass S ≤ 1 := by
  apply iSup_le
  intro n
  have h := infCover_one D (S:=S∩Iio n) 0 (x:=encodeSet S)
    (by rw [D.zero]; exact mem_univ _) (by simp only [support_encodeSet]; exact inter_subset_left)
  simpa [dyadic] using h

theorem encode_trunc_tendsto (S : Set ℕ) :
    Tendsto (fun n : ℕ=>encodeSet (S∩Iio n)) atTop (𝓝 (encodeSet S)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  simp [encodeSet,Nat.lt_of_succ_le hn]

theorem bankMass_exact_exh (S : Set ℕ) : I.small S ↔ (bankMass D).Exh S := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨m,hm⟩ := (D.big n).2.2 S h
    refine ⟨m,?_⟩
    have hle : (bankMass D).mass (S∩Ici m) ≤ ENNReal.ofReal (dyadic n) := by
      apply iSup_le
      intro l
      exact infCover_one D n hm (by rw [support_encodeSet]; exact inter_subset_left)
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hn)
  · intro h
    apply (ideal_iff_all_big_tails I S).mpr
    intro K hK
    obtain ⟨n,hn⟩ := D.cofinal K hK
    obtain ⟨m,hm⟩ := h (dyadic n) (dyadic_pos n)
    have hC (l : ℕ) : encodeSet ((S∩Ici m)∩Iio l)∈D.cells n :=
      infCover_lt_forces D ((infCover_le_bankMass D (S∩Ici m) l).trans_lt hm)
    exact ⟨m,hn ((D.big n).1.isClosed.mem_of_tendsto (encode_trunc_tendsto (S∩Ici m))
      (Eventually.of_forall hC))⟩

theorem rawExhaustion_of_noRK (I : AnalyticNatIdeal) (hI : NoRK I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S := by
  obtain ⟨D⟩ := exists_dyadicBank I hI
  exact ⟨bankMass D,bankMass_finite D _,bankMass_exact_exh D⟩

theorem rawExhaustion_of_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S :=
  rawExhaustion_of_noRK I (fun ⟨_r,hr⟩=>rkRowMap_not_pIdeal I hr hI)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.bankMass_exact_exh
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rawExhaustion_of_pIdeal


namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)

theorem borel_of_analytic_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) :
    MeasurableSet {x : Cantor | I.small (support x)} := by
  obtain ⟨P,_,hP⟩ := rawExhaustion_of_pIdeal I hI
  have he : {x : Cantor | I.small (support x)} = {x : Cantor | P.Exh (support x)} := by
    ext x
    exact hP (support x)
  rw [he]
  exact Submeasure.rawExhaustion_cantor_Borel P

def toBorel (I : AnalyticNatIdeal) (hI : PIdeal I) : BorelNatIdeal where
  small := I.small
  finite := I.finite
  mono := I.mono
  union := I.union
  proper := I.proper
  borel := borel_of_analytic_pIdeal I hI

end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rawExhaustion_of_pIdeal
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.borel_of_analytic_pIdeal

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def Rajchman (ρ : Measure Cantor) : Prop :=
  Tendsto (fun F : Finset ℕ=>∫ a,χ F a ∂ρ) cofinite (𝓝 0)

theorem norm_χ_point (F : Finset ℕ) (x : Cantor) : ‖χ F x‖=1 := by
  rw [Real.norm_eq_abs]
  have h : |χ F x|^2=1 := by rw [sq_abs,pow_two,χ_mul_self]
  nlinarith [abs_nonneg (χ F x)]

theorem symmetricDifference_injective (F : Finset ℕ) :
    Injective (fun G : Finset ℕ=>(G\F)∪(F\G)) := by
  have h : Involutive (fun G : Finset ℕ=>(G\F)∪(F\G)) := by
    intro G
    ext i
    by_cases hi : i∈F <;> simp [hi]
  exact h.injective

theorem HaarSelfCoupling.rajchman_of_compact (C : HaarSelfCoupling)
    (h : IsCompactOperator C.markov) : Rajchman C.differenceLaw := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hFin := compact_orthonormal_diagonal_finite C.markov h walsh_orthonormal hε
  rw [eventually_cofinite]
  convert hFin using 1
  ext F
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,dist_zero_right,Real.norm_eq_abs,←C.diagonal_walsh,not_lt]

theorem compact_convolution_of_rajchman (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Rajchman ρ) : IsCompactOperator (convolutionMarkov ρ) := by
  apply compact_of_diagonal_small χLp walsh_orthonormal walshLpSpan_dense _
    (fun F=>∫ w,χ F w ∂ρ) (convolutionMarkov_walsh ρ)
  intro ε hε
  have hE := (Metric.tendsto_nhds.mp h) ε hε
  rw [eventually_cofinite] at hE
  let T : Set (Finset ℕ) := {F | ¬dist (∫ w,χ F w ∂ρ) 0 < ε}
  let hT : T.Finite := hE
  let t := hT.toFinset
  refine ⟨t,fun F hF=>?_⟩
  have hn : F∉T := fun hm=>hF (hT.mem_toFinset.mpr hm)
  exact (show |∫ w,χ F w ∂ρ| < ε by simpa [T,dist_zero_right,Real.norm_eq_abs] using hn).le

theorem rajchman_polynomial_weight (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Rajchman ρ) {g : C(Cantor,ℝ)} (hg : g∈Submodule.span ℝ (range χ)) :
    Tendsto (fun F : Finset ℕ=>∫ x,χ F x*g x ∂ρ) cofinite (𝓝 0) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨G,rfl⟩ := hg
    have hh := h.comp (symmetricDifference_injective G).tendsto_cofinite
    change Tendsto (fun F : Finset ℕ=>∫ x,χ ((F\G)∪(G\F)) x ∂ρ) cofinite (𝓝 0) at hh
    simpa only [←χ_mul,ContinuousMap.mul_apply] using hh
  | zero =>
    simp only [ContinuousMap.zero_apply,mul_zero,integral_zero]
    exact tendsto_const_nhds
  | add f g _ _ hf hg =>
    have hi (F : Finset ℕ) (u : C(Cantor,ℝ)) :
        Integrable (fun x=>χ F x * u x) ρ :=
      ((χ F).continuous.mul u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa only [ContinuousMap.add_apply,mul_add,integral_add (hi _ _) (hi _ _),add_zero]
      using hf.add hg
  | smul a f _ hf =>
    simpa only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm,integral_const_mul,mul_zero]
      using hf.const_mul a

theorem rajchman_continuous_weight (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Rajchman ρ) (g : C(Cantor,ℝ)) :
    Tendsto (fun F : Finset ℕ=>∫ x,χ F x*g x ∂ρ) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u,hu,hU⟩ := Metric.mem_closure_iff.mp (walshSpan_dense g) (ε/2) (by positivity)
  have huE := Metric.tendsto_nhds.mp (rajchman_polynomial_weight ρ h hu) (ε/2) (by positivity)
  filter_upwards [huE] with F hF
  rw [dist_zero_right] at hF ⊢
  have hi (v : C(Cantor,ℝ)) : Integrable (fun x=>χ F x*v x) ρ :=
    ((χ F).continuous.mul v.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : ‖(∫ x,χ F x*g x ∂ρ)-(∫ x,χ F x*u x ∂ρ)‖≤‖g-u‖ := by
    rw [←integral_sub (hi g) (hi u)]
    have hh : ∀ᵐ x ∂ρ,‖χ F x*g x - χ F x*u x‖≤‖g-u‖ := Eventually.of_forall fun x=>by
      rw [←mul_sub,norm_mul,norm_χ_point,one_mul]
      exact (g-u).norm_coe_le_norm x
    simpa using norm_integral_le_of_norm_le_const hh
  rw [dist_eq_norm] at hU
  exact (norm_le_norm_sub_add _ _).trans_lt (by linarith)

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.HaarSelfCoupling.rajchman_of_compact
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.rajchman_continuous_weight

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests (bitCylinder_isClopen)
open Chapter8.MissingMass (bitCylinder_center)
open scoped Classical
noncomputable section

theorem cantor_compact_clopen_sandwich {K U : Set Cantor} (cK : IsCompact K)
    (oU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set Cantor, IsClopen V ∧ K ⊆ V ∧ V ⊆ U := by
  have h (x : K) : ∃ n, PiNat.cylinder x.1 n ⊆ U := by
    obtain ⟨n,_,hn⟩ := JPCube.exists_prefix oU (hKU x.2) 0
    exact ⟨n,hn⟩
  choose d hd using h
  let V (x : K) := PiNat.cylinder x.1 (d x)
  have cV (x : K) : IsClopen (V x) := by
    change IsClopen (PiNat.cylinder x.1 (d x))
    rw [← bitCylinder_center x.1 (d x)]
    exact bitCylinder_isClopen _
  have cover : K ⊆ ⋃ x : K, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl)⟩
  obtain ⟨t,ht⟩ := cK.elim_finite_subcover V (fun x => (cV x).isOpen) cover
  exact ⟨⋃ x ∈ t, V x,isClopen_biUnion_finset (fun x _ => cV x),ht,
    iUnion_subset (fun x => iUnion_subset (fun _ => hd x))⟩

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.cantor_compact_clopen_sandwich

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

theorem rajchman_restrict_compact (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    [ρ.OuterRegular] (h : Rajchman ρ) {K : Set Cantor} (hK : IsCompact K) :
    Rajchman (ρ.restrict K) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0<ε/2 := by positivity
  obtain ⟨U,hKU,oU,_,hU⟩ := hK.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top ρ K)
    (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨V,cV,hKV,hVU⟩ := cantor_compact_clopen_sandwich hK oU hKU
  let g : C(Cantor,ℝ) :=
    ⟨V.indicator (fun _=>1),cV.continuous_indicator continuous_const⟩
  have hW := Metric.tendsto_nhds.mp (rajchman_continuous_weight ρ h g) (ε/2) hp
  have hV : ρ (V\K) < ENNReal.ofReal (ε/2) :=
    (measure_mono (sdiff_subset_sdiff_left hVU)).trans_lt hU
  filter_upwards [hW] with F hF
  rw [dist_zero_right] at hF ⊢
  have hEq : (∫ a,χ F a*g a ∂ρ) = ∫ a in V,χ F a ∂ρ := by
    have he (a : Cantor) : χ F a*g a = V.indicator (χ F) a := by
      by_cases h : a ∈ V <;> simp [g,h]
    simp_rw [he]
    exact integral_indicator cV.isOpen.measurableSet
  rw [hEq] at hF
  have hD : ‖(∫ a in V,χ F a ∂ρ)-(∫ a in K,χ F a ∂ρ)‖ < ε/2 := by
    rw [←setIntegral_sdiff hK.measurableSet
      ((χ F).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn hKV]
    have hN := norm_setIntegral_le_of_norm_le_const (μ:=ρ) (s:=V\K)
      (C:=1) (measure_lt_top _ _) (fun a _=>(norm_χ_point F a).le)
    rw [one_mul,measureReal_def] at hN
    exact hN.trans_lt (((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hV).trans_eq
      (ENNReal.toReal_ofReal hp.le))
  have hh : ‖∫ a in K,χ F a ∂ρ‖ ≤
      ‖(∫ a in K,χ F a ∂ρ)-(∫ a in V,χ F a ∂ρ)‖+‖∫ a in V,χ F a ∂ρ‖ :=
    norm_le_norm_sub_add _ _
  rw [norm_sub_rev] at hh
  exact hh.trans_lt (by linarith)

theorem rajchman_smul (ρ : Measure Cantor) (h : Rajchman ρ) (a : ℝ≥0∞) :
    Rajchman (a • ρ) := by
  unfold Rajchman at *
  simpa only [integral_smul_measure,smul_eq_mul,mul_zero] using h.const_mul a.toReal

def HasCompactRajchman (P : RawSubmeasure) : Prop :=
  ∃ (K : Set Cantor) (ρ : Measure Cantor) (_ : IsProbabilityMeasure ρ),
    IsCompact K ∧ K ⊆ {x | P.Exh (support x)} ∧ ρ K=1 ∧ Rajchman ρ

theorem compact_rajchman_of_carried_coupling {P : RawSubmeasure} (C : HaarSelfCoupling)
    (hC : C.carried P) (hK : IsCompactOperator C.markov) : HasCompactRajchman P := by
  let ρ := C.differenceLaw
  let G : Set Cantor := {x | P.Exh (support x)}
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  have mG : MeasurableSet G := rawExhaustion_cantor_Borel P
  have hMass : ρ G = 1 :=
    ((ae_iff_measure_eq mG.nullMeasurableSet).mp (C.difference_carried hC)).trans measure_univ
  obtain ⟨L,hLG,hLC,hL⟩ := mG.exists_lt_isCompact (μ:=ρ)
    (show (0 : ℝ≥0∞) < ρ G by rw [hMass]; exact zero_lt_one)
  have hl : 0 < ρ L := hL
  let τ := (ρ L)⁻¹ • ρ.restrict L
  let : IsProbabilityMeasure τ := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel hl.ne' (measure_ne_top _ _)]⟩
  refine ⟨L,τ,inferInstance,hLC,hLG,?_,?_⟩
  · change ((ρ L)⁻¹ • ρ.restrict L) L = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hLC.measurableSet,inter_self,
      ENNReal.inv_mul_cancel hl.ne' (measure_ne_top _ _)]
  · exact rajchman_smul _ (rajchman_restrict_compact ρ (C.rajchman_of_compact hK) hLC) _

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_rajchman_of_carried_coupling

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_convolution_of_rajchman

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology
open scoped Classical Topology BigOperators InnerProductSpace
noncomputable section

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v}

theorem finiteRank_diagonal_abs_sum (K : H →L[ℝ] H) [FiniteDimensional ℝ K.toLinearMap.range]
    {e : I → H} (he : Orthonormal ℝ e) (F : Finset I) :
    ∑ i ∈ F, |⟪e i,K (e i)⟫_ℝ| ≤ (Module.finrank ℝ K.toLinearMap.range : ℝ) * ‖K‖ := by
  let R := K.toLinearMap.range
  let B : OrthonormalBasis (Fin (Module.finrank ℝ R)) ℝ R := stdOrthonormalBasis ℝ R
  let b (j : Fin (Module.finrank ℝ R)) : H := (B j).1
  have hb (j) : ‖b j‖ = 1 := B.orthonormal.norm_eq_one j
  have decomp (i : I) : K (e i) = ∑ j, ⟪b j,K (e i)⟫_ℝ • b j := by
    let x : R := ⟨K (e i),⟨e i,rfl⟩⟩
    have h := congrArg (fun z : R => (z : H)) (B.sum_repr' x)
    change (R.subtype (∑ j, ⟪B j,x⟫_ℝ • B j)) = K (e i) at h
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  have hs (i : I) :
      |⟪e i,K (e i)⟫_ℝ| ≤ ∑ j, |⟪e i,b j⟫_ℝ| * |⟪e i,K.adjoint (b j)⟫_ℝ| := by
    have hd : ⟪e i,K (e i)⟫_ℝ = ∑ j, ⟪b j,K (e i)⟫_ℝ * ⟪e i,b j⟫_ℝ := by
      calc
        _ = ⟪e i,∑ j, ⟪b j,K (e i)⟫_ℝ • b j⟫_ℝ :=
          congrArg (fun v => ⟪e i,v⟫_ℝ) (decomp i)
        _ = _ := by rw [inner_sum]; simp only [real_inner_smul_right]
    rw [hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul,← K.adjoint_inner_left (e i) (b j),
      real_inner_comm (K.adjoint (b j)) (e i), mul_comm]
  have hrow (j) : ∑ i ∈ F, |⟪e i,b j⟫_ℝ| * |⟪e i,K.adjoint (b j)⟫_ℝ| ≤ ‖K‖ := by
    have hA : ∑ i ∈ F, |⟪e i,b j⟫_ℝ|^2 ≤ ‖b j‖^2 := by
      simpa only [Real.norm_eq_abs] using he.sum_inner_products_le (s:=F) (b j)
    have hB : ∑ i ∈ F, |⟪e i,K.adjoint (b j)⟫_ℝ|^2 ≤ ‖K.adjoint (b j)‖^2 := by
      simpa only [Real.norm_eq_abs] using he.sum_inner_products_le (s:=F) (K.adjoint (b j))
    calc
      _ ≤ Real.sqrt (∑ i ∈ F, |⟪e i,b j⟫_ℝ|^2) *
          Real.sqrt (∑ i ∈ F, |⟪e i,K.adjoint (b j)⟫_ℝ|^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt F _ _
      _ ≤ Real.sqrt (‖b j‖^2) * Real.sqrt (‖K.adjoint (b j)‖^2) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖K.adjoint (b j)‖ := by
        rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),hb,one_mul]
      _ ≤ ‖K‖ := by
        have h := K.adjoint.le_opNorm (b j)
        rwa [hb,mul_one,ContinuousLinearMap.adjoint.norm_map] at h
  calc
    _ ≤ ∑ i ∈ F, ∑ j, |⟪e i,b j⟫_ℝ| * |⟪e i,K.adjoint (b j)⟫_ℝ| :=
      Finset.sum_le_sum fun i _ => hs i
    _ = ∑ j, ∑ i ∈ F, |⟪e i,b j⟫_ℝ| * |⟪e i,K.adjoint (b j)⟫_ℝ| := Finset.sum_comm
    _ ≤ ∑ _j : Fin (Module.finrank ℝ R), ‖K‖ := Finset.sum_le_sum fun j _ => hrow j
    _ = _ := by simp [nsmul_eq_mul,R]

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.finiteRank_diagonal_abs_sum

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology
open scoped Classical Topology BigOperators InnerProductSpace
noncomputable section

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type v}

/-- Rank-bounded approximation errors. The finite-dimensional range
guard is necessary: a mere finrank bound would also admit infinite rank. -/
def rankErrors (T : H→L[ℝ]H) (n : ℕ) : Set ℝ :=
  {r | ∃ K : H→L[ℝ]H, (FiniteDimensional ℝ K.toLinearMap.range) ∧
    Module.finrank ℝ K.toLinearMap.range ≤ n ∧ r=‖T-K‖}

def approxNumber (T : H→L[ℝ]H) (n : ℕ) : ℝ :=
  sInf (rankErrors T n)

def FiniteSchatten (T : H→L[ℝ]H) (p : ℝ) : Prop :=
  0<p ∧ Summable (fun n : ℕ=>(approxNumber T n)^p)

theorem rankErrors_nonempty (T : H→L[ℝ]H) (n : ℕ) :
    (rankErrors T n).Nonempty := by
  let K : H→L[ℝ]H := 0
  have he : K.toLinearMap.range = ⊥ := by simp [K]
  have hd : FiniteDimensional ℝ K.toLinearMap.range := by rw [he]; infer_instance
  have hRank : Module.finrank ℝ K.toLinearMap.range ≤ n := by
    rw [he,finrank_bot]
    exact Nat.zero_le n
  exact ⟨‖T-K‖,K,hd,hRank,rfl⟩

theorem rankErrors_bddBelow (T : H→L[ℝ]H) (n : ℕ) :
    BddBelow (rankErrors T n) :=
  ⟨0,fun _ ⟨_,_,_,h⟩=>h.symm ▸ norm_nonneg _⟩

theorem approxNumber_nonnegative (T : H→L[ℝ]H) (n : ℕ) :
    0≤approxNumber T n :=
  le_csInf (rankErrors_nonempty T n) (fun _ ⟨_,_,_,hr⟩=>hr.symm ▸ norm_nonneg _)

theorem approxNumber_antitone (T : H→L[ℝ]H) : Antitone (approxNumber T) := by
  intro m n hmn
  exact csInf_le_csInf (rankErrors_bddBelow T n) (rankErrors_nonempty T m)
    (by rintro _ ⟨K,hK,hR,hr⟩; exact ⟨K,hK,hR.trans hmn,hr⟩)

theorem exists_rankApproximant_of_lt (T : H→L[ℝ]H) (n : ℕ) {ε : ℝ}
    (h : approxNumber T n<ε) :
    ∃ K : H→L[ℝ]H, (FiniteDimensional ℝ K.toLinearMap.range) ∧
      Module.finrank ℝ K.toLinearMap.range≤n ∧ ‖T-K‖<ε := by
  obtain ⟨r,⟨K,hK,hn,rfl⟩,hr⟩ :=
    (csInf_lt_iff (rankErrors_bddBelow T n) (rankErrors_nonempty T n)).mp h
  exact ⟨K,hK,hn,hr⟩

theorem approxNumber_schatten_bound (T : H→L[ℝ]H) {p : ℝ}
    (s : FiniteSchatten T p) (n : ℕ) :
    (n+1:ℝ)*(approxNumber T n)^p ≤ ∑' j : ℕ,(approxNumber T j)^p := by
  have hN (j : ℕ) : 0≤(approxNumber T j)^p := Real.rpow_nonneg (approxNumber_nonnegative _ _) _
  calc
    _ = ∑ _j ∈ Finset.range (n+1),(approxNumber T n)^p := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ j∈Finset.range (n+1),(approxNumber T j)^p := Finset.sum_le_sum fun j hj=>
      Real.rpow_le_rpow (approxNumber_nonnegative T n)
        (approxNumber_antitone T (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) s.1.le
    _ ≤ _ := s.2.sum_le_tsum _ (fun j _=>hN j)

/-- This is the dyadic counting input, with no appeal to any alternate
measure conjecture or modification of the physical operator. -/
theorem bigDiagonal_card_le_of_approx [CompleteSpace H] (T K : H→L[ℝ]H)
    [FiniteDimensional ℝ K.toLinearMap.range] {e : I→H} (he : Orthonormal ℝ e)
    (F : Finset I) {ε : ℝ} (h : ‖T-K‖≤ε/2)
    (hF : ∀ i∈F,ε≤|⟪e i,T (e i)⟫_ℝ|) :
    (F.card:ℝ)*(ε/2) ≤ (Module.finrank ℝ K.toLinearMap.range:ℝ)*(‖T‖+ε/2) := by
  have hi (i : I) (hi : i∈F) : ε/2≤|⟪e i,K (e i)⟫_ℝ| := by
    have hq : |⟪e i,(T-K) (e i)⟫_ℝ| ≤ ‖T-K‖ := by
      rw [←Real.norm_eq_abs]
      calc
        _ ≤ ‖e i‖*‖(T-K) (e i)‖ := norm_inner_le_norm _ _
        _ ≤ _ := by simpa [he.norm_eq_one i] using (T-K).le_opNorm (e i)
    have ha : |⟪e i,T (e i)⟫_ℝ| ≤
        |⟪e i,T (e i)⟫_ℝ - ⟪e i,K (e i)⟫_ℝ| + |⟪e i,K (e i)⟫_ℝ| := by
      have ht := abs_add_le (⟪e i,T (e i)⟫_ℝ - ⟪e i,K (e i)⟫_ℝ) ⟪e i,K (e i)⟫_ℝ
      rwa [sub_add_cancel] at ht
    rw [_root_.sub_apply,inner_sub_right] at hq
    linarith [hF i hi]
  have hk : ‖K‖ ≤ ‖T‖+ε/2 := by
    calc
      ‖K‖ = ‖T + (K - T)‖ := by rw [add_comm T,sub_add_cancel]
      _ ≤ ‖T‖ + ‖K - T‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev K T]; exact add_le_add le_rfl h
  calc
    _ = ∑ _i∈F,ε/2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i∈F,|⟪e i,K (e i)⟫_ℝ| := Finset.sum_le_sum hi
    _ ≤ (Module.finrank ℝ K.toLinearMap.range:ℝ)*‖K‖ := finiteRank_diagonal_abs_sum K he F
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.bigDiagonal_card_le_of_approx

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology
open scoped Classical Topology BigOperators
noncomputable section

universe u
variable {I : Type u}

theorem dyadic_level_exists {x : ℝ} (h0 : 0<x) (h1 : x≤1) :
    ∃ j : ℕ,(1/2:ℝ)^(j+1)<x ∧ x ≤ (1/2:ℝ)^j := by
  have hEx : ∃ j : ℕ,(1/2:ℝ)^(j+1)<x := by
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one h0 (show (1/2:ℝ)<1 by norm_num)
    exact ⟨j,(pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans_lt hj⟩
  let j := Nat.find hEx
  refine ⟨j,Nat.find_spec hEx,?_⟩
  by_cases hj : j=0
  · simpa [hj] using h1
  · have h := Nat.find_min hEx (show j-1<Nat.find hEx from Nat.sub_lt (Nat.pos_of_ne_zero hj) (by norm_num))
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at h
    exact le_of_not_gt h

/-- A dyadic cardinality bound implies actual high-power summability,
using only finite partial sums, not an assumed Fourier rearrangement. -/
theorem summable_pow_of_dyadic_card (a : I→ℝ) (h0 : ∀ i,0≤a i) (h1 : ∀ i,a i≤1)
    {C b : ℝ} (hC : 0≤C) (hb : 0≤b)
    (count : ∀ n (A : Finset I),(∀ i∈A,(1/2:ℝ)^(n+1)<a i) →
      (A.card:ℝ) ≤ C*b^n)
    {k : ℕ} (hk : 0<k) (hr : (1/2:ℝ)^k*b<1) :
    Summable (fun i=>a i^k) := by
  let q := (1/2:ℝ)^k*b
  have hq : 0≤q := by dsimp [q]; positivity
  have hS : Summable (fun n : ℕ=>C*q^n) :=
    (summable_geometric_of_lt_one hq hr).mul_left C
  have hi (i : I) : ∃ j : ℕ,a i=0 ∨ ((1/2:ℝ)^(j+1)<a i ∧ a i≤(1/2:ℝ)^j) := by
    by_cases h : a i=0
    · exact ⟨0,Or.inl h⟩
    · obtain ⟨j,hj⟩ := dyadic_level_exists (lt_of_le_of_ne (h0 i) (Ne.symm h)) (h1 i)
      exact ⟨j,Or.inr hj⟩
  choose j hj using hi
  apply summable_of_sum_le (c:=∑' n : ℕ,C*q^n) (fun i=>pow_nonneg (h0 i) _)
  intro A
  let R := Finset.range ((A.sup j)+1)
  let v (n : ℕ) (i : I) : ℝ := if (1/2:ℝ)^(n+1)<a i then ((1/2:ℝ)^n)^k else 0
  have hv (n : ℕ) (i : I) : 0≤v n i := by
    unfold v
    split <;> positivity
  have hiBound (i : I) (hi : i∈A) : a i^k ≤ ∑ n∈R,v n i := by
    rcases hj i with he|⟨hl,hu⟩
    · rw [he,zero_pow hk.ne']
      exact Finset.sum_nonneg fun n _=>hv n i
    · have hn : j i∈R := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=j) hi))
      calc
        _ ≤ ((1/2:ℝ)^(j i))^k := pow_le_pow_left₀ (h0 i) hu _
        _ = v (j i) i := (ite_eq_left hl).symm
        _ ≤ _ := Finset.single_le_sum (fun n _=>hv n i) hn
  have hnBound (n : ℕ) : ∑ i∈A,v n i ≤ C*q^n := by
    let B := A.filter (fun i=>(1/2:ℝ)^(n+1)<a i)
    have hB := count n B (fun i hi=>(Finset.mem_filter.mp hi).2)
    have hs : ∑ i∈A,v n i = (B.card:ℝ)*(((1/2:ℝ)^n)^k) := by
      simp [←Finset.sum_filter,v,B,nsmul_eq_mul]
    rw [hs]
    calc
      _ ≤ (C*b^n)*(((1/2:ℝ)^n)^k) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ = C*q^n := by
        dsimp only [q]
        rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n k]
        ring
  calc
    _ ≤ ∑ i∈A,∑ n∈R,v n i := Finset.sum_le_sum hiBound
    _ = ∑ n∈R,∑ i∈A,v n i := Finset.sum_comm
    _ ≤ ∑ n∈R,C*q^n := Finset.sum_le_sum fun n _=>hnBound n
    _ ≤ _ := hS.sum_le_tsum _ (fun n _=>mul_nonneg hC (pow_nonneg hq _))

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.summable_pow_of_dyadic_card

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v}

theorem schatten_dyadic_card_bound (T : H→L[ℝ]H) {p : ℝ} (h : FiniteSchatten T p)
    {e : I→H} (he : Orthonormal ℝ e) :
    ∃ (m : ℕ) (C : ℝ),0≤C ∧
      ∀ n (F : Finset I), (∀ i ∈ F, (1/2 : ℝ) ^ (n+1) < |⟪e i,T (e i)⟫_ℝ|) →
      (F.card:ℝ) ≤ C*(2*(2:ℝ)^m)^n := by
  obtain ⟨m,hm⟩ := exists_nat_gt p
  let A := ∑' j : ℕ,(approxNumber T j)^p
  let D := (2:ℝ)^m
  have ha : 0≤A := tsum_nonneg fun j=>Real.rpow_nonneg (approxNumber_nonnegative _ _) _
  have hD : 1≤D := one_le_pow₀ (by norm_num)
  let C := (A+2)*(‖T‖+1)*(2*D)^2
  refine ⟨m,C,by positivity,?_⟩
  intro n F hF
  let d := (1/2:ℝ)^(n+2)
  let r := Nat.ceil (A*D^(n+2))+1
  have hd0 : 0<d := by dsimp [d]; positivity
  have hd1 : d≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hInv : D^(n+2)*d^m=1 := by
    have he' : D^(n+2)=((2:ℝ)^(n+2))^m := by dsimp [D]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [he']
    dsimp only [d]
    rw [← mul_pow,← mul_pow]
    norm_num
  have rBig : A*D^(n+2)<(r:ℝ)+1 := by
    have hh := Nat.le_ceil (A*D^(n+2))
    dsimp [r]
    push_cast
    linarith
  have rBound : (r:ℝ) ≤ (A+2)*D^(n+2) := by
    have hCeil := Nat.ceil_lt_add_one (mul_nonneg ha (by positivity : 0≤D^(n+2)))
    have hPow : 1≤D^(n+2) := one_le_pow₀ hD
    dsimp [r]
    push_cast
    nlinarith
  have haD : approxNumber T r<d := by
    by_contra! hd
    have hb : d^m ≤ (approxNumber T r)^p := by
      have hc := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 hm.le
      rw [Real.rpow_natCast] at hc
      exact hc.trans (Real.rpow_le_rpow hd0.le hd h.1.le)
    have hbad : A<(r+1:ℝ)*(approxNumber T r)^p := by
      have hn := mul_lt_mul_of_pos_right rBig (pow_pos hd0 m)
      rw [mul_assoc A,hInv,mul_one] at hn
      exact hn.trans_le (mul_le_mul_of_nonneg_left hb (by positivity))
    exact not_lt_of_ge (approxNumber_schatten_bound T h r) hbad
  obtain ⟨K,hK,hRank,hn⟩ := exists_rankApproximant_of_lt T r haD
  let : FiniteDimensional ℝ K.toLinearMap.range := hK
  have heps : (1/2:ℝ)^(n+1)/2=d := by
    dsimp only [d]
    rw [show n+2=(n+1)+1 by omega,pow_succ]
    ring
  have hBd := bigDiagonal_card_le_of_approx T K he F (ε:=(1/2:ℝ)^(n+1)) (by rw [heps]; exact hn.le)
    (fun i hi=>(hF i hi).le)
  rw [heps] at hBd
  have hR : (Module.finrank ℝ K.toLinearMap.range:ℝ) ≤ (r:ℝ) := by exact_mod_cast hRank
  have hh : (F.card:ℝ)*d ≤ (A+2)*D^(n+2)*(‖T‖+1) :=
    hBd.trans (mul_le_mul (hR.trans rBound) (add_le_add le_rfl hd1)
      (by positivity : 0≤‖T‖+d) (by positivity))
  have he' : d*((2:ℝ)^(n+2))=1 := by
    dsimp only [d]
    rw [← mul_pow]
    norm_num
  have hFin := mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤(2:ℝ)^(n+2) by positivity)
  rw [mul_assoc (F.card:ℝ),he',mul_one] at hFin
  calc
    _ ≤ ((A+2)*D^(n+2)*(‖T‖+1))*((2:ℝ)^(n+2)) := hFin
    _ = C*(2*D)^n := by
      dsimp [C]
      rw [pow_add D, pow_add (2:ℝ),mul_pow (2:ℝ) D 2,mul_pow (2:ℝ) D n]
      ring

theorem schatten_highPower_diagonal_squareSummable (T : H→L[ℝ]H) {p : ℝ}
    (h : FiniteSchatten T p) {e : I→H} (he : Orthonormal ℝ e)
    (hdiag : ∀ i,|⟪e i,T (e i)⟫_ℝ|≤1) :
    ∃ r : ℕ, 0 < r ∧ Summable (fun i => (⟪e i,T (e i)⟫_ℝ ^ r) ^ 2) := by
  obtain ⟨m,C,hC,hCount⟩ := schatten_dyadic_card_bound T h he
  let r := m+2
  have hr0 : 0<r := by dsimp [r]; omega
  have hq : (1/2:ℝ)^(2*r) * (2*(2:ℝ)^m) < 1 := by
    have hPow : (1/2:ℝ)^(2*r)≤(1/2:ℝ)^(m+2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [r]; omega)
    have he' : (1/2:ℝ)^(m+2) * (2*(2:ℝ)^m) = 1/2 := by
      rw [pow_add]
      have hm : (1/2:ℝ)^m * (2:ℝ)^m = 1 := by rw [←mul_pow]; norm_num
      calc
        _ = ((1/2:ℝ)^m*(2:ℝ)^m)*((1/2:ℝ)^2*2) := by ring
        _ = _ := by rw [hm]; norm_num
    exact ((mul_le_mul_of_nonneg_right hPow (by positivity)).trans_eq he').trans_lt (by norm_num)
  have hS := summable_pow_of_dyadic_card (fun i=>|⟪e i,T (e i)⟫_ℝ|)
    (fun _=>abs_nonneg _) hdiag hC (show 0≤2*(2:ℝ)^m by positivity)
    hCount (k:=2*r) (by omega) hq
  refine ⟨r,hr0,?_⟩
  convert hS using 1
  ext i
  rw [Nat.mul_comm 2 r,pow_mul,←abs_pow,sq_abs]

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.schatten_highPower_diagonal_squareSummable

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open IdealChoice (rawExh_of_subset_mask)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def xorConvLaw (ρ ν : Measure Cantor) : Measure Cantor :=
  (ρ.prod ν).map (fun p : Cantor×Cantor=>xor p.1 p.2)

instance (ρ ν : Measure Cantor) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (xorConvLaw ρ ν) := by unfold xorConvLaw; infer_instance

theorem xor_support_subset (x y : Cantor) : support (xor x y) ⊆ support x∪support y := by
  intro i hi
  change (if x i then !y i else y i)=true at hi
  change x i=true ∨ y i=true
  cases h:x i <;> simp_all

theorem xorConvLaw_carried {P : RawSubmeasure} (ρ ν : Measure Cantor)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : ∀ᵐ a ∂ρ,P.Exh (support a)) (hν : ∀ᵐ a ∂ν,P.Exh (support a)) :
    ∀ᵐ a ∂xorConvLaw ρ ν,P.Exh (support a) := by
  apply (ae_map_iff xor_joint_continuous.measurable.aemeasurable (rawExhaustion_cantor_Borel P)).mpr
  have h1 : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) (ρ.prod ν) ρ :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Prod.snd : Cantor×Cantor→Cantor) (ρ.prod ν) ν :=
    measurePreserving_snd
  filter_upwards [h1.quasiMeasurePreserving.ae hρ,h2.quasiMeasurePreserving.ae hν] with p hp hq
  exact rawExh_of_subset_mask P _ (Solecki.rawExh_union P hp hq) (xor_support_subset p.1 p.2)

theorem xorConvLaw_walsh (ρ ν : Measure Cantor) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (F : Finset ℕ) :
    (∫ x,χ F x ∂xorConvLaw ρ ν) = (∫ x,χ F x ∂ρ)*(∫ x,χ F x ∂ν) := by
  have hI : Integrable (fun x : Cantor×Cantor=>χ F (xor x.1 x.2)) (ρ.prod ν) :=
    ((χ F).continuous.comp xor_joint_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [xorConvLaw,integral_map xor_joint_continuous.measurable.aemeasurable
    (χ F).continuous.aestronglyMeasurable,integral_prod _ hI]
  simp only [χ_mult_xor,integral_const_mul,integral_mul_const]

def xorConvPower (ρ : Measure Cantor) : ℕ→Measure Cantor
  | 0 => Measure.dirac (fun _=>false)
  | n+1 => xorConvLaw (xorConvPower ρ n) ρ

instance (ρ : Measure Cantor) [IsProbabilityMeasure ρ] (n : ℕ) :
    IsProbabilityMeasure (xorConvPower ρ n) := by
  induction n with
  | zero => unfold xorConvPower; infer_instance
  | succ n ih =>
    let : IsProbabilityMeasure (xorConvPower ρ n) := ih
    unfold xorConvPower
    infer_instance

theorem xorConvPower_carried {P : RawSubmeasure} (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ a ∂ρ,P.Exh (support a)) (n : ℕ) :
    ∀ᵐ a ∂xorConvPower ρ n,P.Exh (support a) := by
  induction n with
  | zero =>
    change ∀ᵐ a ∂Measure.dirac (fun _=>false : Cantor),P.Exh (support a)
    have hE : support (fun _=>false : Cantor)=∅ := by simp [support]
    filter_upwards [ae_eq_dirac (a:=(fun _=>false : Cantor)) (id : Cantor→Cantor)] with a ha
    change a=(fun _=>false) at ha
    rw [ha,hE]
    exact (Submeasure.regularize_preserves_exh P ∅).mp ((Submeasure.regularize P).exh_finite finite_empty)
  | succ n ih => exact xorConvLaw_carried _ _ ih hρ

theorem xorConvPower_walsh (ρ : Measure Cantor) [IsProbabilityMeasure ρ] (n : ℕ) (F : Finset ℕ) :
    (∫ x,χ F x ∂xorConvPower ρ n) = (∫ x,χ F x ∂ρ)^n := by
  induction n with
  | zero => simp [xorConvPower,χ_apply,sign]
  | succ n ih =>
    rw [xorConvPower,xorConvLaw_walsh,ih,pow_succ]

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.xorConvPower_carried
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.xorConvPower_walsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel rawExhaustion_cantor_Haar_null)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def continuousIntegral (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : C(Cantor,ℝ)→L[ℝ]ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 ρ ℝ)

theorem continuousIntegral_apply (ρ : Measure Cantor) [IsProbabilityMeasure ρ] (g : C(Cantor,ℝ)) :
    continuousIntegral ρ g = ∫ a,g a ∂ρ := by
  unfold continuousIntegral
  rw [ContinuousLinearMap.comp_apply,←L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp ρ g)

theorem walsh_l2_bound (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (hs : Summable (fun F : Finset ℕ=>(∫ x,χ F x ∂ρ)^2)) (g : C(Cantor,ℝ)) :
    ‖∫ x,g x ∂ρ‖ ≤ Real.sqrt (∑' F : Finset ℕ,(∫ x,χ F x ∂ρ)^2) * ‖l2Lift g‖ := by
  let c (F : Finset ℕ) := ∫ x,χ F x ∂ρ
  let C := Real.sqrt (∑' F,c F^2)
  let A : Set C(Cantor,ℝ) := {u | ‖continuousIntegral ρ u‖≤C*‖l2Lift u‖}
  have hA : IsClosed A := isClosed_le (continuousIntegral ρ).continuous.norm
    (continuous_const.mul (ContinuousMap.toLp 2 fairHaar ℝ).continuous.norm)
  have hSpan : (Submodule.span ℝ (range χ) : Set C(Cantor,ℝ))⊆A := by
    intro f hf
    obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    have hfS : (∑ F∈b.support,b F • χ F)=f := hb
    have hpS : (∑ F∈b.support,b F • χLp F)=l2Lift f := by
      rw [←hfS]
      unfold l2Lift χLp
      rw [map_sum]
      simp
    have hCof (F : Finset ℕ) (hF : F∈b.support) :
        ⟪χLp F,l2Lift f⟫_ℝ=b F := by
      rw [←hpS]
      exact walsh_orthonormal.inner_right_sum b hF
    have hB : (∑ F∈b.support,|b F|^2) ≤ ‖l2Lift f‖^2 := by
      have h := walsh_orthonormal.sum_inner_products_le (s:=b.support) (x:=l2Lift f)
      calc
        _ = ∑ F∈b.support, ‖⟪χLp F,l2Lift f⟫_ℝ‖^2 :=
          Finset.sum_congr rfl fun F hF=>by rw [hCof F hF,Real.norm_eq_abs]
        _ ≤ _ := h
    have hL : (∑ F∈b.support,|c F|^2) ≤ ∑' F,c F^2 := by
      simp_rw [sq_abs]
      exact hs.sum_le_tsum _ (fun j _=>sq_nonneg _)
    have he : continuousIntegral ρ f = ∑ F∈b.support,b F*c F := by
      rw [←hfS,map_sum]
      refine Finset.sum_congr rfl fun F _=>?_ 
      rw [map_smul,smul_eq_mul,continuousIntegral_apply]
    change ‖continuousIntegral ρ f‖≤C*‖l2Lift f‖
    rw [he,Real.norm_eq_abs]
    calc
      _ ≤ ∑ F∈b.support,|b F| * |c F| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun F=>b F*c F) b.support
      _ ≤ Real.sqrt (∑ F∈b.support,|b F|^2) *
           Real.sqrt (∑ F∈b.support,|c F|^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        have h := Real.sqrt_le_sqrt hB
        rw [Real.sqrt_sq (norm_nonneg _)] at h
        simpa only [C,mul_comm] using
          (mul_le_mul h (Real.sqrt_le_sqrt hL) (Real.sqrt_nonneg _) (norm_nonneg _))
  have hAll := closure_minimal hSpan hA
  have hm : g∈A := hAll (walshSpan_dense g)
  change ‖continuousIntegral ρ g‖ ≤ C * ‖l2Lift g‖ at hm
  rw [continuousIntegral_apply] at hm
  exact hm

theorem walsh_squareSummable_clopen_bound (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (hs : Summable (fun F : Finset ℕ=>(∫ x,χ F x ∂ρ)^2))
    {U : Set Cantor} (cU : IsClopen U) :
    ρ.real U ≤ Real.sqrt (∑' F : Finset ℕ,(∫ x,χ F x ∂ρ)^2) *
      Real.sqrt (fairHaar.real U) := by
  let g : C(Cantor,ℝ) :=
    ⟨U.indicator (fun _=>1),cU.continuous_indicator continuous_const⟩
  have he (μ : Measure Cantor) : (∫ x,g x ∂μ)=μ.real U := by
    change (∫ x,U.indicator (fun _=>(1:ℝ)) x ∂μ) = _
    rw [integral_indicator cU.isOpen.measurableSet]
    simp [measureReal_def]
  have hg (x : Cantor) : g x*g x=g x := by
    by_cases hx : x ∈ U <;> simp [g,hx]
  have hNorm : ‖l2Lift g‖=Real.sqrt (fairHaar.real U) := by
    have h := lift_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    simp_rw [hg,he] at h
    rw [←h,Real.sqrt_sq (norm_nonneg _)]
  have h := walsh_l2_bound ρ hs g
  rw [he,hNorm,Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg : 0 ≤ ρ.real U)] at h
  exact h

theorem no_squareSummable_carried_probability {P : RawSubmeasure} (hP : ¬P.Exh univ)
    (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ a ∂ρ,P.Exh (support a)) :
    ¬Summable (fun F : Finset ℕ=>(∫ x,χ F x ∂ρ)^2) := by
  intro hs
  let _ : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let G : Set Cantor := {x | P.Exh (support x)}
  have mG : MeasurableSet G := rawExhaustion_cantor_Borel P
  have hG : ρ G = 1 := ((ae_iff_measure_eq mG.nullMeasurableSet).mp hρ).trans measure_univ
  obtain ⟨K,hKG,cK,hK⟩ := mG.exists_lt_isCompact (μ:=ρ)
    (show (0 : ℝ≥0∞) < ρ G by rw [hG]; exact zero_lt_one)
  have hKpos : 0 < ρ.real K := ENNReal.toReal_pos (ne_of_gt hK) (measure_ne_top _ _)
  have hNull : fairHaar K=0 :=
    measure_mono_null hKG (rawExhaustion_cantor_Haar_null P hP)
  let d := ρ.real K
  let A := Real.sqrt (∑' F : Finset ℕ,(∫ x,χ F x ∂ρ)^2)
  let ε := (d/(A+1))^2
  have hA : 0≤A := Real.sqrt_nonneg _
  have he : 0<ε := by exact sq_pos_of_pos (div_pos hKpos (by positivity))
  obtain ⟨U,hKU,oU,hUm⟩ := K.exists_isOpen_lt_of_lt (μ:=fairHaar) (ENNReal.ofReal ε)
    (show fairHaar K < ENNReal.ofReal ε by rw [hNull]; exact ENNReal.ofReal_pos.mpr he)
  obtain ⟨V,cV,hKV,hVU⟩ := cantor_compact_clopen_sandwich cK oU hKU
  have hv : fairHaar.real V < ε := by
    have hh := (measure_mono hVU).trans_lt hUm
    exact (((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hh).trans_eq
      (ENNReal.toReal_ofReal he.le))
  have hVs : Real.sqrt (fairHaar.real V) ≤ d/(A+1) := by
    have h := Real.sqrt_le_sqrt hv.le
    exact h.trans_eq (Real.sqrt_sq (div_nonneg hKpos.le (by positivity)))
  have hB : d ≤ A*(d/(A+1)) :=
    (measureReal_mono hKV).trans ((walsh_squareSummable_clopen_bound ρ hs cV).trans
      (mul_le_mul_of_nonneg_left hVs hA))
  have hD : 0<d/(A+1) := div_pos hKpos (by positivity)
  have hE : (A+1)*(d/(A+1))=d := by field_simp [(show A+1≠0 by positivity)]
  have ht : A*(d/(A+1))<d := by
    calc
      A * (d/(A+1)) < (A+1) * (d/(A+1)) := mul_lt_mul_of_pos_right (by linarith) hD
      _ = d := hE
  exact not_lt_of_ge hB ht

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.no_squareSummable_carried_probability
namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section
theorem no_finiteSchatten_carried_coupling {P : RawSubmeasure} (hp : ¬P.Exh univ)
    (C : HaarSelfCoupling) (hC : C.carried P) (p : ℝ) : ¬FiniteSchatten C.markov p := by
  intro h
  have hOne (F : Finset ℕ) : |⟪χLp F,C.markov (χLp F)⟫_ℝ|≤1 := by
    rw [C.diagonal_walsh,←Real.norm_eq_abs]
    have hN : ∀ᵐ x ∂C.differenceLaw, ‖χ F x‖≤1 :=
      Eventually.of_forall (fun x=>(norm_χ_point F x).le)
    simpa using norm_integral_le_of_norm_le_const hN
  obtain ⟨r,_,hr⟩ := schatten_highPower_diagonal_squareSummable C.markov h walsh_orthonormal hOne
  let ρ := xorConvPower C.differenceLaw r
  have hρ : ∀ᵐ x ∂ρ,P.Exh (support x) :=
    xorConvPower_carried _ (C.difference_carried hC) r
  apply no_squareSummable_carried_probability hp ρ hρ
  simpa only [ρ,xorConvPower_walsh,C.diagonal_walsh] using hr


end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.no_finiteSchatten_carried_coupling

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open IdealChoice (katetov katetov_of_essentialNorm_lt_one has_compactResampling_of_katetov)
open AnalyticSolecki (AnalyticNatIdeal)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def HasEssentialNormBelowOne (small : Set ℕ→Prop) : Prop :=
  ∃ C : HaarSelfCoupling,(∀ᵐ p ∂C.law,small (support (differenceTape p))) ∧
    essentialNorm C.markov < 1

def HasCompactCarriedCoupling (small : Set ℕ→Prop) : Prop :=
  ∃ C : HaarSelfCoupling,(∀ᵐ p ∂C.law,small (support (differenceTape p))) ∧
    IsCompactOperator C.markov

def HasCompactMaskResampling (small : Set ℕ→Prop) : Prop :=
  ∃ (ρ : Measure Cantor) (_ : IsProbabilityMeasure ρ),
    (∀ᵐ s ∂ρ,small (support s)) ∧ IsCompactOperator (resamplingCoupling ρ).markov

def HasCompactCarriedRajchman (small : Set ℕ→Prop) : Prop :=
  ∃ (K : Set Cantor) (ρ : Measure Cantor) (_ : IsProbabilityMeasure ρ),
    IsCompact K ∧ K⊆{x | small (support x)} ∧ ρ K=1 ∧ Rajchman ρ

theorem compact_coupling_of_compact_rajchman {P : RawSubmeasure}
    (h : HasCompactCarriedRajchman P.Exh) : HasCompactCarriedCoupling P.Exh := by
  obtain ⟨K,ρ,hρ,hK,hB,hMass,hRaj⟩ := h
  let : IsProbabilityMeasure ρ := hρ
  have hr : ∀ᵐ x ∂ρ, x ∈ K :=
    (ae_iff_measure_eq hK.measurableSet.nullMeasurableSet).mpr (hMass.trans measure_univ.symm)
  let C : HaarSelfCoupling := ⟨convolutionPair ρ,convolutionPair_fst _,convolutionPair_snd _⟩
  exact ⟨C,convolutionPair_diff_ae ρ (Submeasure.rawExhaustion_cantor_Borel P) (hr.mono hB),
    compact_convolution_of_rajchman ρ hRaj⟩

/-- All five literal arms of the printed norm dichotomy, followed by
its universal finite-Schatten exclusion. The input is analytic, not
assumed to have a separately supplied exhaustion representation. -/
theorem printed_ideal_norm_dichotomy_9_10_2 (I : AnalyticNatIdeal)
    (hI : AnalyticSolecki.PIdeal I) :
    (katetov I.small ↔ HasEssentialNormBelowOne I.small) ∧
    (katetov I.small ↔ HasCompactCarriedCoupling I.small) ∧
    (katetov I.small ↔ HasCompactMaskResampling I.small) ∧
    (katetov I.small ↔ HasCompactCarriedRajchman I.small) ∧
    ∀ (C : HaarSelfCoupling), (∀ᵐ p ∂C.law,I.small (support (differenceTape p))) →
      ∀ p : ℝ,¬FiniteSchatten C.markov p := by
  obtain ⟨P,_,hP⟩ := AnalyticSolecki.rawExhaustion_of_pIdeal I hI
  have hP0 : ¬P.Exh univ := fun h=>I.proper ((hP _).mpr h)
  have he : I.small=P.Exh := funext fun A=>propext (hP A)
  rw [he]
  have h12 : HasEssentialNormBelowOne P.Exh → katetov P.Exh :=
    fun ⟨C,hC,hN⟩=>katetov_of_essentialNorm_lt_one C hC hN
  have h32 : HasCompactCarriedCoupling P.Exh → HasEssentialNormBelowOne P.Exh :=
    fun ⟨C,hC,hK⟩=>⟨C,hC,essentialNorm_lt_one_of_compact _ hK⟩
  have h43 : HasCompactMaskResampling P.Exh → HasCompactCarriedCoupling P.Exh := by
    rintro ⟨ρ,hρ,hS,hK⟩
    let : IsProbabilityMeasure ρ := hρ
    exact ⟨resamplingCoupling ρ,resamplingCoupling_carried ρ hS,hK⟩
  have h14 : katetov P.Exh → HasCompactMaskResampling P.Exh :=
    has_compactResampling_of_katetov P
  have h35 : HasCompactCarriedCoupling P.Exh → HasCompactCarriedRajchman P.Exh :=
    fun ⟨C,hC,hK⟩=>compact_rajchman_of_carried_coupling C hC hK
  have h53 : HasCompactCarriedRajchman P.Exh → HasCompactCarriedCoupling P.Exh :=
    compact_coupling_of_compact_rajchman
  exact ⟨⟨fun h=>h32 (h43 (h14 h)),h12⟩,
    ⟨fun h=>h43 (h14 h),fun h=>h12 (h32 h)⟩,
    ⟨h14,fun h=>h12 (h32 (h43 h))⟩,
    ⟨fun h=>h35 (h43 (h14 h)),fun h=>h12 (h32 (h53 h))⟩,
    fun C hC p=>no_finiteSchatten_carried_coupling hP0 C hC p⟩

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.printed_ideal_norm_dichotomy_9_10_2

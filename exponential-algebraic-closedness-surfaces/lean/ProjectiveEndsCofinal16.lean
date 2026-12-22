module
public import ProjectiveEndsAllPlaces16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric
open scoped Classical NNReal
namespace EAC.ResultI.Pivot15.Ends
open Normal14 StrictCone
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra (BP 2) S]
  [IsScalarTower ℂ (BP 2) S] [FaithfulSMul (BP 2) S] [Algebra.IsIntegral (BP 2) S]
  {n:ℕ}
theorem inverse_bound [Algebra.FiniteType ℂ S] (s:Fin n→S)(r:ℝ):∃T:ℝ,∀τ:S→ₐ[ℂ]ℂ,¬exterior r (baseValue (d:=2) τ)→‖τ∘s‖≤T:=by
  let p:=fun i=>minpoly (BP 2) (s i)
  have gr:=Grows.sum Finset.univ (fun i:Fin n=>rootBound (p i)) (fun i=>rootBound_grows (p i))
  obtain ⟨d,M,bd⟩:=gr
  let t:ℝ≥0:=r.toNNReal
  refine ⟨((M*(1+t)^d:ℝ≥0):ℝ),fun τ ext=>?_⟩
  let u:=baseValue (d:=2) τ
  have ui (i:Fin 2):‖u i‖≤r:=by fin_cases i;exact le_of_not_gt (fun h=>ext (Or.inl h));exact le_of_not_gt (fun h=>ext (Or.inr h))
  have ub:‖u‖₊≤t:=by
    apply NNReal.coe_le_coe.mp;apply (pi_norm_le_iff_of_nonneg t.2).mpr;intro i
    exact (ui i).trans (Real.le_coe_toNNReal _)
  have radle:rad u≤1+t:=add_le_add_right ub 1
  apply (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr;intro i
  have root: (specializeAt (p i) u).eval (τ (s i))=0:=map_root (over_baseValue (d:=2) τ) (s i) _ (minpoly.aeval _ _)
  have sz:‖τ (s i)‖₊≤(∑j,rootBound (p j) u):=(root_le (p i) (minpoly.monic (Algebra.IsIntegral.isIntegral _)) u (τ (s i)) root).trans
    (Finset.single_le_sum (f:=fun j=>rootBound (p j) u) (fun _ _=>zero_le) (Finset.mem_univ i))
  exact_mod_cast sz.trans ((bd u).trans (mul_le_mul_right (pow_le_pow_left' radle d) M))
theorem coordinate_end [Module.Finite (BP 2) S] [Algebra.FiniteType ℂ S] (s:Fin n→S)
    (p:Vec n→Vec 2)(cp:Continuous p)(base:∀τ:S→ₐ[ℂ]ℂ,baseValue (d:=2) τ=p (τ∘s))
    (A B:Set (Vec n))(oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(r:ℝ)
    (cover:∀τ:S→ₐ[ℂ]ℂ,r<‖τ∘s‖→τ∘s∈A∪B):
    ∃T:ℝ,(∀τ:S→ₐ[ℂ]ℂ,T<‖τ∘s‖→τ∘s∈A) ∨ (∀τ:S→ₐ[ℂ]ℂ,T<‖τ∘s‖→τ∘s∈B):=by
  obtain ⟨R,cap⟩:=((isCompact_closedBall (0:Vec n) r).image cp).isBounded.exists_norm_le
  have cov (τ:S→ₐ[ℂ]ℂ) (ext:exterior R (baseValue (d:=2) τ)):τ∘s∈A∪B:=by
    apply cover τ;by_contra! small
    have h:=cap _ (mem_image_of_mem p (show τ∘s∈closedBall (0:Vec n) r by simpa [mem_closedBall,dist_zero_right] using small))
    rw [←base] at h
    exact ext.elim (fun z=>z.not_ge ((norm_le_pi_norm _ _).trans h)) (fun z=>z.not_ge ((norm_le_pi_norm _ _).trans h))
  obtain ⟨T,inv⟩:=inverse_bound s R
  refine ⟨T,?_⟩
  have ext (τ:S→ₐ[ℂ]ℂ) (far:T<‖τ∘s‖):exterior R (baseValue (d:=2) τ):=by by_contra no;exact far.not_ge (inv τ no)
  exact (all_place_end s A B oa ob dis R cov).imp (fun h τ far=>h τ (ext τ far)) (fun h τ far=>h τ (ext τ far))
end EAC.ResultI.Pivot15.Ends
end

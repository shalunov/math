module
public import StrictCornerResidue15
public import StrictComplementaryTangents15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d : ℕ} {W V : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}

theorem torus_nhdsWithin_neBot (d : ℕ) : NeBot (𝓝[{t : Vec d | Torus t}] 0) := by
  let g (z : ℂ) : Vec d := fun _ => z
  have h : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝[{t : Vec d | Torus t}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_pi_nhds.mpr fun _ => (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s:=({0} : Set ℂ)ᶜ)] with z hz
      exact fun _ => hz
  exact h.neBot

theorem quotient_volume (H : Submodule ℂ (Vec (d+2))) (two : finrank ℂ H = 2) :
    ∃ P : Matrix (Fin d) (Fin (d+2)) ℂ, P.mulVecLin.ker = H := by
  have dh := H.finrank_quotient_add_finrank
  have eq : finrank ℂ (Vec (d+2) ⧸ H) = finrank ℂ (Vec d) := by
    simp only [finrank_pi, Fintype.card_fin] at dh ⊢
    omega
  let e : (Vec (d+2) ⧸ H) ≃ₗ[ℂ] Vec d := LinearEquiv.ofFinrankEq _ _ eq
  let L := e.toLinearMap.comp H.mkQ
  refine ⟨L.toMatrix',?_⟩
  change L.toMatrix'.toLin'.ker = H
  rw [Matrix.toLin'_toMatrix']
  ext x
  change e (H.mkQ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero H

theorem volume_on_tangent {H : Submodule ℂ (Vec (d+2))} (P : Matrix (Fin d) (Fin (d+2)) ℂ)
    (ker : P.mulVecLin.ker = H) (L : Vec d →ₗ[ℂ] Vec (d+2)) (inj : Function.Injective L)
    (dis : Disjoint L.range H) : (P * L.toMatrix').det ≠ 0 := by
  intro zero
  obtain ⟨v,nz,hv⟩ := (P * L.toMatrix').exists_mulVec_eq_zero_iff.mpr zero
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec] at hv
  have hH : L v ∈ H := ker ▸ (show L v ∈ P.mulVecLin.ker from hv)
  exact nz (inj ((Submodule.disjoint_def.mp dis _ ⟨v,rfl⟩ hH).trans L.map_zero.symm))

/-- Exact remaining residue-detection input: a logarithmic volume which is
nonzero on an actual immersion has a monomial boundary chart on the same
irreducible W where its normalized Laurent pullback has a nonzero limit.
No tropical flat, cone, or complementary order determinant is stipulated. -/
def DetectResidue (W : Set (Point (d+2))) :=
  ∀ (P : Matrix (Fin d) (Fin (d+2)) ℂ) (w : Point (d+2)), w ∈ W →
  ∀ (p : Vec d) (s : Vec d → Vec (d+2)), AnalyticAt ℂ s p →
    (∀ᶠ t in 𝓝 p, Mero.moved w (s p) (s t) ∈ W) →
    (P * (fderiv ℂ s p).toLinearMap.toMatrix').det ≠ 0 →
    ∃ (C : Rows (d+2) d) (f : Vec d → Vec (d+2)) (u : Fin (d+2) → Vec d → ℂ),
      (∀ i, AnalyticAt ℂ (u i) 0) ∧ (∀ i, u i 0 ≠ 0) ∧
      (∀ᶠ t in 𝓝 (0:Vec d), Torus t → (∃ a ∈ W, a.2 = f t) ∧
        ∀ i, f t i = u i t * monMap C t i) ∧
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun t => (P * actualLogJac f t).det)
        (𝓝[{t : Vec d | Torus t}] 0) (𝓝 c)

theorem goodDirection_of_detectResidue (detect : DetectResidue W) (fib : FiberModel V R W)
    (hx : InitialComponent V X) (ft : FiberTest W X) : GoodDirection W X := by
  obtain ⟨B,t,O,s,op,hy,br,rk,sub,_,_,th⟩ := fiber_test_on_tangent hx ft
  let H := chartTangent s (imaginaryBase t)
  obtain ⟨P,hP⟩ := quotient_volume H rk
  obtain ⟨w,hw,_,_,p,b,ab,m,inj,dis⟩ := generic_complementary_log_tangent fib H rk th
    (fun i : Empty => nomatch i) (by intro i; exact nomatch i)
  obtain ⟨C,f,u,ha,nz,eq,c,nc,limit⟩ := detect P w hw p b ab m
    (volume_on_tangent P hP _ inj dis)
  have actual := log_volume_residue P C f u ha nz (eq.mono fun t h tor => (h tor).2)
  let := torus_nhdsWithin_neBot d
  have ndet := (tendsto_nhds_unique actual limit).trans_ne nc
  apply good_direction_of_corner fib hx H rk sub C _ (quotient_injective_of_order_det H P hP.ge C ndet)
  refine ⟨fun t i => u i t,continuousAt_pi.mpr (fun i => (ha i).continuousAt),nz,?_⟩
  filter_upwards [eq] with t ht tor
  obtain ⟨⟨w,hw,hf⟩,hv⟩ := ht tor
  exact ⟨w,hw,hf.trans (funext hv)⟩

end EAC.ResultI.StrictCone
end

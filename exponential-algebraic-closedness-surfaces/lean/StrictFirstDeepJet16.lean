module
public import StrictFirstPointwiseJets16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}{w:WeightedContact V}[(coordIdeal (addClosure V)).IsPrime]{c:ℂ}
variable {K:Type}[Field K]{g:Ring w→+*K}(P:∀a:K,Display (S:=Ring w) g a)(B:Rows k n)(Q:LaurentRing K k)
theorem deep_jet (inj:Function.Injective g){N:ℕ}(pos:0<N)(J:Fin N≃↥Q.coeff.support)(M:Matrix (Fin N) (Fin N) K)(nz:M.det≠0)
    (eq:∀ᶠj in goodFilter (S:=Ring w) (E:=Mero.M) (sigmaPlane w c),∀i:Fin N,
      Mero.D^[i.val] (sLaurent (S:=Ring w) (K:=K) (E:=Mero.M) (g:=g) (sigmaPlane w c) P (planeTags w c B) Q j)=
        ∑r:Fin N,(P (M r i)).read (sigmaPlane w c j)*planeTags w c B j (.ofAdd (J r).val)):
    ∃h g₀:Ring w,h≠0 ∧g₀≠0 ∧∃m:ℕ,∃marks:Fin m→Ring w×Ring w,∀j:Family w c,j.2.η 0 h≠0→
      ∀T:ℝ,1≤T→1/T≤‖j.2.η 0 g₀‖→(∀i,‖j.2.η 0 (marks i).1‖≤T∧‖j.2.η 0 (marks i).2‖≤T)→
      let f:=j.2.value (g:=g) P B Q
      let u:=fun r:Fin N=>j.2.η 0 (regRow _ (rowBlock B (J r).val))
      AnalyticAt ℂ f 0 ∧∃i₀:Fin N,(∀i,(u i).re≤(u i₀).re) ∧ ∃i:Fin N,
        1/(2*((N:ℝ)^2+1)*(T^(m+2))^2)<‖iteratedDeriv i.val (fun s=>(Real.exp (-(u i₀).re):ℂ)*f s) 0‖:=by
  have num:=center_rows P B Q J M eq
  let σ:=centerMap w c
  have inv:=finite_inverse (S:=Ring w) (K:=K) (E:=ℂ) σ P inj M nz
  obtain ⟨h,hn,both⟩:=(cut_iff (S:=Ring w) (E:=ℂ) σ).mp (num.and inv)
  obtain ⟨g₀,gn,m,marks,cost⟩:=matrix_control P M⁻¹ (1:Matrix (Fin N) (Fin N) K)
  refine ⟨h,g₀,hn,gn,m,marks,?_⟩;intro j jh T tp guard upper f u
  obtain ⟨⟨an,rows⟩,nz',iv⟩:=both j jh
  have cost':=cost (σ j) T tp guard upper
  refine ⟨an,?_⟩
  apply normalized_high pos _ (1:Matrix (Fin N) (Fin N) ℂ) nz' u f (T^(m+2)) (by positivity) _ _ _
  · rw [iv];exact cost'.1
  · intro i l;rw [Matrix.one_apply];split <;>simp only [norm_one,_root_.norm_zero]
    · exact one_le_pow₀ tp
    · positivity
  · simpa only [vecMul_one] using rows
end EAC.ResultI.Weighted15.Leaf16.First
end



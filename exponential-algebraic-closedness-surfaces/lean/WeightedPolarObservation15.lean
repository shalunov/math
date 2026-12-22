module
public import WeightedActualPolar15
public import WeightedPolarIntegral15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def polarEntry (D:TestLabel n→Vec n→ℝ) (i j:Fin n) (x:Vec n):ℂ:=
  polarCode (D (.inl i) x) (D (.inl j) x) (D (pairLabel i j 1 0) x) (D (pairLabel i j 0 1) x)

theorem polarEntry_local (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ) (dl:∀s,LocallyIntegrable (D s) μ) (i j:Fin n):
    LocallyIntegrable (polarEntry D i j) μ:=by
  apply locallyIntegrable_iff.mpr;intro K ck
  exact (polarCode_integral (μ.restrict K) _ _ _ _ ((dl (.inl i)).integrableOn_isCompact ck) ((dl (.inl j)).integrableOn_isCompact ck)
    ((dl (pairLabel i j 1 0)).integrableOn_isCompact ck) ((dl (pairLabel i j 0 1)).integrableOn_isCompact ck)).1

theorem polarEntry_eval (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ) (dl:∀s,LocallyIntegrable (D s) μ)
    (i j:Fin n) (g:C_c(Vec n,ℝ)):
    let F:=fun s=>∫x,D s x*g x ∂μ
    polarCode (F (.inl i)) (F (.inl j)) (F (pairLabel i j 1 0)) (F (pairLabel i j 0 1))=
      ∫x,(g x:ℂ)*polarEntry D i j x ∂μ:=by
  intro F
  let w:=fun s x=>g x*D s x
  have wi (s):Integrable (w s) μ:=(dl s).integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
  have eq (s):F s=∫x,w s x ∂μ:=by apply integral_congr_ae;exact ae_of_all _ fun x=>mul_comm ..
  simp only [eq]
  rw [←(polarCode_integral μ _ _ _ _ (wi (.inl i)) (wi (.inl j)) (wi (pairLabel i j 1 0)) (wi (pairLabel i j 0 1))).2]
  apply integral_congr_ae;apply ae_of_all;intro x;exact polarCode_scale ..

namespace ThreeData
theorem real_test_limit (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i j:Fin n) (g:C_c(Vec n,ℝ)):
    Tendsto (fun m=>T.act m (X i) (X j) (realCC g)) U (𝓝 (∫x,(g x:ℂ)*polarEntry D i j x ∂μ)):=by
  have l:=polarCode_lim (val (.inl i) g) (val (.inl j) g) (val (pairLabel i j 1 0) g) (val (pairLabel i j 0 1) g)
  rw [polarEntry_eval μ D dl i j g] at l
  apply l.congr;intro m
  rw [T.pair_diag,T.pair_diag];push_cast;exact polarCode_quad .. 

theorem diagonal_is_actual (T:ThreeData n I J) (U:Ultrafilter ℕ) (μ:Measure (Vec n)) (D:TestLabel n→Vec n→ℝ)
    (dl:∀s,LocallyIntegrable (D s) μ) (val:∀s g,Tendsto (fun m=>T.diagVal m s g) U (𝓝 (∫x,D s x*g x ∂μ)))
    (i:Fin n) (g:C_c(Vec n,ℝ)):
    (∫x,(g x:ℂ)*polarEntry D i i x ∂μ)=((∫x,D (.inl i) x*g x ∂μ):ℝ):=by
  let φ:=fun m=>T.act m (X i) (X i) (realCC g)
  have conj_eq (m):conj (φ m)=φ m:=mixed_real_conj T.prime T.upper T.π (fun _:Fin 1=>X i) (fun _=>X i) g g.continuous g.hasCompactSupport T.A T.B (width_pos _) (width_pos _)
  have r (m):((T.diagVal m (.inl i) g:ℝ):ℂ)=φ m:=by
    change ((φ m).re:ℂ)=φ m
    have e:=congrArg Complex.im (conj_eq m);simp only [Complex.conj_im] at e
    apply Complex.ext <;>simp <;>linarith
  exact tendsto_nhds_unique (T.real_test_limit U μ D dl val i i g) ((Complex.continuous_ofReal.continuousAt.tendsto.comp (val (.inl i) g)).congr r)
end ThreeData
end EAC.ResultI.Weighted15.Fan
end

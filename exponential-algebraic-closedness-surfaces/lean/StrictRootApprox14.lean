module
public import StrictNormalRoots14
public import StrictNormalFibres14
@[expose] public section
noncomputable section
open Set Polynomial Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Normal14
variable {d : ℕ}

theorem nonzero_frequently (c : BP d) (hn : c≠0) (u : Vec d) :
    ∃ᶠ v in 𝓝 u, MvPolynomial.eval v c ≠ 0 := by
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro v
  have an : AnalyticOnNhd ℂ (fun w : Vec d => MvPolynomial.eval w c) univ :=
    fun w _ => StrictCone.polynomial_analytic _ _
  have eq : (fun w : Vec d => MvPolynomial.eval w c) =ᶠ[𝓝 u] (fun _ => (0:ℂ)) := h
  exact (an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ _) eq (mem_univ v)).trans (map_zero _).symm

theorem seq_regular_roots (p : Polynomial (BP d)) (hm : p.Monic) (u : Vec d) (b : ℂ)
    (root : (spec p u).eval b=0) (c : BP d) (hn : c≠0) :
    ∃ v : ℕ → Vec d, ∃ w : ℕ → ℂ, Tendsto v atTop (𝓝 u) ∧ Tendsto w atTop (𝓝 b) ∧
      ∀ j, MvPolynomial.eval (v j) c ≠ 0 ∧ (spec p (v j)).eval (w j)=0 := by
  let Y : Set (Vec d × ℂ) := {q | MvPolynomial.eval q.1 c ≠ 0 ∧ (spec p q.1).eval q.2=0}
  have close : (u,b) ∈ closure Y := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have ball : ∀ᶠ v in 𝓝 u, v ∈ Metric.ball u ε := Metric.ball_mem_nhds _ hε
    obtain ⟨x,good,hx,s⟩ := ((nonzero_frequently c hn u).and_eventually
      (ball.and (roots_near_specialization p hm u b root ε hε))).exists
    obtain ⟨y,root,hy⟩ := s
    exact ⟨(x,y),⟨good,root⟩,by rw [Prod.dist_eq,max_lt_iff]; exact ⟨by simpa [dist_comm] using hx,hy⟩⟩
  obtain ⟨g,hg,lim⟩ := mem_closure_iff_seq_limit.mp close
  rw [nhds_prod_eq] at lim
  exact ⟨_,_,lim.fst,lim.snd,hg⟩

/-- A single ultrafilter preserves every ring identity simultaneously, even
when there are uncountably many coefficients/elements. No countable
diagonalization of elements of a complex algebra is used. -/
theorem pointwise_place_limit {R : Type} [CommRing R] [Algebra ℂ R]
    (U : Ultrafilter ℕ) (φ : ℕ → R →ₐ[ℂ] ℂ)
    (bounded : ∀ a : R, ∃ C : ℝ, ∀ᶠ j in (U:Filter ℕ), ‖φ j a‖≤C) :
    ∃ τ : R →ₐ[ℂ] ℂ, ∀ a : R, Tendsto (fun j => φ j a) (U : Filter ℕ) (𝓝 (τ a)) := by
  have lim (a : R) : ∃ x : ℂ, Tendsto (fun j => φ j a) (U : Filter ℕ) (𝓝 x) := by
    obtain ⟨C,hC⟩ := bounded a
    let V := U.map (fun j => φ j a)
    have mem : closedBall (0:ℂ) C ∈ V := by
      change ∀ᶠ j in (U : Filter ℕ), φ j a ∈ closedBall (0:ℂ) C
      simpa [mem_closedBall,dist_zero_right] using hC
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' V mem
    exact ⟨x,hx⟩
  choose x hx using lim
  let τ : R →ₐ[ℂ] ℂ :=
    { toFun := x
      map_zero' := tendsto_nhds_unique (hx 0) (by simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) (U:Filter ℕ) (𝓝 0)))
      map_one' := tendsto_nhds_unique (hx 1) (by simpa only [map_one] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) (U:Filter ℕ) (𝓝 1)))
      map_add' a b := tendsto_nhds_unique (hx _) (by simpa only [map_add] using (hx a).add (hx b))
      map_mul' a b := tendsto_nhds_unique (hx _) (by simpa only [map_mul] using (hx a).mul (hx b))
      commutes' z := tendsto_nhds_unique (hx _) (by simpa only [AlgHom.commutes] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => algebraMap ℂ ℂ z) (U:Filter ℕ) (𝓝 _))) }
  exact ⟨τ,hx⟩

end EAC.ResultI.Normal14
end

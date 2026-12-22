module
public import StrictRootApprox14
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.Normal14
variable {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S]

def Approximants (τ : S →ₐ[ℂ] ℂ) (a : S) :=
  ∃ ω : ℕ → S →ₐ[ℂ] ℂ, (∀ j,ω j a ≠ 0) ∧
    ∀ x : S, Tendsto (fun j => ω j x) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (τ x))

theorem normalized_dense {d : ℕ} [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S]
    [FaithfulSMul (BP d) S] [Algebra.IsIntegral (BP d) S] [ft : Algebra.FiniteType ℂ S]
    (τ : S →ₐ[ℂ] ℂ) (a : S) (ha : a ≠ 0) : Approximants τ a := by
  classical
  let f := τ.comp (IsScalarTower.toAlgHom ℂ (BP d) S)
  let u : Vec d := fun i => f (MvPolynomial.X i)
  let ev (v : Vec d) := MvPolynomial.aeval (R := ℂ) v
  have orig : f = ev u := MvPolynomial.algHom_ext (fun i => by simp [ev,u])
  have over : overPlace (ev u) τ := fun t => DFunLike.congr_fun orig t
  obtain ⟨z,hz⟩ := ft.out
  let _ : Finite {g : S →ₐ[ℂ] ℂ // overPlace (ev u) g} := fibre_finite (fun i : z => i.val)
    (by rw [Subtype.range_coe_subtype]; exact hz) _
  obtain ⟨w,_,hw⟩ := fibre_separator (ev u) τ over
  let p := minpoly (BP d) w
  have monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := BP d) w)
  have root : (spec p u).eval (τ w)=0 := map_root over w p (minpoly.aeval ..)
  obtain ⟨c,cn,hc⟩ := avoid_above_nonzero (R := BP d) a ha
  obtain ⟨v,y,limv,limy,good⟩ := seq_regular_roots p monic u (τ w) root c cn
  have choosej (j : ℕ) : ∃ ω : S →ₐ[ℂ] ℂ, overPlace (ev (v j)) ω ∧ ω w=y j := by
    apply lift_minroot
    exact (Polynomial.eval₂_eq_eval_map _).trans (good j).2
  choose ω ho hy using choosej
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have bound (x : S) : ∃ C : ℝ, ∀ᶠ j in (U : Filter ℕ), ‖ω j x‖≤C := by
    let m := minpoly (BP d) x
    obtain ⟨C,hC⟩ := roots_locally_bounded m (minpoly.monic (Algebra.IsIntegral.isIntegral _)) u
    exact ⟨C,((limv.mono_left ul).eventually hC).mono fun j hj =>
      hj (ω j x) (map_root (ho j) x m (minpoly.aeval ..))⟩
  obtain ⟨η,limη⟩ := pointwise_place_limit U ω bound
  have hη : overPlace (ev u) η := by
    intro t
    apply tendsto_nhds_unique (limη (algebraMap (BP d) S t))
    have eq : (fun j => ω j (algebraMap (BP d) S t)) = fun j => MvPolynomial.eval (v j) t :=
      funext fun j => ho j t
    rw [eq]
    exact (StrictCone.polynomial_analytic t u).continuousAt.tendsto.comp (limv.mono_left ul)
  have eη : η w=τ w := tendsto_nhds_unique (limη w) (by simpa only [hy] using (limy.mono_left ul))
  have eqη := hw η hη eη
  exact ⟨ω,fun j=>hc _ (good j).1 _ (ho j),eqη ▸ limη⟩

/-- Euclidean density of every nonempty principal open on complex closed
points of any affine integral variety. No smoothness of the limiting
closed point or of its Noether-normalization fibre is required. -/
theorem affine_dense [Algebra.FiniteType ℂ S] (τ : S →ₐ[ℂ] ℂ) (a : S) (ha : a≠0) :
    Approximants τ a := by
  obtain ⟨d,g,inj,int⟩ := exists_integral_inj_algHom_of_fg ℂ S
  let _ : Algebra (BP d) S := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP d) S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let _ : FaithfulSMul (BP d) S := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP d) S := ⟨int⟩
  exact normalized_dense (d := d) τ a ha

end EAC.ResultI.Normal14
end

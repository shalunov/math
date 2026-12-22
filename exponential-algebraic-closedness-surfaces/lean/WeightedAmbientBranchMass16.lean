module
public import WeightedCanonicalTargetBank16
public import WeightedSmoothOrderRead16
public import WeightedFramedDiscs16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
abbrev PhysPlane := ℂ × ℂ
structure PointNormalization (F:PhysPlane→ℂ)(p:PhysPlane) where
  dir:PhysPlane
  nonzero:dir≠0
  atlas:DiscAtlas (F ∘ framedHomeo p dir nonzero) 0 0
theorem point_normalization {F:PhysPlane→ℂ}{p:PhysPlane}(an:AnalyticAt ℂ F p)(zero:F p=0)(non:¬F=ᶠ[𝓝 p]0):Nonempty (PointNormalization F p):=by
  obtain ⟨v,n,⟨a⟩⟩:=normalized_plane_germ an zero non;exact ⟨⟨v,n,a⟩⟩
namespace PointNormalization
variable {F:PhysPlane→ℂ}{p:PhysPlane}
def branch (A:PointNormalization F p)(i:Fin A.atlas.size):ℂ→PhysPlane:=
  (framedHomeo p A.dir A.nonzero) ∘ A.atlas.φ i
def mass (A:PointNormalization F p)(G:PhysPlane→ℂ):ℕ:=
  ∑j,(analyticOrderAt (G ∘ A.branch j) 0).toNat
theorem graph_le (A:PointNormalization F p)(γ:ℂ→PhysPlane)(τ:PhysPlane→ℂ)(aτ:AnalyticAt ℂ τ p)
    (graph:∀ᶠu in 𝓝 p,F u=0→γ (τ u)=u)(G:PhysPlane→ℂ)(hg:AnalyticAt ℂ (G ∘ γ) (τ p)):
    (analyticOrderAt (G ∘ γ) (τ p)).toNat≤A.mass G:=by
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have ae:AnalyticAt ℂ e (0,0):=lineFrame_analytic .. 
  have ee:Tendsto e (𝓝 (0,0)) (𝓝 p):=by simpa only [ctr] using ae.continuousAt.tendsto
  let i:Fin A.atlas.size:=⟨0,A.atlas.nonempty⟩
  let τ':=τ ∘ e
  let γ':=e.symm ∘ γ
  have gc:(G ∘ e) ∘ γ'=G ∘ γ:=by funext s;change G (e (e.symm (γ s)))=_;rw [e.apply_symm_apply];rfl
  have te:τ' (0,0)=τ p:=congrArg τ ctr
  have re:=order_on_smooth_graph A.atlas i γ' τ' (aτ.comp_of_eq ae ctr) (by
    filter_upwards [ee.eventually graph] with u h hu;change e.symm (γ (τ (e u)))=u
    rw [h hu,e.symm_apply_apply]) (G∘e) (by rw [gc,te];exact hg)
  rw [gc,te] at re
  have eq:analyticOrderAt (G ∘ A.branch i) 0=analyticOrderAt (G ∘ γ) (τ p):=re
  rw [←eq];exact Finset.single_le_sum (f:=fun j=>(analyticOrderAt (G ∘ A.branch j) 0).toNat) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)

theorem divisor_le_mass (A:PointNormalization F p)(γ:ℂ→PhysPlane)(τ:PhysPlane→ℂ)(aτ:AnalyticAt ℂ τ p)
    (graph:∀ᶠu in 𝓝 p,F u=0→γ (τ u)=u)(G:PhysPlane→ℂ){r:ℝ}(s:ℂ)(sp:s∈closedBall (0:ℂ) r)
    (free:τ p=s)(an:AnalyticOnNhd ℂ (G ∘ γ) (closedBall 0 r)):
    divisor (G ∘ γ) (closedBall 0 r) s≤(A.mass G:ℤ):=by
  have e:=graph_le A γ τ aτ graph G (free ▸ an s sp)
  rw [free] at e;rw [an.divisor_apply sp]
  exact_mod_cast (show ((analyticOrderAt (G ∘ γ) s).map (fun n:ℕ=>(n:ℤ))).untop₀≤((A.mass G:ℕ):ℤ) from by
    generalize eq:analyticOrderAt (G ∘ γ) s=j at e ⊢;cases j using ENat.recTopCoe with
    | top=>simp
    | coe j=>simpa using (show (j:ℤ)≤A.mass G by exact_mod_cast e))
end PointNormalization
end EAC.ResultI.Weighted15.Divisor16
end

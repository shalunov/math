module
public import StrictDiagonalFibres15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n m q N : ℕ}

/-- Two-sided convergence on the affine chart. Upper convergence is tested on every subsequence;
lower convergence supplies actual affine points at every sufficiently late index. -/
def AffineReturn (X:ℕ→Set (Vec n)) (S:Set (Vec n)) : Prop :=
  (∀(j:ℕ→ℕ),Tendsto j atTop atTop→∀(x:ℕ→Vec n), (∀k,x k∈X (j k))→∀z,Tendsto x atTop (𝓝 z)→z∈S)
  ∧ ∀z∈S,∀ε:ℝ,0<ε→∀ᶠ j in atTop,∃x∈X j,dist x z<ε

theorem affine_cons_cone (X:Set (Vec n)) {x:Vec n} (hx:x∈X) (D:Vec (n+1)) (nD:D 0≠0) :
    Fin.cons 1 (diagAffine D x)∈coneTranslate X D := by
  let t:ℝ:=‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 x)‖
  have nt:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ray_denom x)
  refine ⟨affineRay x,subset_closure ⟨x,hx,rfl⟩, (t:ℂ)/D 0,div_ne_zero nt nD,?_⟩
  funext i; refine Fin.cases ?_ (fun j=>?_) i
  · change (1:ℂ)=((t:ℂ)/D 0)*(D 0*((t⁻¹:ℝ) • (1:ℂ)))
    simp only [Complex.real_smul,Complex.ofReal_inv];field_simp
  · change D j.succ*x j/D 0=((t:ℂ)/D 0)*(D j.succ*((t⁻¹:ℝ) • x j))
    simp only [Complex.real_smul,Complex.ofReal_inv];field_simp

/-- The true affine supports of translated fibres converge after *any* nondegenerate
projectivized limit of their ordinary Chow polynomials. The representation of each polynomial
may change by a scalar, or even by an identity of the fixed monomial bank. -/
theorem actual_affine_return (v:HExp q (n+1) m) (X:ℕ→Set (Vec n)) (c:ℕ→Vec m)
    (D:ℕ→Vec (n+1)) (nd:∀j i,D j i≠0)
    (hit:∀j H,HEval v (c j) H=0 ↔∃z∈projectiveLocus (X j),‖z‖=1∧Through H z)
    (C:ℕ→Vec m) (same:∀j H,HEval v (C j) H=0 ↔HEval v (scaledRecord v (c j) (D j)) H=0)
    (s:Vec m) (lim:Tendsto C atTop (𝓝 s)) (nz:∃J,HEval v s J≠0) :
    AffineReturn (fun j=>diagAffine (D j) '' X j) {z | Fin.cons 1 z∈HSupport v s} := by
  let Y j:=coneTranslate (X j) (D j)
  have inc (j):Y j⊆HSupport v (C j):=by
    rintro _ ⟨w,hw,b,nb,rfl⟩ H th
    apply (same j H).mpr
    rw [scaled_heval]
    exact (hit j _).mpr ⟨w,hw,projective_norm _ hw,(scaled_through _ _ _).mpr ((through_scale nb).mp th)⟩
  have Yhit (j H):HEval v (C j) H=0→∃y∈Y j,‖y‖=1∧Through H y :=
    fun h=>(cone_incidence _ _ _ _ (nd j) (hit j) H).mp ((same j H).mp h)
  constructor
  · intro j top x mem z xlim
    have mem' (k):Fin.cons 1 (x k)∈Y (j k):=by
      obtain ⟨w,hw,e⟩:=mem k
      rw [←e];exact affine_cons_cone _ hw _ (nd _ _)
    have ct:Continuous (fun x:Vec n=>Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 x):=by
      apply continuous_pi;intro i;refine Fin.cases continuous_const (fun k=>continuous_apply k) i
    have nn:Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 z≠0:=by intro he;exact one_ne_zero (congrFun he 0)
    exact projective_upper v C s Y lim inc top mem' nn (ct.continuousAt.tendsto.comp xlim)
  · intro z hz ε ep
    filter_upwards [actual_lower_chow v C s Y lim inc Yhit nz z hz (ε/2) (half_pos ep)] with j ⟨y,hy,ny,near⟩
    obtain ⟨w,hw,ew⟩:=Metric.mem_closure_iff.mp (cone_affine_closure (X j) (D j) hy ny) (ε/2) (half_pos ep)
    exact ⟨w,hw,(dist_triangle w (affinePart y) z).trans_lt (by rw [dist_comm w]; linarith)⟩
end EAC.ResultI.Return14
end

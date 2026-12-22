module
public import ECCountOccupiedAngles16
public import ECCountFiniteProjection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP HP.Uniform StrictCone Return14 Toric16 Toric16.General16 Normal14
variable {n d:ℕ}
def roundedRows (N:Matrix (Fin d) (Fin n) ℝ)(m:ℕ):Rows d n:=fun j i=>⌊(m:ℝ)*N j i⌋

theorem round_limit_real (x:ℝ):Tendsto (fun m:ℕ=>(⌊(m:ℝ)*x⌋:ℝ)/(m:ℝ)) atTop (𝓝 x):=by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (1/ε)),
      eventually_gt_atTop (0:ℕ)] with m ge pos
  have mp:0<(m:ℝ):=by exact_mod_cast pos
  have large:1<ε*(m:ℝ):=by linarith [(div_lt_iff₀ ep).mp ge]
  have l:=Int.floor_le ((m:ℝ)*x)
  have h:=Int.lt_floor_add_one ((m:ℝ)*x)
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ mp];nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ mp];nlinarith

theorem rounded_limit (N:Matrix (Fin d) (Fin n) ℝ):
    Tendsto (fun m=>scaledRows (roundedRows N m) m) atTop (𝓝 (fun j i=>(N j i:ℂ))):=by
  apply tendsto_pi_nhds.mpr;intro j;apply tendsto_pi_nhds.mpr;intro i
  simpa only [scaledRows,roundedRows,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,Function.comp_def] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (round_limit_real (N j i))

/-- Denominator-uniform positive angular occupancy for genuine character fibres:
the same component A works for the whole sequence, for all prescribed target moduli,
and for all growing denominator floors. Each recorded winding is witnessed by a
distinct actual torus point avoiding every lower-dimensional exclusion. -/
theorem physical_grid_density {W:Set (Point n)}(cl:ClosedG W)(fixed:∀p∈W,p.1=0)(upper:¬AtLeast W Prod.snd (d+1))
    {J:Type} [Fintype J](E:J→Set (Point n))(ec:∀j,ClosedG (E j))(small:∀j,¬AtLeast (E j) Prod.snd d)
    (N:Matrix (Fin d) (Fin n) ℝ)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)(sp:U⊆N.mulVec '' Trop W):
    ∃A⊆W,Model A d ∧∃D K:ℕ,0<D ∧0<K ∧∀ᶠ m:ℕ in atTop,∀r:Space d,
      ∃u:Vec d,Torus u ∧logvec u=r ∧∃s:Finset (Vec n),
      (∀y∈s,(0,y)∈A∧(∀j,(0,y)∉E j)∧monMap (roundedRows N m) y=u) ∧
      (m/D)^d≤K*(s.image (branchKey (roundedRows N m))).card:=by
  classical
  obtain ⟨A,ss,model,D,dp,all⟩:=many_finite_fibres cl fixed upper E ec small N U op ne sp
  obtain ⟨K,kp,lim⟩:=effective_angle_count model.closed d
  refine ⟨A,ss,model,D,K,dp,kp,?_⟩
  filter_upwards [(rounded_limit N).eventually all,eventually_ge_atTop D] with m hm md
  intro r;obtain ⟨u,ut,ur,fin,e,es⟩:=hm m md _ rfl r
  let s:Finset (Vec n):=Finset.univ.map e
  have good(y)(h:y∈s):(0,y)∈A∧(∀j,(0,y)∉E j)∧monMap (roundedRows N m) y=u:=by
    obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp h;exact es k
  have bnd:=lim _ u fin s (fun y h=>⟨(good y h).1,(good y h).2.2⟩)
  exact ⟨u,ut,ur,s,good,by simpa [s,Fintype.card_pi] using bnd⟩
end EAC.ResultI.Phase15
end


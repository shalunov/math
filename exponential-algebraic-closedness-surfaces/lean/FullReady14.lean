module
public import LatentJet14
public import ChartFrechet14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

theorem full_smooth {G : Space 2 → Space 2} {r B m : ℕ} (hm : m < r)
    (hj : ∀ i, JetBound r B (fun u => G (twiceArg u) i)) {u} (hu : twice u) : ContDiffAt ℝ m G u := by
  let half (v : Space 2) : Space 2 := (1/2 : ℝ) • v
  have hhalf : ContDiffAt ℝ m half u := by
    apply contDiffAt_pi.mpr;intro j
    change ContDiffAt ℝ m (fun z : Space 2 => (1/2:ℝ)*z j) u
    exact contDiffAt_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.contDiffAt
  have cube' : cube (half u) := by
    intro j;change 0 < (1/2)*u j ∧ (1/2)*u j < 1
    constructor <;> linarith [(hu j).1,(hu j).2]
  apply contDiffAt_pi.mpr;intro i
  have H := ((hj i).contDiffOn hm).contDiffAt ((cube_open 2).mem_nhds cube')
  have eq (v : Space 2) : twiceArg (half v) = v := by
    funext j;change 2*((1/2)*v j) = v j;ring
  simpa only [Function.comp_def,eq] using H.comp u hhalf

theorem powered_smooth {G : Space 2 → Space 2} {f : Space 2 → ℝ} {D : Set (Space 2)}
    (dom : ∀ u, twice u → G u ∈ D)
    (hloc : ∀ v ∈ D, ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h)
    {m r : ℕ} (hr : 0 < r) (s : Option Bool) (hs : ∀ u, twice u → ContDiffAt ℝ m G u) {u} (hu : twice u) :
    ContDiffAt ℝ m (G ∘ vparam r s) u ∧ ContDiffAt ℝ m (f ∘ (G ∘ vparam r s)) u := by
  have hpar : ContDiffAt ℝ m (vparam r s) u := by
    have P (j : Fin 2) : ContDiffAt ℝ m (fun z : Space 2 => z j) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.contDiffAt
    apply contDiffAt_pi.mpr;intro j;fin_cases j
    · exact P 0
    change ContDiffAt ℝ m (fun z : Space 2 => (halfOffset s+halfSlope s*z 1)^r) u
    exact (contDiffAt_const.add (contDiffAt_const.mul (P 1))).pow _
  have hG := (hs _ (vparam_inside hr s hu)).comp u hpar
  refine ⟨hG,?_⟩
  obtain ⟨h,ha,he⟩ := hloc _ (dom _ (vparam_inside hr s hu))
  have hInto : Tendsto (G ∘ vparam r s) (𝓝 u) (𝓝[D] ((G ∘ vparam r s) u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hG.continuousAt,?_⟩
    filter_upwards [twice_open.mem_nhds hu] with z hz;exact dom _ (vparam_inside hr s hz)
  exact (ha.contDiffAt.comp u hG).congr_of_eventuallyEq (he.comp_tendsto hInto)

theorem twice_from_cube {u : Space 2} (hu : cube u) : twice (twiceArg u) := by
  intro j;change 0 < 2*u j ∧ 2*u j < 2;constructor <;> linarith [(hu j).1,(hu j).2]

theorem composed_smooth {base g : Space 2 → Space 2} {m r B C : ℕ} (hm : m < r)
    (hbase : ∀ j, JetBound r B (fun u => base (twiceArg u) j))
    (hg : ∀ j, JetBound r C (fun u => g (twiceArg u) j)) (guard : ∀ u, twice u → cube (g u)) :
    ∀ u, twice u → ContDiffAt ℝ m (base ∘ (twiceArg ∘ g)) u := by
  intro u hu
  have ht : ContDiffAt ℝ m twiceArg (g u) := by
    apply contDiffAt_pi.mpr;intro j
    change ContDiffAt ℝ m (fun z : Space 2 => (2:ℝ)*z j) (g u)
    exact contDiffAt_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.contDiffAt
  exact (full_smooth hm hbase (twice_from_cube (guard u hu))).comp u (ht.comp u (full_smooth hm hg hu))

/-- A bounded affine function on a doubled interval has bounded first derivative
and vanishing higher derivatives, without dependence on the endpoint family. -/
theorem scalar_affine_bounds (l d : ℝ) (h : ∀ t ∈ Ioo (0:ℝ) 2, |l+d*t| ≤ 1) :
    |d| ≤ 2 ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, iteratedDeriv k (fun y : ℝ => l+d*y) t = 0 := by
  have h1 := abs_le.mp (h (1/2) (by norm_num))
  have h3 := abs_le.mp (h (3/2) (by norm_num))
  refine ⟨abs_le.mpr ⟨by linarith [h1.2,h3.1],by linarith [h1.1,h3.2]⟩,?_⟩
  intro k hk t
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : deriv (fun y : ℝ => l+d*y) = fun _ => d := by
    funext y;exact (by simpa using (((hasDerivAt_id' y).const_mul d).const_add l).deriv)
  rw [show 2+n = (1+n)+1 by omega,iteratedDeriv_succ',e,iteratedDeriv_const]
  simp

theorem coordinate_power {r : ℕ} (hr : 0 < r) :
    ∃ C : ℕ, ∀ G : Space 2 → Space 2, Triangular G → (∀ u, twice u → inBox (G u)) → (∀ a ∈ Ioo (0:ℝ) 2, ∀ i : Fin 2, ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1,
      |iteratedDeriv j (fun y => G ![a,y^r] i) t| ≤ C) := by
  obtain ⟨C,H⟩ := actual_uniform hr 2
  refine ⟨C,?_⟩
  intro G hG hb a ha i
  obtain ⟨A,L,S,rfl⟩ := hG
  let x := if i=0 then A a else L a
  let d := if i=0 then 0 else S a
  have e (t : ℝ) : fibre A L S ![a,t] i = x+d*t := by
    fin_cases i <;> simp [fibre,x,d]
  have hp (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 2) : |x+d*t| ≤ 1 := by
    rw [← e];exact hb _ (twice_vec ha ht) i
  obtain ⟨hd,higher⟩ := scalar_affine_bounds _ _ hp
  have E (t : ℝ) : deriv (fun y : ℝ => x+d*y) t = d := by
    simpa using (((hasDerivAt_id' t).const_mul d).const_add x).deriv
  have H' := H (fun (_ t : ℝ) => x+d*t)
    (fun _ _ t ht => hp t ⟨ht.1,ht.2.trans (by norm_num)⟩)
    (fun _ _ t _ => by rw [E];exact hd)
    (fun _ _ _ _ => by fun_prop)
    (fun _ _ k hk _ => Or.inl (fun y _ z _ _ => by rw [higher k hk,higher k hk]))
    a ha
  simpa only [e] using H'
end EAC.ResultI.Count.HP.Uniform.Trace14
end

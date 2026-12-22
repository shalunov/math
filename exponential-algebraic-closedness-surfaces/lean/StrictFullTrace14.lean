module
public import StrictRealPlane14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n k : ℕ}

def realRows (A : Rows k n) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun j => ∑ i, (A j i : ℝ) • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)

theorem realRows_coord (A : Rows k n) (z : Fin n → ℝ) (j : Fin k) :
    realRows A z j = wt (A j) z := by simp [realRows,wt,LinearMap.sum_apply]

theorem real_rank (A : Rows k n) (hi : Indep A) : Function.Surjective (realRows A) := by
  intro y
  obtain ⟨z,hz⟩ := hi (liftWeight y)
  refine ⟨fun i => (z i).re,funext fun j => ?_⟩
  have eq := congrArg Complex.re (congrFun hz j)
  simpa [realRows_coord,wt,addMap,lin,liftWeight,Complex.mul_re] using eq

def traceLinear (s : Vec 2 →ₗ[ℂ] Vec n) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := realTrace s
  map_add' u v := by
    have hn : imaginaryBase (u+v) = imaginaryBase u + imaginaryBase v := by ext j; simp [imaginaryBase,mul_add]
    ext i; simp [realTrace,hn]
  map_smul' t v := by
    have he : imaginaryBase (t • v) = (t:ℂ) • imaginaryBase v := by
      ext j; simp [imaginaryBase,mul_left_comm]
    ext i; simp [realTrace,he,Complex.mul_re]

/-- For any-dimensional toric fibre, every vector in the relative kernel
sufficiently near a regular flat point is again in that same regular flat. -/
theorem locally_full_flat {W : Set (Point n)} {A : Rows 2 n} {w : Fin n → ℝ}
    (reg : w ∈ RegularFlat W A) :
    ∀ᶠ z in 𝓝 w, z ∈ (realRows A).ker → z ∈ RegularFlat W A := by
  filter_upwards [reg.2,regular_open_on_trop reg] with z h hz hker
  apply hz
  exact h.mpr fun j => (realRows_coord A z j).symm.trans (congrFun (show realRows A z = 0 from hker) j)

theorem linear_sheet_contact_of_full_trace {W : Set (Point n)} {X : Set (Vec n)} {A : Rows 2 n}
    (hi : Indep A) (dom : Dominant X (addMap A)) (reg : (RegularFlat W A).Nonempty)
    (s : Vec 2 →ₗ[ℂ] Vec n) (hs : ∀ u, s u ∈ X ∧ addMap A (s u) = u)
    (hl : ∀ x ∈ X, s (addMap A x) = x) (full : (traceLinear s).range = (realRows A).ker) :
    OrdinarySheet W X := by
  classical
  obtain ⟨w,hw⟩ := reg
  have inker : w ∈ (realRows A).ker := funext fun j => (realRows_coord A w j).trans
    (((mem_of_mem_nhds hw.2).mp hw.1) j)
  obtain ⟨v,hv⟩ : w ∈ (traceLinear s).range := full ▸ inker
  have ct : Continuous (traceLinear s) := (traceLinear s).toContinuousLinearMap.continuous
  have hit : ∀ᶠ u in 𝓝 v, realTrace s u ∈ RegularFlat W A := by
    have hto : Tendsto (traceLinear s) (𝓝 v) (𝓝 w) := hv ▸ ct.continuousAt.tendsto
    filter_upwards [hto.eventually (locally_full_flat hw)] with u hu
    exact hu (full ▸ LinearMap.mem_range_self (traceLinear s) u)
  obtain ⟨B,hB,op,hm⟩ := mem_nhds_iff.mp hit
  refine ⟨A,hi,dom,univ,isOpen_univ,s,?_,B,⟨v,hm⟩,op,fun z hz => ⟨mem_univ _,subset_closure (hB hz)⟩⟩
  intro u _
  exact ⟨s.toContinuousLinearMap.analyticAt u,(hs u).1,(hs u).2,
    mem_of_superset self_mem_nhdsWithin (fun x hx => hl x hx)⟩

/-- In dimension four, a complex plane containing no nonzero real vector
also gives ordinary contact for any toric surface fibre. Rank-nullity forces
the trace to fill the entire chosen two-dimensional real flat. -/
theorem ordinary_four_nonreal_plane {W : Set (Point 4)} {X : Set (Vec 4)}
    (hx : ClosedPrime X) (plane : finrank ℂ (Submodule.span ℂ X) = 2)
    (nonreal : ∀ z : Fin 4 → ℝ, liftWeight z ∈ Submodule.span ℂ X → z = 0)
    (gd : GoodDirection W X) : OrdinarySheet W X := by
  obtain ⟨A,hi,dom,reg⟩ := gd
  obtain ⟨s,hs,hl⟩ := linear_sheet hx plane dom
  apply linear_sheet_contact_of_full_trace hi dom reg s hs hl
  let T := traceLinear s
  let F := realRows A
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let x := s (imaginaryBase v)
    let z (j : Fin 4) := (x j).im
    have he : liftWeight z = (-Complex.I) • x := by
      funext j
      have hh : (x j).re = 0 := congrFun hv j
      apply Complex.ext <;> simp [liftWeight,z,Complex.mul_re,Complex.mul_im,hh]
    have hz : z = 0 := nonreal z (he ▸ (Submodule.span ℂ X).smul_mem _ (Submodule.subset_span (hs _).1))
    have x0 : x = 0 := by
      funext j
      exact Complex.ext (congrFun hv j) (congrFun hz j)
    have cb : imaginaryBase v = 0 := by
      calc _ = addMap A x := (hs _).2.symm
           _ = 0 := by rw [x0,← integralRows_apply]; exact map_zero _
    funext i
    simpa [imaginaryBase] using congrArg Complex.im (congrFun cb i)
  have le : T.range ≤ F.ker := by
    rintro _ ⟨v,rfl⟩
    exact funext fun j => (realRows_coord A _ j).trans (realTrace_kernel (hs _).2 j)
  have rank := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (real_rank A hi)] at rank
  have hker : finrank ℝ F.ker = 2 := by simp at rank; omega
  apply Submodule.eq_of_le_of_finrank_eq le
  rw [LinearMap.finrank_range_of_inj inj,hker]
  simp

end EAC.ResultI.StrictCone
end

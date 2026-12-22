module
public import StrictBasePoleOrder15
public import StrictMixedChow15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Algebra
namespace EAC.ResultI.StrictCone.Freeze15
open Return14
variable {d a n:ℕ} {J:Type} [Fintype J] {B:Set (Vec a)}

theorem OrderUnit.nonzero_punctured {f u:Vec (d+1)→ℂ} {x:Vec (d+1)} {k:ℤ} (A:OrderUnit f x k u) :
    ∀ᶠ z in 𝓝 x, z 0≠0→f z≠0 := by
  filter_upwards [A.1.continuousAt.eventually_ne A.2.1,A.2.2] with z nz eq z0
  rw [eq z0];exact mul_ne_zero (zpow_ne_zero _ z0) nz

def CoefficientsOn (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (A Q:J→CoordRing B) (h:CoordRing B)
    (x:Vec (d+1)) (k:J→ℤ) (u:J→Vec (d+1)→ℂ) : Prop :=
  (∀ᶠ z in 𝓝 x,z 0≠0→τ z h≠0 ∧ ∀j,τ z (Q j)≠0 ∧ (τ z (A j)/τ z (Q j)≠0 ↔ A j≠0)) ∧
    ∀j,A j≠0→OrderUnit (fun z=>τ z (A j)/τ z (Q j)) x (k j) (u j)

/-- Freeze the normalized coefficients of ANY finite list of projective
records, simultaneously retaining their common base open, supports and
all denominators. The exponents and joint analytic units come before the
choice of the imaginary center. The conclusion holds on an open neighborhood
of every chosen generic imaginary center, allowing continued perturbation. -/
theorem freeze_normalized_records (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (v:Fin d→ℝ) (pole:∀i,FinitePole (fun z=>τ z (variableAt B i)) (center v))
    (dense:∀U∈𝓝 (center v),∀q:CoordRing B,(∀z∈U,z 0≠0→τ z q=0)→∀y,∀hy:y∈B,atPoint B y hy q=0)
    (A Q:J→CoordRing B) (q:∀j,Q j≠0) (h:CoordRing B) (hn:h≠0) :
    ∃k:J→ℤ,∃u:J→Vec (d+1)→ℂ, ∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),CoefficientsOn τ A Q h x k u := by
  classical
  let T:=Option (Sum J J)
  let A' (j:J):CoordRing B:=if A j=0 then 1 else A j
  let F (t:T):CoordRing B:= t.elim h (Sum.elim A' Q)
  have ne:Nontrivial (CoordRing B):=nontrivial_of_ne h 0 hn
  have nF (t:T):F t≠0:=by
    cases t with
    | none=>exact hn
    | some t=> cases t with
      | inl j=>by_cases z:A j=0 <;> simp [F,A',z]
      | inr j=>exact q j
  obtain ⟨c,g,good⟩:=coordinate_orders B τ v pole dense F nF
  let k (j:J):ℤ:=c (some (.inl j))-c (some (.inr j))
  let u (j:J) (z:Vec (d+1)):=g (some (.inl j)) z/g (some (.inr j)) z
  refine ⟨k,u,good.mono ?_⟩
  intro b hb
  have near (t:T) : ∀ᶠ x in 𝓝 (center b), OrderUnit (fun z=>τ z (F t)) x (c t) (g t) := by
    filter_upwards [(hb t).1.eventually_analyticAt,(hb t).1.continuousAt.eventually_ne (hb t).2.1,(hb t).2.2.eventually_nhds] with x ax nx fx
    exact ⟨ax,nx,fx⟩
  filter_upwards [eventually_all.mpr near] with x hx
  have gH := (hx none).nonzero_punctured
  have gA (j:J):=hx (some (.inl j))
  have gQ (j:J):=hx (some (.inr j))
  have coef (j:J) (aj:A j≠0) : OrderUnit (fun z=>τ z (A j)/τ z (Q j)) x (k j) (u j) := by
    simpa [A',F,k,u,aj] using (gA j).div (gQ j)
  refine ⟨?_,coef⟩
  filter_upwards [gH,eventually_all.mpr (fun j=>(gQ j).nonzero_punctured),eventually_all.mpr (fun j=>(gA j).nonzero_punctured)] with z wh wq wa z0
  refine ⟨wh z0,fun j=>⟨wq j z0,?_⟩⟩
  by_cases az:A j=0
  · simp [az]
  simp only [az,ne_eq,not_false_eq_true,iff_true]
  exact div_ne_zero (by simpa [F,A',az] using wa j z0) (wq j z0)

/-- Direct ChowData specialization, including coefficients that are
identically zero, not just all-positive coordinate vectors. -/
theorem chow_O1 (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) (v:Fin d→ℝ)
    (pole:∀i,FinitePole (fun z=>τ z (variableAt B i)) (center v))
    (dense:∀U∈𝓝 (center v),∀q:CoordRing B,(∀z∈U,z 0≠0→τ z q=0)→∀y,∀hy:y∈B,atPoint B y hy q=0)
    (c:ChowData B n) (q:∀j,c.Q j≠0) (h:CoordRing B) (hn:h≠0) :
    ∃k:Fin c.m→ℤ,∃u:Fin c.m→Vec (d+1)→ℂ,∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),
       CoefficientsOn τ c.A c.Q h x k u :=
  freeze_normalized_records τ v pole dense c.A c.Q q h hn

end EAC.ResultI.StrictCone.Freeze15
end

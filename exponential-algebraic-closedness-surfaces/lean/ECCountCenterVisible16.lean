module
public import ECCountCenterGuard16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone StrictCone.Freeze15
variable {n h k l:ℕ} {V:Set (Point n)} {H:Rows h n} {S:Rows k n}
def VisibleReach (Γ:Set (Space k))(r:Space k)(N:Space k→ₗ[ℝ]Space k)(K:Submodule ℝ (Space k)):Prop:=
  ∃nk:∀x,N x∈K, IsClosed Γ ∧ canonicalVisible Γ N K nk⊆Γ ∧ PhysicalReach (canonicalVisible Γ N K nk) r N K

theorem PhysicalChow.visible_center {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D:PhysicalChow V H S) (σ:CoordRing (actualBase V H)→ₐ[ℂ]ℂ)(ok:σ D.h≠0)
    (τ:Vec (l+1)→CoordRing (actualBase V H)→ₐ[ℂ]ℂ) (v:Space l)
    {J:Type} (A Q:J→CoordRing (actualBase V H)) (c:CoordRing (actualBase V H))
    (o:D.guard.requests⊕J→ℤ) (u:D.guard.requests⊕J→Vec (l+1)→ℂ)
    (cert:CoefficientsOn τ (Sum.elim D.guard.value A) (Sum.elim (fun _=>1) Q) (c*D.h) (Freeze15.center v) o u)
    (N:Space k→ₗ[ℝ]Space k) (M:Submodule ℝ (Space k))(nk:∀x,N x∈M)
    (he:k=finrank ℝ M+2)(hd:D.C.d≤finrank ℝ M)
    (r:Space k) (f:E→ₗ[ℝ]Space k) (O:Set E) (e:E≃ₗ[ℝ]M) (ae:∀x,(e x).val=N (f x)):
    let Γ:=valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (Freeze15.center v)) (fun i=>(o (.inl (.inl i)):ℝ))
    ValuedSeed Γ r f O→VisibleReach Γ r N M:=by
  intro Γ seed
  exact ⟨nk,physical_reach_visible D.C D.inj (c*D.h) (residualTotal V H S) (D.valid_mul c)
    τ v _ _ (D.main_records τ _ A Q _ o u cert) (D.has_coeff σ ok) N M nk he hd r f O e ae seed⟩
end EAC.ResultI.Phase15
end

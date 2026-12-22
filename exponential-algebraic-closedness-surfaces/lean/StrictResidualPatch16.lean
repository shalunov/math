module
public import StrictResidualDimension16
public import StrictTransverseWedge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n a s:ℕ} {J:Type} [Fintype J]
def leftRows (m a:ℕ):Space (m+a)→ₗ[ℝ]Space m where
  toFun:=leftBlock
  map_add':=by intro x y;rfl
  map_smul':=by intro x y;rfl
theorem left_open (m a:ℕ):IsOpenMap (leftRows m a):=(leftRows m a).isOpenMap_of_finiteDimensional (by
  intro y;refine ⟨Fin.append y (0:Space a),?_⟩;funext i;exact Fin.append_left ..)

/-- The original block-rank argument does not need to prove that the active
factor lies in the span of a particular tropical facet. Projection of the
FULL open image in output coordinates already gives an open residual image. -/
theorem residual_open_patch {W:Set (Point (n+a))} (fix:∀p∈W,p.1=0) (prod:BlockProduct W)
    (big:Matrix (Fin (s+a)) (Fin (n+a)) ℝ) (small:Matrix (Fin s) (Fin n) ℝ)
    (eq:∀v,leftBlock (big.mulVec v)=small.mulVec (leftBlock v))
    (U:Set (Space (s+a))) (op:IsOpen U) (ne:U.Nonempty) (patch:U⊆big.mulVec '' Trop W):
    ∃D:Set (Space s),IsOpen D∧D.Nonempty∧D⊆small.mulVec '' Trop (residualSupport (a:=a) W):=by
  let f:=leftRows s a
  refine ⟨f '' U,left_open s a _ op,ne.image _,?_⟩
  rintro _ ⟨v,mem,rfl⟩;obtain ⟨w,hw,rfl⟩:=patch mem
  refine ⟨leftBlock w,residual_trop fix prod hw,?_⟩;exact (eq w).symm

theorem residual_wedge {W:Set (Point (n+a))} (cl:ClosedG W) (fix:∀p∈W,p.1=0) (prod:BlockProduct W)
    (upper:¬AtLeast W Prod.snd ((s+1)+a))
    (E:J→Set (Point (n+a))) (ec:∀j,ClosedG (E j)) (ep:∀j,BlockProduct (E j))
    (sm:∀j,¬AtLeast (E j) Prod.snd (s+a))
    (big:Matrix (Fin (s+a)) (Fin (n+a)) ℝ) (small:Matrix (Fin s) (Fin n) ℝ)
    (eq:∀v,leftBlock (big.mulVec v)=small.mulVec (leftBlock v))
    (U:Set (Space (s+a))) (op:IsOpen U) (ne:U.Nonempty) (patch:U⊆big.mulVec '' Trop W):
    ∃A:Set (Point n),A⊆residualSupport W∧Model A s ∧∃g:Vec s→Vec n,∃t:Vec s,
    AnalyticAt ℂ g t ∧Torus (g t) ∧(∀ᶠ z in 𝓝 t,(0,g z)∈A ∧∀j,(0,g z)∉residualSupport (E j)) ∧
    invariantForm (small.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  obtain ⟨D,do',dn,dp⟩:=residual_open_patch fix prod big small eq U op ne patch
  exact outside_exceptions _ (residual_closed cl) (fun _ h=>h.1) (residual_dimension prod upper)
    _ (fun j=>residual_closed (ec j)) (fun j=>residual_dimension (ep j) (sm j)) small D do' dn dp
end EAC.ResultI.Phase15
end

module
public import StrictOrdinaryPhysicalPatch16
public import StrictSlowNormalMinor16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
/-- The residual variety, nested unimodular frame, entire row pole orders,
and physical base slot are fixed *before* choosing a common mixed-record
center. That same center has an actual full-dimensional residual cone,
generic real leading terms and a genuine slow Jacobian minor. -/
theorem ordinary_joint_centers {R}(surf:Surface V)(model:FiberModel V R W)(L:OrdinaryLift V W X):
    ∃B:FullBlock L.physical (center L.v),Indep B.L ∧ actualBase V B.L=productBase (addClosure V) B.h ∧
    ∃F:ResidualFrame L B,∃Z:Set (Point n),∃z:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
    (∀p∈Z,monMap B.L p.2=z) ∧ ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
    Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧ (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
    ∃τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ,
      (∀ᶠ s in 𝓝 (center L.v),s 0≠0→baseSlot _ (τ s)=Fin.append (L.physical s) (expo (addMap B.L (L.physical s)))) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside B}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (actualBase V B.L)),(∀i,Q i≠0)→∀c:CoordRing (actualBase V B.L),c≠0→
        ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,CoefficientsOn τ A Q c (center b) k u ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical z)) (center b) (-((j q+1:ℕ):ℤ)) h) ∧
          Nonempty (SlicePatch L B F (imageClosure Z F.S) b) ∧
          (∃e:Fin 2 ↪ F.I,Function.Bijective (fun u:WeightCone 2=>fun i:Fin 2=>realRows F.S (L.DAt b u) (e i).val)):=by
  obtain ⟨B,bi,base,τ,slot,K,j,bd,gen⟩:=generic_ordinary_O1_O2 surf model L
  obtain ⟨F⟩:=fixed_frame L B
  obtain ⟨Z,z,cz,iz,sub,fix,cy,iy,im,rk,near⟩:=actual_reduced_patches model L B F
  refine ⟨B,bi,base,F,Z,z,cz,iz,sub,fix,cy,iy,im,rk,τ,slot,K,j,bd,?_⟩
  intro J inst A Q nz c nc
  obtain ⟨k,u,fr⟩:=gen A Q nz c nc
  exact ⟨k,u,(fr.and_eventually (near.and F.slow_minor)).mono (fun b h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1,h.2.2⟩)⟩
end EAC.ResultI.StrictCone.OrdLift16
end

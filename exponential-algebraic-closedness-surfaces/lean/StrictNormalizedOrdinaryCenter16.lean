module
public import StrictResidualProjection16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem CoordinatesAt.lattice_unchanged {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
    (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b))(q:Row n):
    RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q:=by
  let f:=replacement (F.pick C.e ∘ L.S)
  have fa:AnalyticAt ℂ f (center b):=replacement_analytic (((F.pick C.e).analyticAt _).comp an)
  have ft:Tendsto f (𝓝 (center b)) (𝓝 (center C.v)):=by simpa only [show f (center b)=center C.v from C.eq] using fa.continuousAt.tendsto
  have Gt:Tendsto C.G (𝓝 (center C.v)) (𝓝 (center b)):=by simpa only [C.atv] using C.analyticG.continuousAt.tendsto
  constructor
  · rintro ⟨u,a,eq⟩;refine ⟨u∘f,(show AnalyticAt ℂ u (f (center b)) from (show f (center b)=center C.v from C.eq).symm ▸ a).comp fa,?_⟩
    filter_upwards [ft.eventually eq,C.left] with z ez inv nz
    change u (f z)=_;have h:=ez (show f z 0≠0 from nz)
    change u (f z)=lin q (L.physical (C.G (f z))) at h;rwa [show C.G (f z)=z from inv] at h
  rintro ⟨u,a,eq⟩;refine ⟨u∘C.G,(show AnalyticAt ℂ u (C.G (center C.v)) from C.atv.symm ▸ a).comp C.analyticG,?_⟩
  filter_upwards [Gt.eventually eq,C.right] with z eq right nz;exact eq (right.2 ▸ nz)

/-- The residual variety, nested unimodular frame, entire row pole orders,
and physical base slot are fixed *before* choosing a common mixed-record
center. That same center has an actual full-dimensional residual cone,
generic real leading terms and a genuine slow Jacobian minor. -/
theorem ordinary_normalized_centers {R}(surf:Surface V)(model:FiberModel V R W)(L:OrdinaryLift V W X):
    ∃B:FullBlock L.physical (center L.v),Indep B.L ∧ actualBase V B.L=productBase (addClosure V) B.h ∧
    ∃F:ResidualFrame L B,∃Z:Set (Point n),∃z:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
    (∀p∈Z,monMap B.L p.2=z) ∧ ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
    Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧ (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
    ∃τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ,
      (∀ᶠ s in 𝓝 (center L.v),s 0≠0→baseSlot _ (τ s)=Fin.append (L.physical s) (expo (addMap B.L (L.physical s)))) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside B}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (actualBase V B.L)),(∀i,Q i≠0)→∀c:CoordRing (actualBase V B.L),c≠0→
        ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,∃C:CoordinatesAt F b,∃T:SlicePatch L B F (imageClosure Z F.S) b,
          CoefficientsOn (τ∘C.G) A Q c (center C.v) k (fun j=>u j∘C.G) ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h) ∧
          (∀q:Row n,RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q) ∧
          (∀u,C.read (C.J u)=u) ∧ (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0) ∧
          (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧
          ∃e:cutTarget L.A B.L≃ₗ[ℝ]C.read.ker,∀x,(e x).val=C.N (T.direction x):=by
  obtain ⟨B,bi,base,τ,slot,K,j,bd,gen⟩:=generic_ordinary_O1_O2 surf model L
  obtain ⟨F⟩:=fixed_frame L B
  obtain ⟨Z,z,cz,iz,sub,fix,cy,iy,im,rk,near⟩:=transverse_reduced_patches model L B F
  refine ⟨B,bi,base,F,Z,z,cz,iz,sub,fix,cy,iy,im,rk,τ,slot,K,j,bd,?_⟩
  intro J inst A Q nz c nc
  obtain ⟨k,u,fr⟩:=gen A Q nz c nc
  have an:∀ᶠb in 𝓝 L.v,AnalyticAt ℂ L.S (center b):=centers_cont.continuousAt.tendsto.eventually L.hol.eventually_analyticAt
  refine ⟨k,u,(fr.and_eventually (F.coordinates.and (near.and an))).mono ?_⟩
  rintro b ⟨⟨coeff,span,poles⟩,⟨C⟩,⟨T,trans⟩,an⟩
  obtain ⟨id,_,real⟩:=C.derivative an
  refine ⟨C,T,C.O1_pullback coeff,span,?_,C.lattice_unchanged an,id,real,C.residual_projection an T trans rk⟩
  intro q;obtain ⟨h,good⟩:=poles q;exact ⟨_,C.order_pullback good⟩
end EAC.ResultI.StrictCone.OrdLift16
end

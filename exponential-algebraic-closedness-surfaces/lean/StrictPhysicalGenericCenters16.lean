module
public import StrictPhysicalChowPatch16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem ordinary_guarded_centers {R}(surf:Surface V)(ranks:SelectorRanks V)(req:Request V R):
    ∃W,FiberModel V R W∧∀(X:Set (Vec n)) (L:OrdinaryLift V W X),
    ∃B:FullBlock L.physical (center L.v),Indep B.L ∧ actualBase V B.L=productBase (addClosure V) B.h ∧
    ∃F:ResidualFrame L B,∃D:PhysicalChow V B.L F.S,∃Z:Set (Point n),∃z:Vec B.h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
    (∀p∈Z,monMap B.L p.2=z) ∧ ClosedG (imageClosure Z F.S) ∧ Irred (imageClosure Z F.S) ∧
    Trop (imageClosure Z F.S)=(realRows F.S) '' Trop Z ∧ (finrank ℝ (cutTarget L.A B.L)+B.h+2=n) ∧
    ∃τ₀:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ,τ₀ D.h≠0∧
    Trop (imageClosure Z F.S)⊆Trop (toricSupport D.C.w (fun i=>τ₀ (D.C.A i))) ∧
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
  classical
  let J:=Σ a:ℕ,Σ m:ℕ,Rows a n×Rows m n
  letI : Countable J:=by dsimp [J,Rows,Matrix];infer_instance
  let H(i:J):Rows i.1 n:=i.2.2.1
  let S(i:J):Rows i.2.1 n:=i.2.2.2
  let D(i:J):PhysicalChow V (H i) (S i):=Classical.choice (physical_chow surf.1.1 surf.1.2.1 _ _)
  obtain ⟨W,model,keep⟩:=prepare_mixed_guards surf ranks req (fun i:J=>i.1) H (fun i=>(D i).h) (fun i=>(D i).hn)
  refine ⟨W,model,?_⟩
  intro X L
  obtain ⟨B,bi,base,τ,slot,K,j,bd,gen⟩:=generic_ordinary_O1_O2 surf model L
  obtain ⟨F⟩:=fixed_frame L B
  let idx:J:=⟨B.h,n-B.h,B.L,F.S⟩
  let d:PhysicalChow V B.L F.S:=D idx
  obtain ⟨Q,qw,qe⟩:=keep idx
  obtain ⟨Z,z,cz,iz,sub,fix,ret,cy,iy,im,rk,near⟩:=guarded_reduced_patches model L B F {Q} (countable_singleton _)
  obtain ⟨p,pz,non⟩:=ret Q (mem_singleton _) qw
  let pv:=model.sub (sub pz)
  let σ:=mixedPoint V B.L p pv
  have ng:σ d.h≠0:=(qe p pv).mp non
  obtain ⟨x,xf⟩:=model.fixed
  have same(y)(zy:y∈Z):mixedSlot B.L y=mixedSlot B.L p:=by
    unfold mixedSlot;rw [xf y (sub zy),xf p (sub pz),fix y zy,fix p pz]
  have cover:Trop (imageClosure Z F.S)⊆Trop (toricSupport d.C.w (fun i=>σ (d.C.A i))):=by
    rw [im];exact d.slice_trop surf.1.1 (sub.trans model.sub) pv ng same
  refine ⟨B,bi,base,F,d,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,?_⟩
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


module
public import ECCountOrdinaryGlobalReach16
public import OrdinaryActualReturnPath16
public import OrdinaryCodedRecenter16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
theorem ordinary_guarded_path {R}(surf:Surface V)(st:Strict V)(ranks:SelectorRanks V)(req:Request V R):
    ∃W,FiberModel V R W∧∀(X:Set (Vec n)), InitialComponent V X→FiberTest W X→∃L:OrdinaryLift V W X,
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
        ∃k:D.guard.requests⊕J→ℤ,∃u:D.guard.requests⊕J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,∃C:CoordinatesAt F b,∃T:SlicePatch L B F (imageClosure Z F.S) b,
          CoefficientsOn (τ∘C.G) (Sum.elim D.guard.value A) (Sum.elim (fun _=>1) Q) (c*D.h) (center C.v) k (fun j=>u j∘C.G) ∧
          Nonempty (OrdinaryPath C (valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(k (.inl (.inl i)):ℝ)))) ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h) ∧
          (∀q:Row n,RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q) ∧
          (∀u,C.read (C.J u)=u) ∧ (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0) ∧
          (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧
          ∃e:cutTarget L.A B.L≃ₗ[ℝ]C.read.ker,∀x,(e x).val=C.N (T.direction x):=by

  classical
  obtain ⟨W,model,process⟩:=ordinary_global_reach surf ranks req
  refine ⟨W,model,?_⟩
  intro X ic ft
  obtain ⟨L,code⟩:=physical_coded_lift surf st req model ic ft
  obtain ⟨B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,ready⟩:=process X L
  refine ⟨L,B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,?_⟩
  intro J inst A Q nz c nc
  obtain ⟨o,u,fr⟩:=ready A Q nz c nc
  have stable:=centers_cont (d:=2) |>.continuousAt |>.tendsto |>.eventually ((code_open code).and L.hol.eventually_analyticAt)
  refine ⟨o,u,(fr.and_eventually stable).mono ?_⟩
  rintro b ⟨⟨C,T,cert,reach,rest⟩,cb,an⟩
  let Γ:=valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(o (.inl (.inl i)):ℝ))
  have rep:=D.main_records (τ∘C.G) (center C.v) A Q (c*D.h) o (fun j=>u j∘C.G) cert
  obtain ⟨E,eq⟩:=concrete_chow_cells D.C D.inj (c*D.h) (residualTotal V B.L F.S) (D.valid_mul c) (τ∘C.G) C.v _ _ rep (D.has_coeff σ ng)
  exact ⟨C,T,cert,C.actual_path an (C.coded_physical cb) reach E eq,rest⟩
end EAC.ResultI.StrictCone.OrdLift16
end

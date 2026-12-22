module
public import ECCountCenterVisible16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
theorem ordinary_global_reach {R}(surf:Surface V)(ranks:SelectorRanks V)(req:Request V R):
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
        ∃k:D.guard.requests⊕J→ℤ,∃u:D.guard.requests⊕J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,∃C:CoordinatesAt F b,∃T:SlicePatch L B F (imageClosure Z F.S) b,
          CoefficientsOn (τ∘C.G) (Sum.elim D.guard.value A) (Sum.elim (fun _=>1) Q) (c*D.h) (center C.v) k (fun j=>u j∘C.G) ∧
          VisibleReach (valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(k (.inl (.inl i)):ℝ)))
             (realRows F.S (L.leading b)) C.N C.read.ker ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h) ∧
          (∀q:Row n,RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q) ∧
          (∀u,C.read (C.J u)=u) ∧ (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0) ∧
          (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧
          ∃e:cutTarget L.A B.L≃ₗ[ℝ]C.read.ker,∀x,(e x).val=C.N (T.direction x):=by
  classical
  obtain ⟨W,model,process⟩:=ordinary_valued_start surf ranks req
  refine ⟨W,model,fun X L=>?_⟩
  obtain ⟨B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,ready⟩:=process X L
  refine ⟨B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,?_⟩
  intro J inst A Q nz c nc
  obtain ⟨o,u,fr⟩:=ready A Q nz c nc
  refine ⟨o,u,fr.mono ?_⟩
  rintro b ⟨C,T,ofr,seed,leading,poles,same,idread,imag,kill,ker,e,ae⟩
  have rank:=reach_dimensions e.finrank_eq (component_upper_at_ordinary surf model L B F D) rk
  have t0:=PhysicalChow.visible_center (n:=n) (h:=B.h) (k:=n-B.h) (l:=2) (H:=B.L) (S:=F.S) (V:=V)
    (E:=↥(cutTarget L.A B.L)) D σ ng (τ∘C.G) C.v (J:=J) A Q c o (fun j=>u j∘C.G) ofr
  have t1:=t0 C.N C.read.ker (show ∀x,C.N x∈C.read.ker from kill) rank.1 rank.2
  have t2:=t1 (realRows F.S (L.leading b)) T.direction T.O e ae
  have out:=t2 seed
  exact ⟨C,T,ofr,out,leading,poles,same,idread,imag,kill,ker,e,ae⟩
end EAC.ResultI.StrictCone.OrdLift16
end

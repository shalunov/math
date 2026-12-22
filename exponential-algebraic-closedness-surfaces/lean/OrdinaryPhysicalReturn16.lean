module
public import OrdinaryGuardedCorrection16
public import OrdinaryRegisteredReturn16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
theorem ordinary_physical_return {R}(surf:Surface V)(st:Strict V)(ranks:SelectorRanks V)(req:Request V R):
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
      ∀{J:Type} [Fintype J] (E:J→ChowData (actualBase V B.L) (n-B.h)),(∀e i,(E e).Q i≠0)→(∀e,∃i,(E e).A i≠0)→
      ∀c:CoordRing (actualBase V B.L),c≠0→∃k:D.guard.requests⊕pullSlots E→ℤ,∃u:D.guard.requests⊕pullSlots E→Vec 3→ℂ,
        ∃ᶠ b in 𝓝 L.v,∃C:CoordinatesAt F b,∃T:SlicePatch L B F (imageClosure Z F.S) b,
          let G:=valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(k (.inl (.inl i)):ℝ))
          Nonempty (ReturnData C τ G D E c k u) ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h) ∧
          (∀q:Row n,RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q) ∧
          (∀u,C.read (C.J u)=u) ∧ (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0) ∧
          (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧
          ∃e:cutTarget L.A B.L≃ₗ[ℝ]C.read.ker,∀x,(e x).val=C.N (T.direction x):=by
  classical
  obtain ⟨W,model,process⟩:=ordinary_guarded_path surf st ranks req
  refine ⟨W,model,?_⟩
  intro X ic ft
  obtain ⟨L,B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,ready⟩:=process X ic ft
  refine ⟨L,B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,?_⟩
  intro J inst E den live c nc
  obtain ⟨o,u,fr⟩:=ready (fun l:pullSlots E=>(E l.1).A l.2) (fun l:pullSlots E=>(E l.1).Q l.2) (fun l=>den l.1 l.2) c nc
  refine ⟨o,u,fr.mono ?_⟩
  rintro b ⟨C,T,cert,⟨path⟩,gen,poles,rest⟩
  exact ⟨C,T,registered_return D E live σ ng τ c o u cert j poles path,gen,poles,rest⟩
end EAC.ResultI.StrictCone.OrdLift16
end

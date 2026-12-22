module
public import StrictActualValuedSeed16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option backward.isDefEq.respectTransparency false in
theorem ordinary_valued_start {R}(surf:Surface V)(ranks:SelectorRanks V)(req:Request V R):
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
          ValuedSeed (valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(k (.inl (.inl i)):ℝ)))
             (realRows F.S (L.leading b)) T.direction T.O ∧
          (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
          (∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h) ∧
          (∀q:Row n,RegularRow (L.physical∘C.G) (center C.v) q ↔ RegularRow L.physical (center b) q) ∧
          (∀u,C.read (C.J u)=u) ∧ (∀i:F.I,∀u:WeightCone 2,(fderiv ℂ C.res (imagCenter C.v) (liftWeight u) i.val).im=0) ∧
          (∀z,C.read (C.N z)=0) ∧ C.N.ker=C.J.range ∧
          ∃e:cutTarget L.A B.L≃ₗ[ℝ]C.read.ker,∀x,(e x).val=C.N (T.direction x):=by
  classical
  obtain ⟨W,model,process⟩:=ordinary_guarded_centers surf ranks req
  refine ⟨W,model,fun X L=>?_⟩
  obtain ⟨B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,ready⟩:=process X L
  letI :(coordIdeal (actualBase V B.L)).IsPrime:=coordPrime _ (mixed_prime surf.1.1 surf.1.2.1 B.L)
  refine ⟨B,bi,base,F,D,Z,z,cz,iz,sub,fix,cy,iy,im,rk,σ,ng,cover,τ,slot,K,j,bd,?_⟩
  intro J inst A Q nz c nc
  let AA:D.guard.requests⊕J→CoordRing (actualBase V B.L):=Sum.elim D.guard.value A
  let QQ:D.guard.requests⊕J→CoordRing (actualBase V B.L):=Sum.elim (fun _=>1) Q
  have qn(i):QQ i≠0:=by cases i with
    | inl i=>exact one_ne_zero
    | inr i=>exact nz i
  obtain ⟨o,u,fr⟩:=ready AA QQ qn (c*D.h) (mul_ne_zero nc D.hn)
  refine ⟨o,u,fr.mono ?_⟩
  rintro b ⟨C,T,ofr,rest⟩
  let φ:=τ∘C.G
  have oh:∀s,D.guard.value s≠0→OrderUnit (fun z=>φ z (D.guard.value s)) (center C.v) (o (.inl s)) (u (.inl s)∘C.G):=by
    intro s sn
    simpa [AA,QQ,φ] using ofr.2 (.inl s) sn
  have og:∀ᶠ z in 𝓝 (center C.v),z 0≠0→φ z D.guard.h≠0:=by
    filter_upwards [ofr.1] with z h nz
    have n:φ z D.h≠0:=right_ne_zero_of_mul ((map_mul (φ z) c D.h) ▸ (h nz).1)
    exact (D.active _ n).2
  have ac:D.C.A≠0:=by
    obtain ⟨H,h⟩:=(D.active _ ng).1.2.2.2.2.1
    intro zero
    simp [zero,HEval] at h
  have ct:Continuous (T.direction : (cutTarget L.A B.L)→WeightCone (n-B.h)):= by
    apply LinearMap.continuous_of_finiteDimensional (𝕜:=ℝ) (E:=cutTarget L.A B.L) (F':=WeightCone (n-B.h))
  have seed:=seed_patch (E:=cutTarget L.A B.L) D.guard ac σ (D.active _ ng).2 φ C.v (fun j=>o (.inl j)) (fun j=>u (.inl j)∘C.G) oh og
    (realRows F.S (L.leading b)) T.direction ct T.O T.op T.ne T.scale T.pos
    (fun x hx s sn sm=>cover (T.patch x hx s sn sm))
  exact ⟨C,T,ofr,seed,rest⟩
end EAC.ResultI.StrictCone.OrdLift16
end


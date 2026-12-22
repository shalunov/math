module
public import OrdinaryCommonFace16
public import OrdinaryReachedPhase16
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Return14 Phase15 Freeze15 Freeze15.Rows FlatSlice16 Tropical
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
variable {J:Type} [Fintype J]
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ) {a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
/-- The phase target is supplied *after* the w,δ and all translated projective
records are fixed, so subsequent transverse selection cannot alter the path. -/
structure Landing (D:Option J→LiveBank base (n-B.h) τ (center C.v)) where
  P:Cell (Space (n-B.h))
  rat:rationalCell P
  sub:P.carrier⊆Γ
  whole:∀ᶠ t:ℝ in atTop,(Real.log t)⁻¹ • T.rho t∈P.carrier
  w:Fin (n-B.h)→ℚ
  mem:(fun i=>(w i:ℝ))∈P.carrier
  δ:Space (n-B.h)
  records:∀i,T.ids (D i) w δ
  U:Set (Space (finrank ℝ C.read.ker))
  op:IsOpen U
  ne:U.Nonempty
  patch:U⊆T.normMap '' {u|u∈P.S ∧ ∀j,P.active (fun i=>(w i:ℝ)) j → P.a j u≤0}
  recurrent:∀target:Tor (n-B.h),∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor (n-B.h),
      Tendsto (fun m=>angle (fun i=>(T.physicalAt (R m) i).im)) atTop (𝓝 θ) ∧
      ∀z y,diagV (Fin.cons 1 (Phase15.scale (θ-target))) y∈HSupport (T.freeze (D z)).data.w (T.freeze (D z)).s ↔
        y∈HSupport (T.freeze (D z)).data.w (T.freeze (D z)).s
theorem land (D:Option J→LiveBank base (n-B.h) τ (center C.v))
    (inj:Function.Injective (D none).data.w)(Y:Set (Vec (a+(n-B.h))))(valid:∀ω:CoordRing base→ₐ[ℂ]ℂ,ω (D none).h≠0→(D none).data.valid Y ω)
    (same:Γ=valuedSupport (D none).data.w (T.freeze (D none)).residue (fun i=>((D none).order i:ℝ)))
    (j:{q:Row n//q∈outside B}→ℕ)(o2:∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h):
    Nonempty (T.Landing D):=by
  obtain ⟨R⟩:=T.common_records (D none) inj Y valid same
  obtain ⟨w,mem,δ,main,other,U,op,ne,su⟩:=R.all (fun i:J=>D (some i))
  exact ⟨⟨R.P,R.rat,R.sub,R.whole,w,mem,δ,(fun i=>i.rec main other),U,op,ne,su,T.phase_reach D j o2⟩⟩
end OrdinaryPath

abbrev pullSlots {a k:ℕ}{base:Set (Vec a)} (E:J→ChowData base k):= (i:J) × Fin (E i).m
structure ReturnData (C:CoordinatesAt F b)(τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(Γ:Set (Space (n-B.h)))
    (D:PhysicalChow V B.L F.S)(E:J→ChowData (actualBase V B.L) (n-B.h))(c:CoordRing (actualBase V B.L))
    (o:D.guard.requests⊕pullSlots E→ℤ)(u:D.guard.requests⊕pullSlots E→Vec 3→ℂ) where
  T:OrdinaryPath C Γ
  banks:Option J→LiveBank (actualBase V B.L) (n-B.h) (τ∘C.G) (center C.v)
  data:∀i,(banks i).data=i.elim D.C E
  common:∀i,(banks i).h=c*D.h
  mOrder:HEq (banks none).order (fun i:Fin D.C.m=>o (.inl (.inl i)))
  mUnit:HEq (banks none).unit (fun i:Fin D.C.m=>u (.inl (.inl i))∘C.G)
  eOrder:∀i,HEq (banks (some i)).order (fun j:Fin (E i).m=>o (.inr ⟨i,j⟩))
  eUnit:∀i,HEq (banks (some i)).unit (fun j:Fin (E i).m=>u (.inr ⟨i,j⟩)∘C.G)
  landing:T.Landing banks

theorem registered_return (D:PhysicalChow V B.L F.S)(E:J→ChowData (actualBase V B.L) (n-B.h))
    (live:∀e,∃i,(E e).A i≠0)(σ:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(ok:σ D.h≠0)
    (τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(c:CoordRing (actualBase V B.L))
    (o:D.guard.requests⊕pullSlots E→ℤ)(u:D.guard.requests⊕pullSlots E→Vec 3→ℂ)
    (repr:CoefficientsOn (τ∘C.G) (Sum.elim D.guard.value (fun l:pullSlots E=>(E l.1).A l.2)) (Sum.elim (fun _=>1) (fun l:pullSlots E=>(E l.1).Q l.2)) (c*D.h) (center C.v) o (fun j=>u j∘C.G))
    (j:{q:Row n//q∈outside B}→ℕ)(o2:∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h):
    let G:=valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(o (.inl (.inl i)):ℝ))
    OrdinaryPath C G→Nonempty (ReturnData C τ G D E c o u):=by
  intro G T
  let main:LiveBank (actualBase V B.L) (n-B.h) (τ∘C.G) (center C.v):=
    ⟨D.C,c*D.h,_,_,D.main_records (τ∘C.G) (center C.v) _ _ (c*D.h) o (fun j=>u j∘C.G) repr,D.has_coeff σ ok⟩
  let ex(i:J):LiveBank (actualBase V B.L) (n-B.h) (τ∘C.G) (center C.v):=
    ⟨E i,c*D.h,fun l=>o (.inr ⟨i,l⟩),fun l=>u (.inr ⟨i,l⟩)∘C.G,⟨repr.1.mono fun z hz nz=>⟨(hz nz).1,fun l=>(hz nz).2 (.inr ⟨i,l⟩)⟩,fun l=>repr.2 (.inr ⟨i,l⟩)⟩,live i⟩
  let K:=fun i:Option J=>i.elim main ex
  obtain ⟨w⟩:=T.land K D.inj (residualTotal V B.L F.S) (D.valid_mul c) rfl j o2
  exact ⟨⟨T,K,fun i=>i.rec rfl (fun _=>rfl),fun i=>i.rec rfl (fun _=>rfl),HEq.rfl,HEq.rfl,fun _=>HEq.rfl,fun _=>HEq.rfl,w⟩⟩
end EAC.ResultI.StrictCone.OrdLift16
end

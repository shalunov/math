module
public import ECCountPhysicalGuard16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem original_guarded_window {rel:Point n→Prop}{f:(Coord n→ℂ)→ℂ}(prin:Principal V rel f)(cv:ClosedG V)(iv:Irred V)
    (D:PhysicalChow V B.L F.S)(A:MarkedFamily B.L F.S D f)
    (σ:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(ok:σ D.h≠0)
    (τ:Vec 3→CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)
    (P:MvPolynomial (Fin n) ℂ)(guard:∀g:Vec 2→Vec n,∀v,AnalyticAt ℂ g v→Function.Injective (fderiv ℂ g v)→
        (∀ᶠz in 𝓝 v,g z∈addClosure V)→eval (g v) P≠0→Exhausts (addClosure V) g v)
    (pguard:CoordRing (actualBase V B.L))(read:∀(ω:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(x:Vec n)(y:Vec B.h),
        baseSlot _ ω=Fin.append x y→ω pguard=eval x P)
    (slot:∀ᶠs in 𝓝 (center C.v),s 0≠0→baseSlot _ (τ (C.G s))=Fin.append (L.physical (C.G s)) (hVal (B:=B) (L.physical (C.G s))))
    (o:D.guard.requests⊕pullSlots A.E→ℤ)(u:D.guard.requests⊕pullSlots A.E→Vec 3→ℂ)
    (repr:CoefficientsOn (τ∘C.G) (Sum.elim D.guard.value (fun l:pullSlots A.E=>(A.E l.1).A l.2)) (Sum.elim (fun _=>1) (fun l:pullSlots A.E=>(A.E l.1).Q l.2))
      ((A.h₀*pguard)*D.h) (center C.v) o (fun j=>u j∘C.G))
    (T:OrdinaryPath C (valuedSupport D.C.w (fun i=>if D.C.A i=0 then 0 else u (.inl (.inl i)) (C.G (center C.v))) (fun i=>(o (.inl (.inl i)):ℝ))))
    (an:AnalyticAt ℂ L.S (center b))(generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)
    (j:{q:Row n//q∈outside B}→ℕ)(o2:∀q:{q:Row n//q∈outside B},∃h,OrderUnit (fun z=>lin q.val (L.physical (C.G z))) (center C.v) (-((j q+1:ℕ):ℤ)) h)
    (size:D.C.d≤finrank ℝ C.read.ker):Nonempty (Window V rel):=by
  classical
  let c:=A.h₀*pguard
  let main:LiveBank (actualBase V B.L) (n-B.h) (τ∘C.G) (center C.v):=
    ⟨D.C,c*D.h,_,_,D.main_records (τ∘C.G) (center C.v) _ _ (c*D.h) o (fun j=>u j∘C.G) repr,D.has_coeff σ ok⟩
  let ex(i:Fin A.N):LiveBank (actualBase V B.L) (n-B.h) (τ∘C.G) (center C.v):=
    ⟨A.E i,c*D.h,fun l=>o (.inr ⟨i,l⟩),fun l=>u (.inr ⟨i,l⟩)∘C.G,⟨repr.1.mono fun z hz nz=>⟨(hz nz).1,fun l=>(hz nz).2 (.inr ⟨i,l⟩)⟩,fun l=>repr.2 (.inr ⟨i,l⟩)⟩,A.live i⟩
  let banks:=fun i:Option (Fin A.N)=>i.elim main ex
  let Z:=fun i:Option (Fin A.N)=>i.elim (residualTotal V B.L F.S) A.Z
  have inj (i):Function.Injective (banks i).data.w:=by cases i with | none=>exact D.inj | some i=>exact A.inj i
  have valid (i)(ω:CoordRing (actualBase V B.L)→ₐ[ℂ]ℂ)(nz:ω (banks i).h≠0):(banks i).data.valid (Z i) ω:=by
    cases i with
    | none=>exact D.valid_mul c ω nz
    | some i=>
      change ω ((A.h₀*pguard)*D.h)≠0 at nz
      simp only [map_mul,mul_ne_zero_iff] at nz;exact A.valid ω nz.1.1 i
  obtain ⟨land⟩:=T.land banks D.inj (residualTotal V B.L F.S) (D.valid_mul c) rfl j o2
  obtain ⟨R,rt,θ,ph,z₀,iso,off⟩:=land.isolated_physical generic an inj Z valid size (fun i=>(A.small i).trans_le size) rfl
  have near:∀ᶠs in 𝓝 (center C.v),s 0≠0→τ (C.G s) A.h₀≠0 ∧τ (C.G s) pguard≠0:=by
    filter_upwards [repr.1] with s hp h
    have z:= (hp h).1;change τ (C.G s) ((A.h₀*pguard)*D.h)≠0 at z;simp only [map_mul,mul_ne_zero_iff] at z;exact z.1
  refine T.window_at_isolation prin cv iv R rt θ ph an P ?_ guard slot banks Z rfl inj valid ?_ z₀ iso off
  · filter_upwards [near,slot] with s ns bs sn;exact (read _ _ _ (bs sn)) ▸ (ns sn).2
  · filter_upwards [near] with s ns sn;exact A.detects _ (ns sn).1
end EAC.ResultI.StrictCone.OrdLift16
end



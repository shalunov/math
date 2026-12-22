module
public import StrictSelectedInitial16
public import StrictTranslatedValuedCone16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
variable {m n q d:ℕ}
def bindMask {T:Type} [Zero T] (I:Finset (Fin m)) (f:Fin m→T) (i:Fin m):T:=if i∈I then f i else 0
structure GuardedChow (V:HExp q (n+1) m) (A:Fin m→R) where
  h:R
  hn:h≠0
  P:Finset (Fin m)→Fin n→Polynomial R
  pn:∀s i,P s i≠0
  G:Set (Finset (Fin m))
  supp:∀τ:R→ₐ[ℂ]ℂ,τ h≠0→∀i,τ (A i)≠0↔A i≠0
  good:∀τ:R→ₐ[ℂ]ℂ,τ h≠0→∀s,
    ((toricSupport V (fun i=>τ (bindMask s A i))).Nonempty ↔ s∈G) ∧
    (s∈G→∃y:Vec n,(0,y)∈toricSupport V (fun i=>τ (bindMask s A i))∧∀i,(P s i).eval₂ τ.toRingHom (y i)=0)

theorem guarded_chow (V:HExp q (n+1) m) (A:Fin m→R):Nonempty (GuardedChow V A):=by
  classical
  obtain ⟨h,hn,G,P,pn,good⟩:=generic_face_patterns V (fun s:Finset (Fin m)=>bindMask s A)
  let f(i:Fin m):R:=if A i=0 then 1 else A i
  have fn(i):f i≠0:=by by_cases hi:A i=0 <;> simp [f,hi]
  let s:=∏i,f i
  have sn:s≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>fn i
  have split(τ:R→ₐ[ℂ]ℂ)(ok:τ (h*s)≠0):τ h≠0 ∧∀i,τ (f i)≠0:=by
    rw [map_mul,mul_ne_zero_iff] at ok
    exact ⟨ok.1,fun i=>Finset.prod_ne_zero_iff.mp (show (∏i,τ (f i))≠0 by simpa [s] using ok.2) _ (Finset.mem_univ i)⟩
  refine ⟨⟨h*s,mul_ne_zero hn sn,P,pn,G,fun τ ok i=>?_,fun τ ok=>good τ (split τ ok).1⟩⟩
  by_cases hi:A i=0
  · simp [hi]
  · simpa [f,hi] using (split τ ok).2 i

variable {V:HExp q (n+1) m} {A:Fin m→R}
def GuardedChow.requests (D:GuardedChow V A) := Fin m ⊕ ((s:Finset (Fin m)) × (i:Fin n) × ↥(D.P s i).support)
noncomputable instance (D:GuardedChow V A):Fintype D.requests:=by classical unfold GuardedChow.requests;infer_instance
def GuardedChow.value (D:GuardedChow V A):D.requests→R:=Sum.elim A (fun j=>(D.P j.1 j.2.1).coeff j.2.2.val)

/-- One finite O1 request, fixed before the contact fibre, suffices for EVERY
trivial tropical direction of EVERY specialization on the principal open.
The complete weak minimizer cone at that direction, including its boundary,
has one fixed translate in the genuine nontrivial valued support. -/
theorem GuardedChow.seed (D:GuardedChow V A) (an:A≠0)
    (τ₀:R→ₐ[ℂ]ℂ) (ok:τ₀ D.h≠0)
    (τ:Vec (d+1)→R→ₐ[ℂ]ℂ) (x:Vec (d+1)) (o:D.requests→ℤ) (u:D.requests→Vec (d+1)→ℂ)
    (unit:∀j,D.value j≠0→OrderUnit (fun z=>τ z (D.value j)) x (o j) (u j))
    (p:ℕ→Vec (d+1)) (t:ℕ→ℝ) (pl:Tendsto p atTop (𝓝 x)) (tl:Tendsto t atTop atTop)
    (clk:∀ᶠ j in atTop,p j 0=(Real.exp (-t j):ℂ)) (live:∀ᶠj in atTop,τ (p j) D.h≠0)
    (v:Space n) (mem:v∈Trop (toricSupport V (fun i=>τ₀ (A i)))):
    let c:Vec m:=fun i=>if A i=0 then 0 else u (.inl i) x
    ∃z:Space n,∀y:Space n,(∀i,low c (costDir V v) i→low c (costDir V y) i)→
      z+y∈valuedSupport V c (fun i=>(o (.inl i):ℝ)):=by
  classical
  let c:Vec m:=fun i=>if A i=0 then 0 else u (.inl i) x
  have cLive(i):c i≠0↔A i≠0:=by
    by_cases hi:A i=0
    · simp [c,hi]
    · simp [c,hi,(unit (.inl i) hi).2.1]
  let b(i:Fin m):ℂ:=τ₀ (A i)
  have bc(i):b i≠0↔c i≠0:=(D.supp τ₀ ok i).trans (cLive i).symm
  have both(i):low b (costDir V v) i↔low c (costDir V v) i:=by simp only [low,bc]
  have bn:b≠0:=by intro e;apply an;funext i;by_contra h;exact ((D.supp τ₀ ok i).mpr h) (congrFun e i)
  have cn:c≠0:=by intro e;apply an;funext i;by_contra h;exact ((cLive i).mpr h) (congrFun e i)
  let I:=Finset.univ.filter (low c (costDir V v))
  have im(i):i∈I↔low c (costDir V v) i:=by simp [I]
  have em:(fun i=>τ₀ (bindMask I A i))=inCoeff b (costDir V v):=by
    funext i
    by_cases hi:i∈I
    · simp [bindMask,hi,inCoeff,(both i).mpr ((im i).mp hi),b]
    · simp [bindMask,hi,inCoeff,mt (both i).mp (mt (im i).mpr hi)]
  have gh:I∈D.G:=(D.good τ₀ ok I).1.mp (em ▸ tropical_face V bn mem)
  have maskLive:bindMask I A≠0:=by
    obtain ⟨i,hi⟩:=winner_exists c cn (costDir V v)
    have h:bindMask I A i≠0:=by simpa [bindMask,(im i).mpr hi] using (cLive i).mp hi.1
    exact fun eq=>h (congrFun eq i)
  let rep(i:Fin n)(j:↥(D.P I i).support):D.requests:=.inr ⟨I,i,j⟩
  have ods(i)(j:↥(D.P I i).support):OrderUnit (fun z=>τ z ((D.P I i).coeff j.val)) x (o (rep i j)) (u (rep i j)):=unit _ (Polynomial.mem_support_iff.mp j.2)
  have om(i)(hi:bindMask I A i≠0):OrderUnit (fun z=>τ z (bindMask I A i)) x (o (.inl i)) (u (.inl i)):=by
    by_cases mem:i∈I
    · have nz:A i≠0:=by simpa [bindMask,mem] using hi
      simpa [bindMask,mem,GuardedChow.value] using unit (.inl i) nz
    · simp [bindMask,mem] at hi
  obtain ⟨w,has⟩:=selected_initial V (bindMask I A) maskLive _ (D.pn I) D.h (fun τ ok=>(D.good τ ok I).2 gh)
    τ x _ _ ods _ _ om p t pl tl clk live
  have res:(fun i=>if bindMask I A i=0 then (0:ℂ) else u (.inl i) x)=inCoeff c (costDir V v):=by
    funext i;by_cases hi:i∈I
    · have hc:low c (costDir V v) i:=(im i).mp hi
      simp [bindMask,hi,c,(cLive i).mp hc.1,inCoeff,hc]
    · simp [bindMask,hi,inCoeff,mt (im i).mpr hi]
  rw [res] at has
  let K:Set (Space n):={y|∀i,low c (costDir V v) i→low c (costDir V y) i}
  obtain ⟨s,all⟩:=(translated_valued_cone V c cn (fun i=>(o (.inl i):ℝ)) v (fun i=>(w i:ℝ)) K (fun _ h=>h) has).exists
  exact ⟨(fun i=>(w i:ℝ))+s • v,all⟩
end EAC.ResultI.Phase15
end


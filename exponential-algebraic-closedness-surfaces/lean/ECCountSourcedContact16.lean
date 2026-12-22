module
public import ECCountSourcedValuation16
public import WeightedDefectiveContact16
@[expose] public section
noncomputable section
section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15
open Weighted15 Weighted15.Block16 Return14 Gauss StrictInitial Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
private theorem sourced_sum_quotient {T L:Type} [CommRing T] [Field L] (g:T→+*L)(r:Fin n→ℤ)(u:Fin n→T)(s:T):
    (∑j,(r j:L)*(g (u j)/g s))=g (∑j,(r j:T)*u j)/g s:=by
  simp only [map_sum,map_mul,map_intCast,Finset.sum_div,mul_div_assoc]
theorem sourced_peak_positive_case (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)(deg:trdeg ℂ D≤2)
    (s:D)(u:Fin n→D)(co:∀i,f (variableAt _ i)=algebraMap D _ (u i)/algebraMap D _ s)
    (a b:Fin n)(unit:u a=1)(tr:Transcendental ℂ (residue D (u b)/residue D (u a)))
    (l:ℕ)(lp:0<l)(sl:addVal D s=l)(van:∀i,residue D (∑j,(B i j:D)*u j)=0)
    (polar:¬∀i,s∣∑j,(B i j:D)*u j):SourcedContact V R:=by
  let g:=algebraMap D (FractionRing D)
  let row:=fun i=>∑j,(B i j:D)*u j
  have cr (i):intRow (f∘variableAt _) (B i)=g (row i)/g s:=by
    rw [intRow_eq]
    change (∑j,(B i j:FractionRing D)*f (variableAt _ j))=_
    calc
      _ = ∑j,(B i j:FractionRing D)*(g (u j)/g s):=Finset.sum_congr rfl fun j _=>congrArg ((B i j:FractionRing D)*·) (co j)
      _ = _:=sourced_sum_quotient g (B i) u s
  obtain ⟨π,ir⟩:=exists_irreducible D
  obtain ⟨k,kp,kl,c,d,fast,slow,cn,mv,j,dn⟩:=coefficients π ir s l sl u a b unit tr row van polar
  refine sourced_raw_valuation hq sf st M request B bs fd mini f fi π ir deg k l kp kl c d ?_ ?_ ⟨a,cn⟩ ⟨j,dn⟩ ?_
  · intro i;change g (c i)=_*f (variableAt _ i);rw [co];exact fast i
  · intro i;rw [cr];exact slow i
  · exact bank_rank k l d c _ _ (Or.inr (mem_range_self a)) (Or.inr (mem_range_self b)) (dilation_rank lp _ _ cn mv)
end EAC.ResultI.Pivot15
end
section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15
open Weighted15 Weighted15.Block16 Weighted15.BiProjective16 Ends Return14 Gauss StrictInitial Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
private theorem sourced_map_iline {A F:Type} [CommRing A] [CommRing F](g:A→+*F)(r:Fin n→ℤ)(v:Fin n→A):
   g (∑j,(r j:A)*v j)=∑j,(r j:F)*g (v j):=by simp
set_option maxHeartbeats 800000
theorem sourced_original_peak_or_finite (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (h:InitialComponent V X)(a:Fin n)(live:∃x∈X,x a≠0)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C):
    (SourcedContact V R) ∨ (atInfinity (addClosure V) (graphPoint B)\slowInfinity n m).Nonempty:=by
  let Y:Set (Vec (n+1)):=totalChart V a;let A:=CoordRing Y
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (physical_prime sf.1.2.1 h a live).1
  let N:=integralClosure A (FractionRing A)
  letI:Algebra.FiniteType ℂ N:=normalized_finiteType (R:=A)
  let ι:A→ₐ[ℂ]N:=normInclude (K:=ℂ)
  let y:=ι∘variableAt Y
  obtain ⟨Q,pr,dv,ht,over,unit,⟨b,bnz,tr⟩,l,lp,sl,_⟩:=original_peak_orders sf.1.2.1 h a live
  letI:Q.IsPrime:=pr;let T:=Localization.AtPrime Q;letI:IsDiscreteValuationRing T:=dv
  let s:=algebraMap A T (variableAt Y 0)
  let u (j:Fin n):=algebraMap A T (variableAt Y j.succ)
  let row (i:Fin m):=∑j,(B i j:T)*u j
  have ys (i):algebraMap N T (y i)=algebraMap A T (variableAt Y i):=rfl
  by_cases regular:∀i,s∣row i
  · right
    have val (τ:N→ₐ[ℂ]ℂ):τ∘y∈Y:=coord_place_actual Y (physical_prime sf.1.2.1 h a live).1 (τ.comp ι)
    have un:y a.succ=1:=by change ι (variableAt Y a.succ)=_;rw [total_unit h a live,map_one]
    have hold:y 0∈Q:=by
      change variableAt Y 0∈Q.comap (algebraMap A N);rw [over]
      change restrictCoord _ (variableAt Y 0)=0
      apply points_separate;intro p hp
      exact (atPoint_var _ _ _ _).trans ((peak_geometry h a live).2.2.1 p hp)
    have nz:y 0≠0:=fun e=>val_ne_zero sl ((ys 0).symm.trans ((congrArg (algebraMap N T) e).trans (map_zero _)))
    apply regular_finite_slow a B y val un Q hold nz
    intro i;obtain ⟨c,cc⟩:=regular i
    refine ⟨c,?_⟩
    calc
      c * algebraMap N T (y 0)=row i:=(mul_comm ..).trans cc.symm
      _ = _ := (sourced_map_iline (A:=N) (F:=T) (algebraMap N T) (B i) (fun j=>y j.succ)).symm
  left
  obtain ⟨θ,te,ker⟩:=peak_residue Q
  have res (v:A):θ v=IsLocalRing.residue T (algebraMap A T v):=(te v).trans rfl
  obtain ⟨iota,inj,ev⟩:=tail_embedding (Y:=StrictInitial.chart X a) (peak_geometry h a live).1 θ (ker.trans over)
  have eu (j):iota (variableAt (StrictInitial.chart X a) j)=IsLocalRing.residue T (u j):=(ev j).trans (res _)
  have van (i:Fin m):IsLocalRing.residue T (row i)=0:=by
    rw [show row i=∑j,(B i j:T)*u j from rfl,sourced_map_iline (IsLocalRing.residue T)]
    simpa only [←eu] using residue_kills (StrictInitial.chart X a) iota (B i) (fun z hz=>congrFun (fd.2.2.2.1 z hz.1) i)
  obtain ⟨f,fi,read⟩:=source_in_peak sf.1.2.1 h a live Q pr
  exact sourced_peak_positive_case hq sf st M request B bs fd mini f fi (peak_degree sf.1.2.1 h a live sf.2.2.2 Q pr)
    s u read a b unit tr l lp sl van regular
end EAC.ResultI.Pivot15
end
section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15.Pencil
open Weighted15 Weighted15.Block16 Return14 Gauss Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
theorem sourced_crossed_physical_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)(deg:trdeg ℂ D≤2)
    (s t h:D)(l:ℕ)(lh:2<l)(sn:s≠0)(s0:IsLocalRing.residue D s=0)
    (rel:t^l=s*h)(tr:Transcendental ℂ (IsLocalRing.residue D h))
    (u:Fin n→D)(v:Fin m→D)(a:Fin n)(b:Fin m)(un:u a=1)(vn:v b=1)
    (co:∀i,f (variableAt _ i)=algebraMap D _ (u i)/algebraMap D _ s)
    (br:∀i,intRow (f∘variableAt _) (B i)=algebraMap D _ (v i)/algebraMap D _ t):
    SourcedContact V R:=by
  obtain ⟨π,ir⟩:=exists_irreducible D
  obtain ⟨k,kp,kl,A,F,ta,sb,ind⟩:=ratio_orders s t h l lh sn s0 rel tr π ir
  let c (i:Fin n):=u i*↑F⁻¹
  let d (i:Fin m):=v i*↑A⁻¹
  have split:AlgebraicIndependent ℂ (![dilation k (d b),dilation (k*l) (c a)]:Fin 2→(cut D).ResidueField):=by
    simpa only [c,d,un,vn,one_mul,dilation] using ind
  have fs:IsLocalRing.residue D (c a)≠0:=by simpa [c,un] using ((F⁻¹).isUnit.map (IsLocalRing.residue D)).ne_zero
  have ds:IsLocalRing.residue D (d b)≠0:=by simpa [d,vn] using ((A⁻¹).isUnit.map (IsLocalRing.residue D)).ne_zero
  refine sourced_raw_valuation hq sf st M request B bs fd mini f fi π ir deg k (k*l) kp (by omega) c d ?_ ?_ ⟨a,fs⟩ ⟨b,ds⟩ ?_
  · intro i;change _=_*f (variableAt _ i);rw [co,sb];exact units_cleared π ir F (u i) _
  · intro i;rw [br,ta];exact units_cleared π ir A (v i) _
  · exact bank_rank k (k*l) d c _ _ (Or.inl (mem_range_self b)) (Or.inr (mem_range_self a)) split
end EAC.ResultI.Pivot15.Pencil
end
section
open Set Filter Topology Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 Pivot15 Pivot15.Ends Pivot15.Pencil Block16 Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
set_option maxHeartbeats 1500000
theorem sourced_mixed_point_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r,r<m→∀C:Rows r n,¬DefRows W X C)
    {p:World n m}(hp:p∈atInfinity (addClosure V) (graphPoint B))(ep:p∈Eslow n m)
    (near:p∈closure (atInfinity (addClosure V) (graphPoint B) \ Eslow n m)):
    SourcedContact V R:=by
  let S:=addClosure V
  have ps:ClosedPrime S:=additive_prime sf.1.2.1
  obtain ⟨a,b,ac,ys,fs,qs,approx⟩:=mixed_chart S B hp ep near
  let y:=chart a.succ b.succ p;let Y:=model S B a.succ b.succ
  have lt:(live S B a.succ b.succ).Nonempty:=by
    obtain ⟨_,⟨x,xs,rfl⟩,aa⟩:=((mem_closure_iff_frequently.mp (infinity_compact_member S B hp)).and_eventually ((active_open _ _).mem_nhds ac)).exists
    exact ⟨x,xs,aa⟩
  letI:(coordIdeal S).IsPrime:=coordPrime S ps
  let R0:=CoordRing S;let F:=FractionRing R0
  let A:=CoordRing Y;let s:=variableAt Y (fastSlot 0);let t:=variableAt Y (slowSlot 0)
  let u:=fun i:Fin n=>variableAt Y (fastSlot i.succ);let v:=fun i:Fin m=>variableAt Y (slowSlot i.succ)
  obtain ⟨j,ji,un,vn,sn,g,gi,eu,ev⟩:=recover_pivots S ps B a b lt
  letI:IsDomain A:=ji.isDomain j.toRingHom
  letI:Algebra.FiniteType ℂ A:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let ω:=atPoint Y y ys
  let m':=RingHom.ker ω.toRingHom
  obtain ⟨P,pp,sp,tp,sub⟩:=mixed_prime Y y ys (fastSlot 0) (slowSlot 0) approx
  letI:P.IsPrime:=pp;letI:m'.IsPrime:=RingHom.ker_isPrime _
  have tm:t∈m':=(atPoint_var Y y ys _).trans qs
  have deg:trdeg ℂ F≤2:=by
    rw [show trdeg ℂ F=trdeg ℂ R0 from fraction_trdeg R0]
    exact coordinate_degree S ps (additive_upper sf.2.2.2)
  obtain ⟨G⟩:=mixed_pencil j ji deg s t sn P m' sub sp tp tm
  let D:=G.D;let E:=FractionRing D
  let k: A→ₐ[ℂ]E:=(IsScalarTower.toAlgHom ℂ D E).comp G.f
  have ki:Function.Injective k:=(IsFractionRing.injective D E).comp G.fi
  let e:FractionRing A→ₐ[ℂ]E:=IsFractionRing.liftAlgHom ki
  have ee (x:A):e (algebraMap A _ x)=algebraMap D E (G.f x):=IsFractionRing.lift_algebraMap ki x
  refine sourced_crossed_physical_contact hq sf st M request B bs fd mini (e.comp g) (e.injective.comp gi) G.dim (G.f s) (G.f t) G.h G.l G.lt G.sn G.s0 G.rel G.tr
    (G.f∘u) (G.f∘v) a b ((congrArg G.f un).trans (map_one _)) ((congrArg G.f vn).trans (map_one _)) ?_ ?_
  · intro i;change e (g (variableAt S i))=algebraMap D E (G.f (u i))/algebraMap D E (G.f s)
    rw [eu,map_div₀,ee,ee]
  · intro i;rw [intRow_eq]
    change blockV B (e∘(g∘variableAt S)) i=algebraMap D E (G.f (v i))/algebraMap D E (G.f t)
    have hv:e (blockV B (g∘variableAt S) i)=blockV B (e∘(g∘variableAt S)) i:=blockV_map e.toRingHom _ _ _
    rw [←hv,ev,map_div₀,ee,ee]
end EAC.ResultI.Weighted15.BiProjective16
end
section
open Set Topology
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15 Pivot15.Ends Block16 StrictInitial
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem sourced_mixed_of_no_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (IC:InitialComponent V X)(B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r,r<m→∀C:Rows r n,¬DefRows W X C)
    (no:¬SourcedContact V R):
    ∃p∈atInfinity (addClosure V) (graphPoint B),p∈Eslow n m ∧p∈closure (atInfinity (addClosure V) (graphPoint B)\Eslow n m):=by
  obtain ⟨a,live⟩:=choose_initial_pivot IC
  exact from_finite_escape sf B fd ((sourced_original_peak_or_finite hq sf st M request IC a live B bs fd mini).resolve_left no)
end EAC.ResultI.Weighted15.BiProjective16
end
section
open Set
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15 Pivot15.Ends Block16 StrictInitial
variable {K:Type} [Field K] [Algebra ℂ K] {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem sourced_original_defective_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (IC:InitialComponent V X)(bad:FiberDefect W X):SourcedContact V R:=by
  by_contra no
  obtain ⟨m,B,bs,fd,mini⟩:=choose_saturated hq sf M bad
  obtain ⟨p,inf,hit,lim⟩:=sourced_mixed_of_no_contact hq sf st M request IC B bs fd mini no
  exact no (sourced_mixed_point_contact hq sf st M request B bs fd mini inf hit lim)
theorem sourced_original_selector_weighted (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    {poly:(Coord n→ℂ)→ℂ}(request:Principal V R poly)
    (IC:InitialComponent V X):FiberTest W X ∨SourcedContact V R:=
  (fiber_split (initial_split (selector_ranks sf st)) M X IC.1 IC.2.2.2.2.2).imp id (sourced_original_defective_contact hq sf st M request IC)
end EAC.ResultI.Weighted15.BiProjective16
end
end



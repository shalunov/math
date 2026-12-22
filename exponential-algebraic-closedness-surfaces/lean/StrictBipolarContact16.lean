module
public import StrictBiPivotRecovery16
public import StrictBiNormalJoin16
public import WeightedCrossedPhysical16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 Pivot15 Pivot15.Ends Pivot15.Pencil Block16 Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
set_option maxHeartbeats 1500000
theorem mixed_point_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r,r<m→∀C:Rows r n,¬DefRows W X C)
    {p:World n m}(hp:p∈atInfinity (addClosure V) (graphPoint B))(ep:p∈Eslow n m)
    (near:p∈closure (atInfinity (addClosure V) (graphPoint B) \ Eslow n m)):
    ∃h:WeightedContact V,h.onBase:=by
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
  refine crossed_physical_contact hq sf st M B bs fd mini (e.comp g) (e.injective.comp gi) G.dim (G.f s) (G.f t) G.h G.l G.lt G.sn G.s0 G.rel G.tr
    (G.f∘u) (G.f∘v) a b ((congrArg G.f un).trans (map_one _)) ((congrArg G.f vn).trans (map_one _)) ?_ ?_
  · intro i;change e (g (variableAt S i))=algebraMap D E (G.f (u i))/algebraMap D E (G.f s)
    rw [eu,map_div₀,ee,ee]
  · intro i;rw [intRow_eq]
    change blockV B (e∘(g∘variableAt S)) i=algebraMap D E (G.f (v i))/algebraMap D E (G.f t)
    have hv:e (blockV B (g∘variableAt S) i)=blockV B (e∘(g∘variableAt S)) i:=blockV_map e.toRingHom _ _ _
    rw [←hv,ev,map_div₀,ee,ee]
end EAC.ResultI.Weighted15.BiProjective16
end

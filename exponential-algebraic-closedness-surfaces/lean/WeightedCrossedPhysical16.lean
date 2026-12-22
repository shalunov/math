module
public import WeightedPositiveContact16
public import ProjectiveCrossingDilation15
@[expose] public section
noncomputable section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15.Pencil
open Weighted15 Weighted15.Block16 Return14 Gauss Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
theorem units_cleared (π:D)(ir:Irreducible π)(e:Dˣ)(z:D)(v:ℕ):
    let f:=algebraMap D (FractionRing D)
    f (z*↑e⁻¹)=f π^v*(f z/f ((e:D)*π^v)):=by
  intro f
  have en:f (e:D)≠0:=(e.isUnit.map f).ne_zero
  have ec:f (↑e⁻¹:D)=(f (e:D))⁻¹:=by apply mul_left_cancel₀ en;rw [←map_mul,Units.mul_inv,map_one,mul_inv_cancel₀ en]
  have pn:f π≠0:=fun h=>ir.ne_zero ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_mul,map_mul,map_pow,ec];field_simp
theorem crossed_physical_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)(deg:trdeg ℂ D≤2)
    (s t h:D)(l:ℕ)(lh:2<l)(sn:s≠0)(s0:IsLocalRing.residue D s=0)
    (rel:t^l=s*h)(tr:Transcendental ℂ (IsLocalRing.residue D h))
    (u:Fin n→D)(v:Fin m→D)(a:Fin n)(b:Fin m)(un:u a=1)(vn:v b=1)
    (co:∀i,f (variableAt _ i)=algebraMap D _ (u i)/algebraMap D _ s)
    (br:∀i,intRow (f∘variableAt _) (B i)=algebraMap D _ (v i)/algebraMap D _ t):
    ∃h:WeightedContact V,h.onBase:=by
  obtain ⟨π,ir⟩:=exists_irreducible D
  obtain ⟨k,kp,kl,A,F,ta,sb,ind⟩:=ratio_orders s t h l lh sn s0 rel tr π ir
  let c (i:Fin n):=u i*↑F⁻¹
  let d (i:Fin m):=v i*↑A⁻¹
  have split:AlgebraicIndependent ℂ (![dilation k (d b),dilation (k*l) (c a)]:Fin 2→(cut D).ResidueField):=by
    simpa only [c,d,un,vn,one_mul,dilation] using ind
  have fs:IsLocalRing.residue D (c a)≠0:=by simpa [c,un] using ((F⁻¹).isUnit.map (IsLocalRing.residue D)).ne_zero
  have ds:IsLocalRing.residue D (d b)≠0:=by simpa [d,vn] using ((A⁻¹).isUnit.map (IsLocalRing.residue D)).ne_zero
  refine from_raw_valuation hq sf st M B bs fd mini f fi π ir deg k (k*l) kp (by omega) c d ?_ ?_ ⟨a,fs⟩ ⟨b,ds⟩ ?_
  · intro i;change _=_*f (variableAt _ i);rw [co,sb];exact units_cleared π ir F (u i) _
  · intro i;rw [br,ta];exact units_cleared π ir A (v i) _
  · exact bank_rank k (k*l) d c _ _ (Or.inl (mem_range_self b)) (Or.inr (mem_range_self a)) split
end EAC.ResultI.Pivot15.Pencil
end

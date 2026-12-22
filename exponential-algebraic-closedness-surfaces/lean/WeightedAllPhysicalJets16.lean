module
public import WeightedSpatialMotion16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]{k:ℕ}
variable {I F:Type}[Field F](B:DifferentialLeaf R)[Algebra F (T B.L)]
theorem all_spatial_derivatives
    (x y:Fin k→R)(u:R)(full:IsFull x y u)(unit:B.δ (embedOld B u)=1)
    (lgen:∀j,B.δ (embedOld B (y j))=embedOld B (y j)*B.δ (embedOld B (x j)))
    (Δ:Derivation F (T B.L) (T B.L))(rd:∀p:B.L[X],Δ (inc p)=inc (pder B.δ p))
    (φ:I→R→ₐ[ℂ]E)(time:I→ℂ)(D:I→Derivation ℂ E E)
    (log:∀i j,D i (φ i (y j))=φ i (y j)*D i (φ i (x j)))(z:T B.L):
    CorrectAt (atSlice φ time) (displayTime B) Δ D (speedAt φ D u) z:=by
  let σ:=atSlice φ time
  let P:=displayTime B
  let ev:=spec σ P
  let σu:=speedAt φ D u
  obtain ⟨A,ok⟩:=correctField σ P (embedTime_inj B) Δ D σu
  apply (ok _).mp
  have old (v:R):emb B.L (embedOld B v)∈A:=by
    apply (ok _).mpr
    obtain ⟨d,dn,h,val,actual⟩:=restricted_deriv B x y u φ D full unit lgen log v
    have de:Δ (emb B.L (embedOld B v))=emb B.L (embedOld B h)*(emb B.L (embedOld B d))⁻¹:=by
      change Δ (inc (C _))=_
      rw [rd,pder_C,val];change emb B.L (_/_)=_;rw [map_div₀,div_eq_mul_inv]
    unfold CorrectAt;rw [de]
    filter_upwards [spec_old B φ time v,spec_old B φ time h,spec_old B φ time d,slice_old_cut φ time dn,
      spec_mul σ P (embedTime_inj B) (emb B.L (embedOld B h)) ((emb B.L (embedOld B d))⁻¹),
      spec_inv σ P (embedTime_inj B) (emb B.L (embedOld B d))] with i hv hh hd nz hm hi
    rw [hv,actual i nz,hm,hi,hh,hd];simp only [div_eq_mul_inv,σu];ring
  have xx:inc (X:B.L[X])∈A:=by
    apply (ok _).mpr
    have p0:pder B.δ (X:B.L[X])=0:=by ext i;rw [pder_coeff,coeff_X,coeff_zero];split <;>simp
    have d0:Δ (inc (X:B.L[X]))=0:=by rw [rd,p0];exact map_zero _
    have ex:embedTime B (X:R[X])=inc (X:B.L[X]):=by change inc ((X:R[X]).map _)=_;rw [Polynomial.map_X]
    have ea(i):σ i X=algebraMap ℂ E (time i):=Polynomial.eval₂_X ..
    unfold CorrectAt;rw [d0]
    filter_upwards [spec_reg σ P (embedTime_inj B) (X:R[X]),spec_zero σ P (embedTime_inj B)] with i hx h0
    rw [ex,ea] at hx;rw [hx,Derivation.map_algebraMap,h0,mul_zero]
  apply clock_generated B A _ z
  intro p;induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw [map_add];exact A.add_mem ha hb
  | monomial n c=>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    apply A.mul_mem _ (A.pow_mem _ n)
    · change inc ((C c:R[X]).map _)∈A;rw [Polynomial.map_C];exact old c
    · change inc ((X:R[X]).map _)∈A;rw [Polynomial.map_X];exact xx
end EAC.ResultI.Weighted15.Leaf16.Spread
end

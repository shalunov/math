module
public import WeightedRegularPlaces16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
variable {F I:Type}[Field F][Algebra F K][Algebra ℂ E](σ:I→S→+*E){g:S→+*K}
    (P:∀a:K,Display g a)(inj:Function.Injective g)(δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
def CorrectAt (a:K):Prop:=∀ᶠi in goodFilter σ,D i (spec σ P i a)=speed i*spec σ P i (δ a)
include inj
theorem correctField : ∃A:Subfield K,∀v,v∈A↔CorrectAt σ P δ D speed v:=by
  let ev:=spec σ P
  let H:=CorrectAt σ P δ D speed
  have h0:H 0:=by filter_upwards [spec_zero σ P inj] with i h;rw [map_zero,h,map_zero,mul_zero]
  have h1:H 1:=by filter_upwards [spec_one σ P inj,spec_zero σ P inj] with i h z;rw [h,Derivation.map_one_eq_zero,Derivation.map_one_eq_zero,z,mul_zero]
  have addH {x y:K}(hx:H x)(hy:H y):H (x+y):=by
    filter_upwards [hx,hy,spec_add σ P inj x y,spec_add σ P inj (δ x) (δ y)] with i a b c d
    rw [map_add,c,map_add,a,b,d,mul_add]
  have mulH {x y:K}(hx:H x)(hy:H y):H (x*y):=by
    filter_upwards [hx,hy,spec_mul σ P inj x y,spec_add σ P inj (x*δ y) (y*δ x),
      spec_mul σ P inj x (δ y),spec_mul σ P inj y (δ x)] with i a b c d e f
    rw [Derivation.leibniz,c,Derivation.leibniz,a,b];simp only [smul_eq_mul];rw [d,e,f];ring
  have negH {x:K}(hx:H x):H (-x):=by
    filter_upwards [hx,spec_neg σ P inj x,spec_neg σ P inj (δ x)] with i a b c;rw [map_neg,b,map_neg,a,c,mul_neg]
  have invH {x:K}(hx:H x):H x⁻¹:=by
    filter_upwards [hx,spec_inv σ P inj x,spec_mul σ P inj (-x⁻¹^2) (δ x),
      spec_neg σ P inj (x⁻¹^2),spec_mul σ P inj x⁻¹ x⁻¹] with i a b c d e
    rw [b,Derivation.leibniz_inv,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,c,d,a];simp only [pow_two,e,b];ring
  exact ⟨{carrier:=H,zero_mem':=h0,one_mem':=h1,add_mem':=addH,mul_mem':=mulH,neg_mem':=negH,inv_mem':=fun _=>invH},fun _=>Iff.rfl⟩
end EAC.ResultI.Weighted15.Leaf16.Spread
end

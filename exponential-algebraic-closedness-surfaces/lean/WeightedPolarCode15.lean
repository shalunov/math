module
public import WeightedPolarRows15
public import WeightedMinor15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
def polarCode (a b p q:ℝ):ℂ:=⟨(p-a-b)/2,(q-a-b)/2⟩
def quadReal (a b:ℝ) (z:ℂ) (u v:ℝ):ℝ:=a+(u^2+v^2)*b+2*(u*z.re+v*z.im)

theorem pair_quad_re (a b z:ℂ) (u v:ℝ):
    (a+conj (⟨u,v⟩:ℂ)*z+(⟨u,v⟩:ℂ)*conj z+((⟨u,v⟩:ℂ)*conj (⟨u,v⟩:ℂ))*b).re=quadReal a.re b.re z u v:=by
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,quadReal];ring

theorem polarCode_quad (a b:ℝ) (z:ℂ):polarCode a b (quadReal a b z 1 0) (quadReal a b z 0 1)=z:=by
  apply Complex.ext <;>dsimp [polarCode,quadReal] <;>ring

theorem polarCode_lim {u:Filter ℕ} {a b p q:ℕ→ℝ} {A B P Q:ℝ} (ha:Tendsto a u (𝓝 A)) (hb:Tendsto b u (𝓝 B)) (hp:Tendsto p u (𝓝 P)) (hq:Tendsto q u (𝓝 Q)):
  Tendsto (fun m=>polarCode (a m) (b m) (p m) (q m)) u (𝓝 (polarCode A B P Q)):=by
  simp only [polarCode,Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (((hp.sub ha).sub hb).div_const (2:ℝ))).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp (((hq.sub ha).sub hb).div_const (2:ℝ))).mul_const Complex.I)
theorem quadReal_lim {u:Filter ℕ} {a b:ℕ→ℝ} {z:ℕ→ℂ} {A B:ℝ} {Z:ℂ} (ha:Tendsto a u (𝓝 A)) (hb:Tendsto b u (𝓝 B)) (hz:Tendsto z u (𝓝 Z)) (v w:ℝ):
  Tendsto (fun m=>quadReal (a m) (b m) (z m) v w) u (𝓝 (quadReal A B Z v w)):=by
  exact (ha.add (hb.const_mul _)).add (((Complex.continuous_re.continuousAt.tendsto.comp hz).const_mul v).add ((Complex.continuous_im.continuousAt.tendsto.comp hz).const_mul w) |>.const_mul 2)

end EAC.ResultI.Weighted15
end

module
public import OrdinaryCharacteristicBend16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)} {B:Rows d n}
def radial (b s:ℝ):ℂ:=(Real.exp (s/b):ℂ)
theorem norm_radial (b s:ℝ):‖radial b s‖=Real.exp (s/b):=by simp only [radial,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
theorem radial_log (b s:ℝ):Real.log ‖radial b s‖=s/b:=by rw [norm_radial,Real.log_exp]
theorem radial_live (b s:ℝ):radial b s≠0:=norm_pos_iff.mp ((norm_radial b s) ▸ Real.exp_pos _)
theorem interior_rate (b A Z ε:ℝ)(bp:0<b)(margin:b*Real.log 2<ε)
    {u:ℂ} (ua:u∈annulus (radial b A) (radial b Z)):
    u≠0 ∧ b*Real.log ‖u‖∈Icc (A-ε) (Z+ε):=by
  have rA:=norm_pos_iff.mpr (radial_live b A);have rZ:=norm_pos_iff.mpr (radial_live b Z)
  obtain ⟨p,q⟩:=ua
  have up:0<‖u‖:=by linarith
  have a:=Real.log_lt_log rA p;have z:=Real.log_lt_log up q
  rw [radial_log,Real.log_mul (by norm_num) up.ne'] at a
  rw [Real.log_mul (by norm_num) rZ.ne',radial_log] at z
  have a':=mul_lt_mul_of_pos_left a bp;have z':=mul_lt_mul_of_pos_left z bp
  rw [mul_div_cancel₀ _ bp.ne'] at a'
  refine ⟨norm_pos_iff.mp up,?_,?_⟩ <;> nlinarith [show b*(Z/b)=Z by field_simp [bp.ne']]

/-- The normalized root profile is genuinely affine across a transverse
wall wherever the tested threshold misses every actual tropical lift on an
open interval. The midpoint identity holds even if the interval crosses
discriminant cones, and does not assume a balancing theorem. -/
theorem cross_wall (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ)(cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (v:WeightCone d) (r:Fin d→ℕ) (a:Fin n→ℕ) (s A M Z ε:ℝ) (ep:0<ε)
    (am:A≤M)(mz:M≤Z)(mid:A+Z=2*M)
    (gen:∀j∈({A,M,Z}:Set ℝ),baseRate v r j∈genericRates d)
    (avoid:∀j∈Icc (A-ε) (Z+ε),∀w∈Trop W,realRows B w=baseRate v r j→probe a w≠s):
    profile h a (baseRate v r A) s+profile h a (baseRate v r Z) s=2*profile h a (baseRate v r M) s:=by
  let K:=baseRate v r '' Icc (A-ε) (Z+ε)
  have ct:Continuous (baseRate v r):=by unfold baseRate;fun_prop
  obtain ⟨δ,dp,band⟩:=physical_band m pos ih h C cp proper K (isCompact_Icc.image ct) a s (by
    rintro z zt ⟨j,jk,e⟩;exact avoid j jk _ zt e.symm)
  let b:=fun t:ℕ=>1/((t:ℝ)+1)
  have bp (t):0<b t:=by dsimp [b];positivity
  have bl:Tendsto b atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let V:=fun (t:ℕ)(j:ℝ)=>lineBase v (b t)⁻¹ r (radial (b t) j)
  let U:=fun (t:ℕ)(j:ℝ)=>reading h a (V t j) (radial (b t) s)
  have tor (t j):Torus (V t j):=line_torus v (b t)⁻¹ r (radial_live (b t) j)
  have base (t j):b t • logvec (V t j)=baseRate v r j:=by
    have e:=line_rate v (b t)⁻¹ (inv_ne_zero (bp t).ne') r (radial_live (b t) j)
    rw [inv_inv,radial_log,show b t*(j/b t)=j by field_simp [(bp t).ne']] at e
    exact e
  have gen_read (j:ℝ) (jm:j∈({A,M,Z}:Set ℝ)) (jk:j∈Icc (A-ε) (Z+ε)):
      Tendsto (fun t=>b t*U t j) atTop (𝓝 (profile h a (baseRate v r j) s)):=by
    exact safe_reading m pos ih h C cp proper _ (gen j jm) a s (avoid j jk) b bp bl (fun t=>V t j) (fun t=>tor t j) (fun t=>base t j) (fun t=>radial (b t) s) (fun t=>norm_radial _ _)
  have ok (j:ℝ)(jm:j∈({A,M,Z}:Set ℝ))(D:BP d)(dn:D≠0):∀ᶠ t:ℕ in atTop,MvPolynomial.eval (V t j) D≠0:=
    (log_evaluation (fun t=>V t j) (fun t=>tor t j) b bp bl _ (gen j jm) (by simp only [base];exact tendsto_const_nhds) D dn).2
  have checks (j:ℝ)(jm:j∈({A,M,Z}:Set ℝ)):∀ᶠ t:ℕ in atTop,MvPolynomial.eval (V t j) h.D≠0 ∧ MvPolynomial.eval (V t j) ((observant h a).coeff h.m.natDegree)≠0:=
    (ok j jm h.D h.nz).and (ok j jm _ (active_coefficient h a))
  obtain ⟨G,control⟩:=characteristic_bend h a r
  have logs:Tendsto (fun t=>b t*Real.log 2) atTop (𝓝 0):=by simpa using bl.mul_const (Real.log 2)
  have bound:∀ᶠt in atTop,|U t A+U t Z-2*U t M|≤G:=by
    filter_upwards [bl.eventually_lt_const dp,logs.eventually_lt_const dp,logs.eventually_lt_const ep,checks A (by simp),checks M (by simp),checks Z (by simp)] with t bd bm be a0 a1 a2
    let x:=radial (b t) A;let y:=radial (b t) M;let z:=radial (b t) Z
    have xx:‖x‖≤‖y‖:=by simp only [x,y,norm_radial,Real.exp_le_exp];exact div_le_div_of_nonneg_right am (bp _).le
    have yy:‖y‖≤‖z‖:=by simp only [y,z,norm_radial,Real.exp_le_exp];exact div_le_div_of_nonneg_right mz (bp _).le
    have mm:Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖:=by simp only [x,y,z,radial_log,←add_div,mid];ring
    apply control v (b t)⁻¹ (radial (b t) s) x y z (radial_live (b t) A) xx yy mm
    · intro w wm;rcases wm with rfl|rfl|rfl;exact a0;exact a1;exact a2
    obtain ⟨L,H,lp,rule⟩:=band (b t) (bp _) bd bm _ (radial_live (b t) s) (by rw [radial_log];field_simp [(bp t).ne'])
    refine ⟨L,H,lp,fun w wa good=>?_⟩
    obtain ⟨wn,idx⟩:=interior_rate (b t) A Z ε (bp _) be wa
    apply rule _ (line_torus _ _ _ wn) _ good
    exact ⟨_,idx,by simpa only [inv_inv] using (line_rate v (b t)⁻¹ (inv_ne_zero (bp t).ne') r wn).symm⟩
  let E:=fun t=>b t*(U t A+U t Z-2*U t M)
  have ez:Tendsto E atTop (𝓝 0):=squeeze_zero_norm' (bound.mono (fun t bt=>by
    change |b t*_|≤b t*G;rw [abs_mul,abs_of_pos (bp _)];exact mul_le_mul_of_nonneg_left bt (bp _).le)) (by simpa using bl.mul_const G)
  have tA:=gen_read A (by simp) ⟨by linarith,by linarith⟩
  have tZ:=gen_read Z (by simp) ⟨by linarith,by linarith⟩
  have tM:=gen_read M (by simp) ⟨by linarith,by linarith⟩
  exact sub_eq_zero.mp (tendsto_nhds_unique (((tA.add tZ).sub (tM.const_mul 2)).congr (fun t=>by dsimp [E];ring)) ez)
end EAC.ResultI.StrictCone.Newton16
end

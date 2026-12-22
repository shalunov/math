module
public import WeightedLocalizedHeights16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ComplexConjugate ContDiff ENNReal
namespace EAC.ResultI.Weighted15.Flat16
open StrictCone StrictCone.Freeze15 Fan
def mix (f g:Vec 2→ℝ)(x:Vec 2):ℂ:=mixedLevi f g x (axis 0) (axis 1)
theorem mix_smooth {f g:Vec 2→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g):Smooth (mix f g):=by
  let F:=fun x=>(f x:ℂ);let G:=fun x=>(g x:ℂ)
  have a i j:=leviCoeff_smooth i j (Complex.ofRealCLM.contDiff.comp fs)
  have b i j:=leviCoeff_smooth i j (Complex.ofRealCLM.contDiff.comp gs)
  rw [show mix f g=fun x=>(16:ℂ)*form F G x from funext (mixed_form _ _ fs gs)]
  exact contDiff_const.mul (((((a 0 0).mul (b 1 1)).sub ((a 0 1).mul (b 1 0))).sub ((a 1 0).mul (b 0 1))).add ((a 1 1).mul (b 0 0)))
theorem mix_off {f:Vec 2→ℝ}(g:Vec 2→ℝ){x:Vec 2}(m:x∉tsupport f):mix f g x=0:=by
  have e:f=ᶠ[𝓝 x]0:=notMem_tsupport_iff_eventuallyEq.mp m
  rw [mix,mixed_germ e (EventuallyEq.rfl (f:=g))];simp [mixedLevi,levi4,second]
theorem gain {n:ℕ}{V:Set (Point n)}(w:WeightedContact V){v:Fin 2→ℝ}(vb:v∈w.box)
    (r:ℝ)(rp:0<r)(inO:closedBall (imagCenter v) (2*r)⊆w.O)
    (χ:Vec 2→ℝ)(cs:ContDiff ℝ ∞ χ)(cc:HasCompactSupport χ)(nn:∀x,0≤χ x)
    (supp:tsupport χ⊆ball (imagCenter v) r)(one:∀ᶠx in 𝓝 (imagCenter v),1≤χ x):
    letI:Nonempty (Fin w.P.m):=⟨w.i⟩
    letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
    ∃b:Vec 2→ℝ, (∀q∈ball (imagCenter v) r,b=ᶠ[𝓝 q]1) ∧
      ∃a:ℝ,0<a ∧∀ᶠε:ℝ in 𝓝[>]0,
        a≤(∫x,((b x*localHeight w w.Q.row ε x:ℝ):ℂ)*mix χ (fun p=>b p*localHeight w w.P.row ε p) x).re:=by
  letI:Nonempty (Fin w.P.m):=⟨w.i⟩
  letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
  obtain ⟨b,bo,sm⟩:=extend_height w (imagCenter v) rp inO
  obtain ⟨a,ap,pa⟩:=physical_positive w vb (U:=univ) (by simp) χ one
  refine ⟨b,bo,a,ap,?_⟩
  filter_upwards [pa,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε low ep
  let P:=fun p=>b p*localHeight w w.P.row ε p
  let Q:=fun p=>b p*localHeight w w.Q.row ε p
  have ps:=sm w.P.row ε;have qs:=sm w.Q.row ε
  have eq x:χ x*(mix Q P x).re=χ x*physicalMixed w ε x:=by
    by_cases m:x∈tsupport χ
    · have xo:x∈w.O:=inO (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall (supp m)))
      rw [←cut_read w b xo (bo _ (supp m)) ε];apply congrArg (fun z:ℂ=>χ x*z.re)
      unfold mix mixedLevi;dsimp only [P,Q];ring
    · rw [image_eq_zero_of_notMem_tsupport m,zero_mul,zero_mul]
  have ineg(x):0≤χ x*(mix Q P x).re:=by
    rw [eq];exact mul_nonneg (nn x) (mixed_nonneg _ _ ep ep ..)
  let f:=fun x=>(χ x:ℂ)*mix Q P x
  have fi:Integrable f:=( (Complex.ofRealCLM.contDiff.comp cs).continuous.mul (mix_smooth qs ps).continuous).integrable_of_hasCompactSupport ((cc.comp_left (g:=Complex.ofReal) (by simp)).mul_right)
  have j:Integrable (fun x=>χ x*(mix Q P x).re):=by simpa [f,RCLike.re_to_complex,Complex.mul_re] using fi.re
  have le:ENNReal.ofReal a≤ENNReal.ofReal (∫x,χ x*(mix Q P x).re):=by
    rw [ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ ineg)];simpa only [eq,Measure.restrict_univ] using low
  have ab:= (ENNReal.ofReal_le_ofReal_iff (integral_nonneg ineg)).mp le
  have rr:(∫x,χ x*(mix Q P x).re)=(∫x,f x).re:=by simpa [f,RCLike.re_to_complex,Complex.mul_re] using integral_re fi
  rw [rr] at ab
  exact ab.trans_eq (congrArg Complex.re (mixed_green χ Q P cs qs ps cc))
end EAC.ResultI.Weighted15.Flat16
end

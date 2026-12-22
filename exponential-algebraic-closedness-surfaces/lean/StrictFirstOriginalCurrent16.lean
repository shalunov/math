module
public import StrictFirstEngine16
public import ECCountGuardedDeficitSet16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Algebra Metric Function MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 Wronskian16 EACJensen16 EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def FirstReal (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(R:ℝ)(c:ℂ)(S:Finset (Row k))(ne:S.Nonempty)(G:ℂ→Plane→ℂ):Prop:=
  let U:=ball (planeCenter v) (6*R)
  ∀B:∀z:ℂ,PatchBank (equation (shear c) z) (regularCurve (equation (shear c) z) U),
    (∀u i,∀q∈(B u).P i,∃j:Bool,((B u).C i).τ=coordL j)→
    ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆closedBall (planeCenter v) R→∀u>0,∀ᶠY:ℝ in atTop,
    (∫⁻z,ENNReal.ofReal |error (shear c) B (G (chartClock Y)) χ (fun x=>newtonMax S ne (addMap A (restored w (chartClock Y) (pairVec x)))/Y^w.a) (Y^w.a) z|)≤ENNReal.ofReal u
theorem real_clock_error (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(R:ℝ)(c:ℂ)(S:Finset (Row k))(ne:S.Nonempty)(G:ℂ→Plane→ℂ)
    (p:FirstError w v A R c S ne G):FirstReal w v A R c S ne G:=by
  dsimp only [FirstReal];intro B coord χ sc hc nn su u up
  filter_upwards [chartClock_tendsto.eventually (p B coord χ sc hc nn su u up),eventually_gt_atTop (0:ℝ)] with Y bound pos
  have eq:lineScale w.a (chartClock Y)=Y^w.a:=by unfold lineScale;rw [chartClock_spec pos,inv_pow,inv_inv]
  rw [eq] at bound;exact bound
theorem original_first_current (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(ai:Indep A)(ord:RowBudget w A w.a):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃R₀>0,∃bad:Set ℂ,bad.Countable ∧∀R:ℝ,0<R→R≤R₀→∀c∉bad,
      (∀f:LaurentOver (baseRing q (noneRows n)) k,∀ne:f.coeff.support.Nonempty,FirstReal w v A R c f.coeff.support ne (printedPlane w (noneRows n) A f))∧
      ∀P:LaurentRing (Jfield V) k,∀ne:P.coeff.support.Nonempty,FirstReal w v A R c P.coeff.support ne (residualPlane w A P):=by
  classical
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨l₁,lp,bad,ct,lower⟩:=original_first_deficit hq sf w wb A ai ord v vi
  obtain ⟨l₂,lq,upper⟩:=original_first_upper (q:=q) sf w wb A ord v vi
  obtain ⟨R₀,rp,go⟩:=first_engine sf w wb v vi code A ord lp lq
  refine ⟨R₀,rp,bad,ct,?_⟩;intro R pos le c good
  obtain ⟨lo₁,lo₂⟩:=lower c good;obtain ⟨up₁,up₂⟩:=upper c
  constructor
  · intro f ne
    have nz:f≠0:=by intro e;subst f;simpa using ne
    apply real_clock_error;exact go R pos le c _ ne _ _ (first_formats w A f ord).2.1 (print_level w c A f) (lo₁ f nz) (up₁ f)
  · intro P ne
    have nz:P≠0:=by intro e;subst P;simpa using ne
    apply real_clock_error;exact go R pos le c _ ne _ _ ((first_formats w A (0:LaurentOver (baseRing q (noneRows n)) k) ord).2.2 P)
      (fun t u x=>centered_read w c u x t A P) (lo₂ P nz) (up₂ P)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end

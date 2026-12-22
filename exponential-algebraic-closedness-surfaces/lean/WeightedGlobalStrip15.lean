module
public import WeightedSheetBank15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

/-- The full strip bound in a measurable decomposition of an arbitrary
countable atlas, at the algebraic projection's single global sheet constant.
In particular there is NO factor equal to the number of charts. -/
theorem algebraic_strip_atlas {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (dim:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ):
    ∃D:ℕ,∀{I:Type} [Countable I] (Ω s:I→Set (Vec e)) (χ:I→Vec e→Vec n),
      (∀i,IsOpen (Ω i))→(∀i,MeasurableSet (s i))→(∀i,s i⊆Ω i)→
      (∀i,ContDiffOn ℝ 1 (χ i) (Ω i))→(∀i,InjOn (χ i) (s i))→(∀i,MapsTo (χ i) (s i) S)→
      Pairwise (Disjoint on (fun i=>χ i '' s i))→
      ∀(K:Finset (Fin e)) (R C ε:ℝ),0≤C→
      let F:=fun i v j=>eval (χ i v) (p j)
      (∀i,MapsTo (F i) (s i) (stripBox K R C ε))→
      (∑'i,∫⁻v in s i,ENNReal.ofReal |(fderiv ℝ (F i) v).det|)≤D*stripBoxConst K R C*(ENNReal.ofReal ε)^K.card:=by
  classical
  obtain ⟨G,D,gn,gd⟩:=generic_fibre_bound S pr dim p
  refine ⟨D,?_⟩
  intro I inst Ω s χ os ms sub sm inj hits sep K R C ε cp F fb
  let φ:Vec n→Vec e:=fun x j=>eval x (p j)
  have smooth (i):ContDiffOn ℝ 1 (F i) (Ω i):=contDiffOn_pi.mpr fun j=>polynomial_projection_smooth (sm i) (p j)
  choose state small dis mimage mass using fun i=>jacobian_target_sheets volume (F i) (Ω i) (s i) (os i) (ms i) (sub i) (smooth i)
  let P:I×ℕ→Set (Vec n):=fun v=>χ v.1 '' state v.1 v.2
  have global (v:I×ℕ):P v⊆S:=fun x ⟨z,h,e⟩=>e ▸ hits v.1 (small v.1 v.2 h)
  have genuine (v:I×ℕ):φ '' P v=F v.1 '' state v.1 v.2:=by
    change φ '' (χ v.1 '' state v.1 v.2)=_;rw [Set.image_image]
  have disjoint:Pairwise (Disjoint on P):=by
    rintro ⟨i,j⟩ ⟨i',j'⟩ neq
    by_cases h:i=i'
    · subst i';have ne:j≠j':=fun v=>neq (by rw [v])
      exact (dis i ne).image (inj i) (small i j) (small i j')
    · exact (sep h).mono (Set.image_mono (small i j)) (Set.image_mono (small i' j'))
  have tobox (a:I×ℕ):MapsTo φ (P a) (stripBox K R C ε):=by
    rintro _ ⟨v,hv,rfl⟩;exact fb a.1 (small a.1 a.2 hv)
  have generic:∀ᵐ y:Vec e,(S∩φ ⁻¹' {y}).encard≤D:=(generic_polynomial_ae e (fun _=>volume) G gn).mono gd
  have cap:=sheet_volume_bank (volume:Measure (Vec e)) φ S _ P global disjoint
    (fun a=>genuine a ▸ mimage a.1 a.2) tobox (stripBox_meas ..) D generic
  simp_rw [genuine] at cap
  rw [ENNReal.tsum_prod',stripBox_volume _ _ cp,←mul_assoc] at cap
  simpa only [mass] using cap
end EAC.ResultI.Weighted15
end

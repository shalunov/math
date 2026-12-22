module
public import WeightedFlatGreen16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
open StrictCone
variable {n:ℕ}{V:Set (Point n)}{J:Type*}[Fintype J][Nonempty J]
def localHeight (w:WeightedContact V)(A:J→Row n)(ε:ℝ):Vec 2→ℝ:=potential (imaginary (rotRows A)) ε ∘ sheet w
theorem local_smooth (w:WeightedContact V)(A:J→Row n)(ε:ℝ){x:Vec 2}(xm:x∈w.O):
    ContDiffAt ℝ ∞ (localHeight w A ε) x:=(potential_smooth _ _).contDiffAt.comp x ((sheet_analytic w xm).restrictScalars (𝕜:=ℝ)).contDiffAt
theorem extend_height (w:WeightedContact V)(c:Vec 2){r:ℝ}(rp:0<r)(inc:closedBall c (2*r)⊆w.O):
    ∃b:Vec 2→ℝ, (∀q∈ball c r,b=ᶠ[𝓝 q] 1)∧∀{J:Type}[Fintype J][Nonempty J](A:J→Row n)(ε:ℝ),
        ContDiff ℝ ∞ (fun q=>b q*localHeight w A ε q):=by
  let b:ContDiffBump c:=⟨r,2*r,rp,by linarith⟩
  refine ⟨b,fun _ m=>b.eventuallyEq_one_of_mem_ball m,?_⟩
  intro J _ _ A ε;apply contDiff_iff_contDiffAt.mpr;intro q
  by_cases m:q∈tsupport (b:Vec 2→ℝ)
  · have inO:q∈w.O:=inc (by simpa only [b.tsupport_eq] using m)
    exact b.contDiffAt.mul (local_smooth w A ε inO)
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp m] with y hy;simp [show b y=0 from hy]
theorem second_congr {F G:Vec n→ℝ}{p:Vec n}(e:F=ᶠ[𝓝 p]G)(a b:Vec n):second F p a b=second G p a b:=by
  have ev:(fun y=>fderiv ℝ F y b)=ᶠ[𝓝 p]fun y=>fderiv ℝ G y b:=(e.fderiv (𝕜:=ℝ)).mono fun y h=>congrArg (fun L:Vec n→L[ℝ]ℝ=>L b) h
  exact congrArg (fun L:Vec n→L[ℝ]ℝ=>L a) ev.fderiv_eq
theorem levi_germ {F G:Vec n→ℝ}{p:Vec n}(e:F=ᶠ[𝓝 p]G)(a b:Vec n):levi4 F p a b=levi4 G p a b:=by
  simp only [levi4,second_congr e]
theorem mixed_germ {F G H K:Vec n→ℝ}{p:Vec n}(e:F=ᶠ[𝓝 p]G)(h:H=ᶠ[𝓝 p]K)(a b:Vec n):mixedLevi F H p a b=mixedLevi G K p a b:=by
  simp only [mixedLevi,levi_germ e,levi_germ h]
theorem cut_read (w:WeightedContact V)(b:Vec 2→ℝ){x:Vec 2}(xm:x∈w.O)(one:b=ᶠ[𝓝 x]1)(ε:ℝ):
    letI:Nonempty (Fin w.P.m):=⟨w.i⟩
    letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
    (mixedLevi (fun p=>b p*localHeight w w.P.row ε p) (fun p=>b p*localHeight w w.Q.row ε p) x (axis 0) (axis 1)).re=physicalMixed w ε x:=by
  letI:Nonempty (Fin w.P.m):=⟨w.i⟩
  letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
  have eq {J:Type}[Fintype J][Nonempty J](A:J→Row n):(fun p=>b p*localHeight w A ε p)=ᶠ[𝓝 x]localHeight w A ε:=by
    filter_upwards [one] with q h;rw [show b q=1 from h,one_mul]
  rw [mixed_germ (eq w.P.row) (eq w.Q.row),localHeight,localHeight,mixed_pullback (sheet_analytic w xm)
    ((potential_smooth _ _).contDiffAt.of_le (by simp)) ((potential_smooth _ _).contDiffAt.of_le (by simp))]
  rfl
end EAC.ResultI.Weighted15.Fan
end

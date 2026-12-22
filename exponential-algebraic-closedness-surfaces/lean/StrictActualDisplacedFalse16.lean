module
public import StrictWeightedShellFalse16
public import WeightedPositiveDisplacement16
public import WeightedFiniteZero15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16 Fan
variable {n m:ℕ}{I:Type}{J:Type*}[Fintype I][Nonempty I][Fintype J][Nonempty J]
def offSet (n:ℕ):Set (Vec (n+1)):={x|timeIm x≠0}
theorem off_meas:MeasurableSet (offSet n):=(isOpen_ne_fun timeIm.continuous continuous_const).measurableSet
theorem EntryLaws.remove_wall {K:RadiusLaw n}{μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}{β:ℝ}
    (W:EntryLaws K μ M β) (li:∀i j,LocallyIntegrable (M i j) μ):EntryLaws K (μ.restrict (offSet n)) M β:=by
  constructor
  · intro u i j g
    rw [←one_mul (∫x,(g (motionShift n u x):ℂ)*M i j x ∂μ.restrict (offSet n))]
    apply restrict_motion μ (M i j) (li i j) _ _
    · intro x;change ((motionShift n u x) 0).im≠0↔(x 0).im≠0;rw [time_shift];simp
    · intro f;rw [one_mul];exact W.shift u i j f
  · intro c i j g
    apply restrict_motion μ (M i j) (li i j) _ _
    · intro x;change ((motionScale K.w K.a c x) 0).im≠0↔(x 0).im≠0;rw [time_scale];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_ne_zero_iff];exact ⟨And.right,fun h=>⟨(Real.exp_pos c).ne',h⟩⟩
    · exact W.scale c i j
theorem actual_displaced_false {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (w:Fin n→ℕ) (wp:∀i,0<w i) (act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (sel:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v) (B:J→Vec n→L[ℂ]ℂ)
    {a b:ℕ} (ap:0<a) (bp:0<b) (aw:RowWeights S w a (blockRow sel p)) (bw:RowWeights S w b B)
    (ws:∀i,w (sel i)=a)(ee:Fin n→ℕ)(L:ℕ)(lp:0<L)(de:∀i,w i*ee i=L)
    (f:Normal14.BP n)(van:∀x∈goodContacts S (blockRow sel p) B,eval x f=0)(non:∃x∈S,eval x f≠0)
    (R:PositiveRealization (displacedThree pr up P dom (blockRow sel p) B (rowSpeed p v) 0))
    (zero:ZeroWallCurvature R.μ (R.D 0))(cl:∀j,RowClosed (R.μ.restrict (offSet n)) (fun i=>R.M i j))
    (F:Vec (n+1)→ℝ)(off:∀x∈tsupport F,tailVec x≠0 ∧ timeIm x≠0)
    (pos:0<(∫x in {u|tailVec u≠0 ∧ timeIm u≠0},F x*R.D 0 x ∂R.μ))
    (β:ℝ)(be:0<β)
    (mot:∀z:ℕ,∀ε:ℝ,∀ep:0<ε,∀shift,EntryLaws (fixedRadius w ee a L ap lp de z ep shift) R.μ R.M β):
    False:=by
  let ν:=R.μ.restrict (offSet n)
  letI:IsFiniteMeasure R.μ:=R.finite
  letI:IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure (R.μ.restrict (offSet n)))
  have ac:ν≪R.μ:=Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have eqMass(j):posMeasure ν (R.D j)=(R.toMatrixRealization.mass j).restrict (offSet n):=(restrict_withDensity off_meas _).symm
  obtain ⟨T,tfin,tray⟩:=finite_zero_directions pr up P dom w wp act sel p v ds B ap bp aw bw f van non R.toMatrixRealization
  have energy:=time_energy_of_curvature R.μ (fun i=>R.M i 0) (fun i=>R.Mlocal i 0) (R.closed 0)
    (R.D 0) (R.diagonal 0) (R.Dlocal 0) R.D R.Dlocal (fun i=>(R.minor i 0).mono fun x hx=>⟨R.Dnon _ _,R.Dnon _ _,(mul_comm (R.D i x) (R.D 0 x)) ▸ hx⟩) zero
  apply weighted_shell_false ν R.M R.D R.mm (fun i=>(R.md i).aemeasurable) R.Dnon
      (fun i j=>(R.Mlocal i j).mono_measure Measure.restrict_le_self) (ac.ae_le R.positive) (fun i j=>ac.ae_le (R.minor i j))
      (ac.ae_le (R.diagonal 0)) cl (ae_restrict_mem off_meas) (energy.mono_measure Measure.restrict_le_self) _
      w ee a L ap lp de sel ws (velocityBound p v) β be _ T tfin _ (fun z ε ep shift=>(mot z ε ep shift).remove_wall R.Mlocal)
  · refine ⟨F,?_⟩
    have one (U:Set (Vec (n+1)))(h:tsupport F⊆U):(∫x in U,F x*R.D 0 x ∂R.μ)=∫x,F x*R.D 0 x ∂R.μ:=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x no=>by rw [image_eq_zero_of_notMem_tsupport (fun hx=>no (h hx)),zero_mul])
    dsimp only [ν];rw [one (offSet n) (fun x hx=>(off x hx).2)]
    exact (one _ (fun x hx=>off x hx)) ▸ pos
  · intro x hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx;rw [eqMass] at hi
    exact supported_time_bound pr up P dom sel p v ds B R.toMatrixRealization i (offSet n) x hi
  · intro x hx xt xn;obtain ⟨i,hi⟩:=mem_iUnion.mp hx;rw [eqMass] at hi;exact tray i x hi xt xn
end EAC.ResultI.Weighted15.Shell16
end

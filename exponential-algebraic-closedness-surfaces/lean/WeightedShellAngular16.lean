module
public import WeightedJointAE16
public import WeightedShellMotions16
public import StrictShellContractions16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def angleOf (μ:Measure (Vec (n+1))) (s b l:Vec (n+1)→ℝ) (β:ℝ) (u:Vec (n+1)→ℝ):Measure ℝ:=
  shellAngularMeasure (posMeasure μ u) β (shellZ s b) (shellY s l)
def angularSix (μ:Measure (Vec (n+1))) (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)
    (s b l:Vec (n+1)→ℝ) (β:ℝ):Fin 6→Measure ℝ:=
  let F:=angleOf μ s b l β
  ![F (HermitianPair M s s),F (HermitianPair M l s),F (-(HermitianPair M l s)), F (HermitianPair M l l),
    F (shellLevi M s),F (-(shellLevi M s))]

structure MovingShell (μ:Measure (Vec (n+1))) (s b l:Vec (n+1)→ℝ) where
  T:ℝ→Vec (n+1) ≃ₜ Vec (n+1)
  D:ℝ→Vec (n+1) ≃ₜ Vec (n+1)
  mz:Measurable (shellZ s b)
  my:Measurable (shellY s l)
  ty:∀u,∀ᵐx ∂μ,shellY s l (T u x)=shellY s l x
  dy:∀u,∀ᵐx ∂μ,shellY s l (D u x)=shellY s l x
  tz:∀u,∀ᵐx ∂μ,shellZ s b (T u x)=timeTranslation u (shellZ s b x)
  dz:∀u,∀ᵐx ∂μ,shellZ s b (D u x)=radialDilation u (shellZ s b x)

structure DensityMove {μ:Measure (Vec (n+1))} {s b l:Vec (n+1)→ℝ} (A:MovingShell μ s b l) (u:Vec (n+1)→ℝ) (β:ℝ):Prop where
  shift:∀t,BothSigns μ (A.T t) u 1
  scale:∀t,BothSigns μ (A.D t) u (Real.exp (-(1+β)*t))

def ShellFinite (μ:Measure (Vec (n+1))) (s b u:Vec (n+1)→ℝ):Prop:=
    IsFiniteMeasureOnCompacts ((posMeasure μ u).map (shellZ s b))
namespace MovingShell
variable {μ:Measure (Vec (n+1))} {s b l:Vec (n+1)→ℝ} (A:MovingShell μ s b l)
theorem joint (u:Vec (n+1)→ℝ)(β:ℝ)(mv:DensityMove A u β)(fin:ShellFinite μ s b u):
    (posMeasure μ u).map (fun x=>(shellZ s b x,shellY s l x))=
      (volume.withDensity (shellDensity β)).prod (angleOf μ s b l β u):=by
  letI:IsFiniteMeasureOnCompacts ((posMeasure μ u).map (shellZ s b)):=fin
  have ac:posMeasure μ u≪μ:=withDensity_absolutelyContinuous _ _
  exact joint_law_ae _ _ _ _ A.mz A.my (fun t=>A.T t) (fun t=>A.D t)
    (fun t=>(A.T t).continuous.measurable) (fun t=>(A.D t).continuous.measurable)
    (fun t=>by simpa [Weighted15.posMeasure,posMeasure] using (mv.shift t).1) (fun t=>(mv.scale t).1)
    (fun t=>ac.ae_le (A.ty t)) (fun t=>ac.ae_le (A.dy t)) (fun t=>ac.ae_le (A.tz t)) (fun t=>ac.ae_le (A.dz t))

include A in
theorem finite (u:Vec (n+1)→ℝ)(β:ℝ)(fin:ShellFinite μ s b u): IsFiniteMeasure (angleOf μ s b l β u):=by
  letI:IsFiniteMeasureOnCompacts ((posMeasure μ u).map (shellZ s b)):=fin
  exact angular_finite _ _ _ _ A.mz A.my

theorem positive (u:Vec (n+1)→ℝ)(β:ℝ)(mv:DensityMove A u β)(fin:ShellFinite μ s b u)
    (am:AEMeasurable u μ)(pos:∀ᵐx ∂μ,0≤u x):
    PairLaw μ (shellZ s b) (shellY s l) u β (fun g=>∫y,g y ∂angleOf μ s b l β u):=by
  letI:=A.finite u β fin
  exact pairLaw_positive _ _ _ _ _ _ A.mz A.my am pos (A.joint u β mv fin)

theorem signed (u:Vec (n+1)→ℝ)(β:ℝ)(mv:DensityMove A u β)(fin:ShellFinite μ s b u ∧ ShellFinite μ s b (-u))
    (am:AEMeasurable u μ):
    PairLaw μ (shellZ s b) (shellY s l) u β (angularPair (angleOf μ s b l β u) (angleOf μ s b l β (-u))):=by
  letI:=A.finite u β fin.1
  letI:=A.finite (-u) β fin.2
  have ng:DensityMove A (-u) β:=by
    constructor <;>intro t
    · exact ⟨(mv.shift t).2,by simpa only [neg_neg] using (mv.shift t).1⟩
    · exact ⟨(mv.scale t).2,by simpa only [neg_neg] using (mv.scale t).1⟩
  exact pairLaw_signed _ _ _ _ _ _ _ A.mz A.my am (A.joint u β mv fin.1) (A.joint _ β ng fin.2)
end MovingShell
end EAC.ResultI.Weighted15.Shell16
end

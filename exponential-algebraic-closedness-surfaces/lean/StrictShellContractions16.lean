module
public import StrictShellCombo16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def shellZ (s b:Vec (n+1)→ℝ)(x:Vec (n+1)):ℝ×ℝ:=(s x,b x)
def shellY (s l:Vec (n+1)→ℝ)(x:Vec (n+1)):ℝ:=l x-s x
structure ContractionLaws (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)
    (s b l:Vec (n+1)→ℝ)(β:ℝ)(σ:Fin 6→Measure ℝ):Prop where
  energy:PairLaw μ (shellZ s b) (shellY s l) (HermitianPair M s s) β (fun g=>∫y,g y ∂σ 0)
  mixed:PairLaw μ (shellZ s b) (shellY s l) (HermitianPair M l s) β (angularPair (σ 1) (σ 2))
  time:PairLaw μ (shellZ s b) (shellY s l) (HermitianPair M l l) β (fun g=>∫y,g y ∂σ 3)
  curvature:PairLaw μ (shellZ s b) (shellY s l) (shellLevi M s) β (angularPair (σ 4) (σ 5))
  mixedTime:∃γ:ℝ,∃B:(ℝ→ℝ)→ℝ,PairLaw μ (shellZ s b) (shellY s l) (HermitianPair M b s) γ B
  timeTime:∃γ:ℝ,∃B:(ℝ→ℝ)→ℝ,PairLaw μ (shellZ s b) (shellY s l) (HermitianPair M b l) γ B

theorem contractions_vanish (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)
    (s b l:Vec (n+1)→ℝ)(β e:ℝ)(bp:0<β)(σ:Fin 6→Measure ℝ)[∀i,IsFiniteMeasure (σ i)]
    (h:ContractionLaws μ M s b l β σ)(support:∀i,σ i (Ioi 0)=0)(flat:σ 4 (Iio e)=0)
    (pos:∀(q:ℚ)(S:Set ℝ),MeasurableSet S→0≤(q:ℝ)^2*(σ 0).real S+2*q*((σ 1).real S-(σ 2).real S)+(σ 3).real S)
    (st:∀χ η g:ℝ→ℝ,ContDiff ℝ ∞ χ→ContDiff ℝ ∞ η→ContDiff ℝ ∞ g→HasCompactSupport χ→HasCompactSupport η→HasCompactSupport g→
    (∫x,firstIntegrand M χ η g s b l x ∂μ)=0 ∧ (∫x,secondIntegrand M χ η g s b l x ∂μ)=0):σ 3=0:=by
  obtain ⟨χ,η,cs,ck,es,ek,_,c1,cd,e1,ed⟩:=shell_compact_cutoffs β
  obtain ⟨γ,B,hb⟩:=h.mixedTime
  obtain ⟨γ',B',hb'⟩:=h.timeTime
  apply compact_suffices σ β e bp support flat pos
  intro g gs gk
  obtain ⟨f₁,f₂⟩:=st χ η g cs es gs ck ek gk
  have i₁:=integrate_combo μ (shellZ s b) (shellY s l) _ _ _ _ 1 β γ _ _ _ _
    h.energy hb h.mixed h.curvature χ η g cs es gs ck ek gk c1 cd e1 ed
  have i₂:=integrate_combo μ (shellZ s b) (shellY s l) _ _ _ _ (-1) β γ' _ _ _ _
    h.mixed hb' h.time h.time χ η g cs es gs ck ek gk c1 cd e1 ed
  have r₁:(∫x,firstIntegrand M χ η g s b l x ∂μ)=(∫x,shellCombo (shellZ s b) (shellY s l)
      (HermitianPair M s s) (HermitianPair M b s) (HermitianPair M l s) (shellLevi M s) 1 χ η g x ∂μ):=by
    apply integral_congr_ae;exact ae_of_all _ fun x=>by simp [firstIntegrand,shellCombo,shellZ,shellY,tensor,betaS,betaB,betaL,shellTest]
  have r₂:(∫x,secondIntegrand M χ η g s b l x ∂μ)=(∫x,shellCombo (shellZ s b) (shellY s l)
      (HermitianPair M l s) (HermitianPair M b l) (HermitianPair M l l) (HermitianPair M l l) (-1) χ η g x ∂μ):=by
    apply integral_congr_ae;exact ae_of_all _ fun x=>by simp [secondIntegrand,shellCombo,shellZ,shellY,tensor,betaS,betaB,betaL,shellTest,sub_eq_add_neg]
  rw [r₁,i₁] at f₁;rw [r₂,i₂] at f₂;constructor <;> linarith
end EAC.ResultI.Weighted15.Shell16
end

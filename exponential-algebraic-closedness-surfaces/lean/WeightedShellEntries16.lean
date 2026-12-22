module
public import WeightedCanonicalMotion16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
structure EntryLaws (K:RadiusLaw n)(μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(β:ℝ):Prop where
  shift:∀u i j,∀g:C_c(Vec (n+1),ℝ),(∫x,(g x:ℂ)*M i j x ∂μ)=∫x,(g (motionShift n u x):ℂ)*M i j x ∂μ
  scale:∀c i j,∀g:C_c(Vec (n+1),ℝ),(∫x,(g x:ℂ)*M i j x ∂μ)=
    (Real.exp ((1+β)*c)*motionD K.w K.a c i*motionD K.w K.a c j:ℂ)*∫x,(g (K.dilate c x):ℂ)*M i j x ∂μ

variable {K:RadiusLaw n} {μ:Measure (Vec (n+1))} {M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ} {β:ℝ}
def EntryLaws.trans (W:EntryLaws K μ M β) (ae:∀ᵐx ∂μ,x∈goodCylinder n)(t:ℝ):
    AffineCurrent μ M (goodCylinder n) where
  D:=motionShift n t;offset:=timePair (t:ℂ) 0;d:=fun _=>1;dpos:=fun _=>one_pos
  formula:=motion_shift_affine t;op:=good_open;maps:=shift_maps t;full:=ae
  H:=1;hp:=one_pos;law:=fun i j g=>by simpa using W.shift t i j g

def EntryLaws.dil (W:EntryLaws K μ M β) (ae:∀ᵐx ∂μ,x∈goodCylinder n)(t:ℝ):
    AffineCurrent μ M (goodCylinder n) where
  D:=K.dilate t;offset:=0;d:=motionD K.w K.a t;dpos:=motion_pos K.w K.a t
  formula:=motion_scale_affine K.w K.a t;op:=good_open;maps:=scale_maps K.w K.a t;full:=ae
  H:=Real.exp ((1+β)*t);hp:=Real.exp_pos _;law:=W.scale t

structure ShellEigen (K:RadiusLaw n)(f:Vec (n+1)→ℝ)(r:ℝ):Prop where
  shift:∀t,AffineEigen (U:=goodCylinder n) (motionShift n t) (lift f) 1
  scale:∀t,AffineEigen (U:=goodCylinder n) (K.dilate t) (lift f) (Real.exp (r*t))

theorem radiusEigen (K:RadiusLaw n):ShellEigen K K.s 0:=
  ⟨fun t=>(K.shiftEigen t).1,fun t=>by simpa using (K.scaleEigen t).1⟩
theorem logEigen (K:RadiusLaw n):ShellEigen K (logIm n) 0:=
  ⟨fun t=>(K.shiftEigen t).2.1,fun t=>by simpa using (K.scaleEigen t).2.1⟩
theorem realEigen (K:RadiusLaw n):ShellEigen K timeReal 1:=
  ⟨fun t=>(K.shiftEigen t).2.2,fun t=>by simpa using (K.scaleEigen t).2.2⟩

variable [IsFiniteMeasure μ] (W:EntryLaws K μ M β) (ae:∀ᵐx ∂μ,x∈goodCylinder n)
    (li:∀i j,LocallyIntegrable (M i j) μ)
include W li in
theorem EntryLaws.pairMove {f g:Vec (n+1)→ℝ}{r v:ℝ}(fr:ShellEigen K f r)(gv:ShellEigen K g v):
    DensityMove (K.moving ae) (HermitianPair M f g) (β+r+v):=by
  constructor
  · intro t;have h:=(W.trans ae t).pair_law li one_pos one_pos (fr.shift t) (gv.shift t)
    change BothSigns μ (motionShift n t) (HermitianPair M f g) ((1:ℝ)*1*1)⁻¹ at h
    simpa [RadiusLaw.moving] using h
  · intro t;have h:=(W.dil ae t).pair_law li (Real.exp_pos _) (Real.exp_pos _) (fr.scale t) (gv.scale t)
    change BothSigns μ (K.dilate t) (HermitianPair M f g) (Real.exp ((1+β)*t)*Real.exp (r*t)*Real.exp (v*t))⁻¹ at h
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_neg,show -((1+β)*t+r*t+v*t)= -(1+(β+r+v))*t by ring] at h
    exact h
include W li in
theorem EntryLaws.leviMove {f:Vec (n+1)→ℝ}{r:ℝ}(fr:ShellEigen K f r):
    DensityMove (K.moving ae) (shellLevi M f) (β+r):=by
  constructor
  · intro t;have h:=(W.trans ae t).levi_law li one_pos (fr.shift t)
    change BothSigns μ (motionShift n t) (shellLevi M f) ((1:ℝ)*1)⁻¹ at h
    simpa [RadiusLaw.moving] using h
  · intro t;have h:=(W.dil ae t).levi_law li (Real.exp_pos _) (fr.scale t)
    change BothSigns μ (K.dilate t) (shellLevi M f) (Real.exp ((1+β)*t)*Real.exp (r*t))⁻¹ at h
    rw [←Real.exp_add,←Real.exp_neg,show -((1+β)*t+r*t)= -(1+(β+r))*t by ring] at h
    exact h
end EAC.ResultI.Weighted15.Shell16
end

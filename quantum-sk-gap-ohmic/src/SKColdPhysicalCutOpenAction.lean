module
public import SKColdLineMeshNormalization
public import SKColdLineMeshLabels
public import SKColdPhysicalMajorantAllFine

@[expose] public section
noncomputable section
open Set Finset MeasureTheory Filter Topology Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

open SKCold.Winding

private theorem sum_if_subtype {U : Type*} [Fintype U] (p : U→Prop) [DecidablePred p]
    (f : U→ℝ) : (∑ i : U,if p i then f i else 0)=(∑ i : Subtype p,f i.val) := by
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter]
  simp

/-- The strict endpoint d<D is the literal retarded tag range
    1,…,D−1 of a physicalLineCut. The free label at tag zero stays. -/
def lineRetardedCut (h : ℝ) (D : ℕ) (K : ℝ→ℝ) (s : ℝ) :=
  if |s| < h*D then K s else 0

def clippedOpenContribution {r D : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (σ : LineMeshV r D→Parity) (e : OpenClipLabel r D) : ℝ :=
  match e with
  | Sum.inl i => meshFreeBond (rho Γ h)*spinChar (σ i.castSucc+σ i.succ)
  | Sum.inr p => h^2*K (h*((p.val.2.val:ℝ)-p.val.1.val))*
      spinChar (σ p.val.1+σ p.val.2)

theorem clippedOpenContribution_live {r D : ℕ} (Γ h : ℝ) (K : ℝ→ℝ)
    (σ : ↥(lineSites r D)→Parity) (e : ActiveLineLabel r D) :
    physicalDispJ Γ h K ((finiteLineLabels (Fin D) r D e.val).2:ℕ)*
      spinChar (σ (finiteLineSrc e.val)+σ (finiteLineDst e.val)) =
      clippedOpenContribution Γ h K (spinRelabel (lineMeshVertexEquiv r D).symm σ) (liveToOpen e) := by
  let v := lineMeshVertexEquiv r D
  have ha : v (liveA e)=finiteLineSrc e.val := v.apply_symm_apply _
  have hb : v (liveB e)=finiteLineDst e.val := v.apply_symm_apply _
  by_cases ht : (liveTag e:ℕ)=0
  · rw [liveToOpen,dif_pos ht]
    change physicalDispJ Γ h K (liveTag e)*_ = _
    rw [ht]
    have hf := live_free_next e ht
    simp only [physicalDispJ,clippedOpenContribution,spinRelabel,Equiv.coe_fn_mk,
      Function.comp_apply,Equiv.symm_symm]
    have hi : (liveA e).val<LineMeshN r D := by
      have hy := (liveB e).isLt
      rw [hf] at hy
      omega
    have ej : (⟨(liveA e).val,hi⟩ : Fin (LineMeshN r D)).succ=liveB e := Fin.ext hf.symm
    have ei : (⟨(liveA e).val,hi⟩ : Fin (LineMeshN r D)).castSucc=liveA e := Fin.ext rfl
    change _ = meshFreeBond (rho Γ h)*spinChar
      (σ (v (⟨(liveA e).val,hi⟩ : Fin (LineMeshN r D)).castSucc)+
       σ (v (⟨(liveA e).val,hi⟩ : Fin (LineMeshN r D)).succ))
    rw [ei,ej,ha,hb]
  · rw [liveToOpen,dif_neg ht]
    change physicalDispJ Γ h K (liveTag e)*_ = _
    have hl := live_ret_tag e ht
    have hp : (liveA e).val≤(liveB e).val := (live_increasing e).le
    have eReal : ((liveB e).val:ℝ)-(liveA e).val=(liveTag e:ℝ) := by
      rw [←Nat.cast_sub hp,hl]
    simp only [clippedOpenContribution,spinRelabel,Equiv.coe_fn_mk,
      Function.comp_apply,Equiv.symm_symm]
    rw [ha,hb,eReal]
    cases hTag : (liveTag e:ℕ) with
    | zero => exact False.elim (ht hTag)
    | succ n => simp [physicalDispJ]

theorem original_open_ordered_clip_action {r D : ℕ} (Γ h : ℝ) (hh : 0<h)
    {K : ℝ→ℝ} (he : Function.Even K) (σ : LineMeshV r D→Parity) :
    bondAction (meshSrc (LineMeshN r D)) (meshDst (LineMeshN r D))
      (openMeshJ Γ h (lineRetardedCut h D K) (fun i=>h*(i.val:ℝ))) σ =
    (∑ e : OpenClipLabel r D,clippedOpenContribution Γ h K σ e) +
      ((LineMeshN r D+1:ℕ):ℝ)*(h^2*lineRetardedCut h D K 0)/2 := by
  let w (i j : LineMeshV r D) :=
    h^2*lineRetardedCut h D K (h*(i.val:ℝ)-h*(j.val:ℝ))
  have ew (i j : LineMeshV r D) : w i j=w j i := by
    have e : h*(j.val:ℝ)-h*(i.val:ℝ) = -(h*(i.val:ℝ)-h*(j.val:ℝ)) := by ring
    change h^2*lineRetardedCut h D K (h*(i.val:ℝ)-h*(j.val:ℝ)) =
      h^2*lineRetardedCut h D K (h*(j.val:ℝ)-h*(i.val:ℝ))
    rw [e]
    simp only [lineRetardedCut,abs_neg,he (h*(i.val:ℝ)-h*(j.val:ℝ))]
  have hs := physical_ordered_half_to_ascending w ew σ
  have eW (i : LineMeshV r D) : w i i=h^2*lineRetardedCut h D K 0 := by simp [w]
  simp_rw [eW] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have eRet : (∑ p : LineMeshV r D×LineMeshV r D,
      (if p.1<p.2 then w p.1 p.2*spinChar (σ p.1+σ p.2) else 0)) =
      ∑ p : ClipPair r D,h^2*K (h*((p.val.2.val:ℝ)-p.val.1.val))*
        spinChar (σ p.val.1+σ p.val.2) := by
    calc
      _ = ∑ p : LineMeshV r D×LineMeshV r D,
          if p.1<p.2 ∧ p.2.val-p.1.val<D then
            h^2*K (h*((p.2.val:ℝ)-p.1.val))*spinChar (σ p.1+σ p.2) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p.1<p.2
        · have hle : p.1.val≤p.2.val := hp.le
          have hrp : (p.1.val:ℝ)≤p.2.val := by exact_mod_cast hle
          have er : h*(p.1.val:ℝ)-h*(p.2.val:ℝ) =
              -(h*((p.2.val:ℝ)-p.1.val)) := by ring
          have en : 0≤h*((p.2.val:ℝ)-p.1.val) := mul_nonneg hh.le (sub_nonneg.mpr hrp)
          have cut : h*((p.2.val:ℝ)-p.1.val)<h*D ↔ p.2.val-p.1.val<D := by
            rw [mul_lt_mul_iff_of_pos_left hh,← Nat.cast_sub hle]
            exact_mod_cast Iff.rfl
          rw [if_pos hp]
          unfold w lineRetardedCut
          rw [er,abs_neg,abs_of_nonneg en,he (h*((p.2.val:ℝ)-p.1.val))]
          by_cases hD : p.2.val-p.1.val<D
          · rw [if_pos (cut.mpr hD),if_pos (And.intro hp hD)]
          · rw [if_neg (fun hlt=>hD (cut.mp hlt)),if_neg (fun foo=>hD foo.2)]
            simp
        · simp [hp]
      _ = _ := sum_if_subtype (fun p : LineMeshV r D×LineMeshV r D=>p.1<p.2 ∧ p.2.val-p.1.val<D)
        (fun p=>h^2*K (h*((p.2.val:ℝ)-p.1.val))*spinChar (σ p.1+σ p.2))
  rw [eRet] at hs
  unfold bondAction
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [meshSrc,meshDst,openMeshJ,clippedOpenContribution,Sum.elim_inl,Sum.elim_inr]
  have er : (∑ q : LineMeshV r D×LineMeshV r D,
      h^2/2*lineRetardedCut h D K (h*(q.1.val:ℝ)-h*(q.2.val:ℝ))*
        spinChar (σ q.1+σ q.2)) = ∑ q : LineMeshV r D×LineMeshV r D,
      (w q.1 q.2/2)*spinChar (σ q.1+σ q.2) :=
    Finset.sum_congr rfl (fun q _=>by unfold w;ring)
  rw [er,hs]
  ring

def physicalLineJ {r D : ℕ} (Γ h : ℝ) (K : ℝ→ℝ) (e : LineIndex (Fin D) r D) :=
  if (finiteLineLabels (Fin D) r D e).1.2 =
      physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ)
    then physicalDispJ Γ h K ((finiteLineLabels (Fin D) r D e).2:ℕ) else 0

/-- Exact zero-field action equality modulo the sole normalized
    diagonal constant, between the literal finite covering cut and
    the original ordered open physical mesh clipped at its tag cutoff. -/
theorem physicalLineCut_open_action {r D : ℕ} (Γ h : ℝ) (hh : 0<h)
    {K : ℝ→ℝ} (he : Function.Even K) (σ : ↥(lineSites r D)→Parity) :
    bondAction finiteLineSrc finiteLineDst (physicalLineJ Γ h K) σ =
      bondAction (meshSrc (LineMeshN r D)) (meshDst (LineMeshN r D))
        (openMeshJ Γ h (lineRetardedCut h D K) (fun i=>h*(i.val:ℝ)))
        (spinRelabel (lineMeshVertexEquiv r D).symm σ) -
        ((LineMeshN r D+1:ℕ):ℝ)*(h^2*lineRetardedCut h D K 0)/2 := by
  rw [original_open_ordered_clip_action Γ h hh he,add_sub_cancel_right]
  unfold bondAction physicalLineJ
  simp_rw [ite_mul,zero_mul]
  rw [sum_if_subtype]
  apply Fintype.sum_equiv (liveToOpenEquiv r D)
  exact clippedOpenContribution_live Γ h K σ

end SKCold.Current
end
end

#print axioms SKCold.Current.clippedOpenContribution_live
#print axioms SKCold.Current.original_open_ordered_clip_action
#print axioms SKCold.Current.physicalLineCut_open_action

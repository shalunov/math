module
public import OrdinaryNormalJump16
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def door (b:Bool)(t:ℝ):ℝ:=if b then Real.smoothTransition t else 1-Real.smoothTransition t
def parity (b:Bool):ℝ:=if b then 1 else -1
def layerKernel (t:ℝ):ℝ:=deriv Real.smoothTransition t
theorem door_deriv (b:Bool)(t:ℝ):HasDerivAt (door b) (parity b*layerKernel t) t:=by
  have h:HasDerivAt Real.smoothTransition (layerKernel t) t:=(Real.smoothTransition.contDiff (n:=1)).differentiable (by simp) t |>.hasDerivAt
  cases b
  · change HasDerivAt (fun x=>1-Real.smoothTransition x) (_*_) _;simpa [parity] using h.const_sub 1
  change HasDerivAt Real.smoothTransition (_*_) _;simpa [parity] using h
theorem kernel_off (s:ℝ)(h:1 < |s|):layerKernel s=0:=by
  rcases lt_or_ge s 0 with l|r
  · have eq:Real.smoothTransition =ᶠ[𝓝 s] (fun _=>0):=(gt_mem_nhds l).mono fun v hv=>Real.smoothTransition.zero_of_nonpos hv.le
    simp [layerKernel,eq.deriv_eq]
  rw [abs_of_nonneg r] at h
  have eq:Real.smoothTransition =ᶠ[𝓝 s] (fun _=>1):=(lt_mem_nhds h).mono fun v hv=>Real.smoothTransition.one_of_one_le hv.le
  simp [layerKernel,eq.deriv_eq]

theorem door_eventual {β:Type*}{l:Filter β}{t ε:β→ℝ}{x:ℝ}(pos:∀i,0<ε i)
    (ts:Tendsto t l (𝓝 x))(es:Tendsto ε l (𝓝 0))(nz:x≠0)(b:Bool):
    ∀ᶠk in l,door b (t k/ε k)=(if b=decide (0<x) then (1:ℝ) else 0):=by
  rcases lt_or_gt_of_ne nz with neg|plus
  · filter_upwards [ts.eventually_lt_const neg] with k hk;cases b <;>
      simp [door,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hk.le (pos k).le),neg.not_gt]
  filter_upwards [es.eventually_lt ts plus] with k hk
  have hi:1≤t k/ε k:=(one_le_div (pos k)).mpr hk.le
  cases b <;> simp [door,Real.smoothTransition.one_of_one_le hi,plus]

def blend (I:Finset ι)(s:ι→Bool)(h:ι→ℝ):ℝ:=∏i∈I,door (s i) (h i)
def partialBlend (i:ι)(s:ι→Bool)(h:ι→ℝ):ℝ:=blend (Finset.univ.erase i) s h
def replace (i:ι)(s:ι→Bool)(b:Bool):ι→Bool:=Function.update s i b

theorem omit_stable {β:Type*}{l:Filter β}(i:ι)(q:ι→ℝ)(h:β→ι→ℝ)(ε:β→ℝ)(pos:∀i,0<ε i)
    (es:Tendsto ε l (𝓝 0))(hs:∀j,Tendsto (fun k=>h k j) l (𝓝 (q j)))(other:∀j,j≠i→q j≠0):
    let code:=fun j=>decide (0<q j)
    ∀ᶠk in l,∀s:ι→Bool,partialBlend i s (fun j=>h k j/ε k)=(if ∀j,j≠i→s j=code j then (1:ℝ) else 0):=by
  intro code
  have each (b:Bool)(j:ι):∀ᶠk in l,j≠i→door b (h k j/ε k)=(if b=code j then (1:ℝ) else 0):=by
    by_cases ji:j=i
    · exact Eventually.of_forall fun _ ne=>False.elim (ne ji)
    exact (door_eventual pos (hs j) es (other j ji) b).mono (fun k eq _=>eq)
  filter_upwards [eventually_all.mpr (fun b=>eventually_all.mpr (each b))] with k all s
  by_cases agrees:∀j,j≠i→s j=code j
  · rw [if_pos agrees];apply Finset.prod_eq_one;intro j hj
    have ji:=Finset.ne_of_mem_erase hj;rw [all (s j) j ji,if_pos (agrees _ ji)]
  rw [if_neg agrees];push_neg at agrees
  obtain ⟨j,ji,bad⟩:=agrees
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ji,Finset.mem_univ j⟩)
  simp [all (s j) j ji,bad]

theorem sign_contraction (i:ι)(code:ι→Bool)(G:(ι→Bool)→ℝ):
    (∑s:ι→Bool,(if ∀j,j≠i→s j=code j then 1 else 0)*parity (s i)*G s)=
     G (replace i code true)-G (replace i code false):=by
  have each(s:ι→Bool):(if ∀j,j≠i→s j=code j then 1 else 0)*parity (s i)*G s=
      (if s=replace i code true then G s else 0)-(if s=replace i code false then G s else 0):=by
    have ext (b:Bool): s=replace i code b↔s i=b ∧ ∀j,j≠i→s j=code j:=by
      constructor
      · rintro rfl;exact ⟨by simp [replace],fun j ji=>by simp [replace,ji]⟩
      rintro ⟨eq,yes⟩;funext j;by_cases ji:j=i <;> simp [replace,ji,eq,yes]
    simp only [ext];by_cases yes:∀j,j≠i→s j=code j <;> cases h:s i <;> simp [yes,parity,h]
  simp_rw [each];rw [Finset.sum_sub_distrib];simp
end EAC.ResultI.StrictCone.Newton16
end

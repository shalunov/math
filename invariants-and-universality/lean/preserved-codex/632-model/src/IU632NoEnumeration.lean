import IU632High
import IU632Full
import IU632QtoC

/-! An internal enumeration of one E₀ class, and the diagonal obstruction
to enumerating any full set of classes. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU823FO.TraceP Classical
noncomputable section
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

/-- Read the inverse of the full bijection in the diagonal formula. It need
only have a unique value at indices of the proposed cover that land in R. -/
theorem no_enumeration {R h : M.obj} (hr : full M.mem R (quot M))
    (cover : ∀ q, M.mem q R → ∃ i, M.mem i M.omega ∧ read M h i = q) : False := by
  obtain ⟨_,f,hf,inv⟩ := hr
  obtain ⟨g,hg,onto⟩ := q_to_c M
  let P := fun i => ∃ q, M.mem q (quot M) ∧
    M.mem (M.ordered q (read M h i)) f ∧ M.mem i (read M g q)
  obtain ⟨D,hD⟩ := sep (M:=M) M.omega (p:=fun i => ¬ P i) (by unfold P; fo)
  have hd : M.mem D (cantor M) := (M.power_spec _ _).mpr fun i hi => ((hD i).mp hi).1
  obtain ⟨q,hq,hgq⟩ := onto D hd
  obtain ⟨r,⟨hr,hfr⟩,_⟩ := hf.2 q hq
  obtain ⟨i,hi,e⟩ := cover r hr
  have iffD : P i ↔ M.mem i D := by
    unfold P
    rw [e]
    constructor
    · rintro ⟨p,hp,hfp,hm⟩
      have eq := (inv r hr).unique ⟨hp,(app_iff M _ _ _).mpr hfp⟩ ⟨hq,hfr⟩
      rwa [eq,read_spec hg hgq] at hm
    · intro hm
      exact ⟨q,hq,(app_iff M _ _ _).mp hfr,by rwa [read_spec hg hgq]⟩
  have hn : ¬ P i := fun u => ((hD i).mp (iffD.mp u)).2 u
  exact hn (iffD.mpr ((hD i).mpr ⟨hi,hn⟩))

/-- Decode the finite word at an internal index, then use x unchanged
from its length onward. A tabulation of any exceptional prefix suffices. -/
theorem enum_class (x : Real M) :
    ∃ f, ∀ y : Real M, E0 x y → ∃ i, M.mem i M.omega ∧ read M f i = y.v := by
  let F := fun w : N M => fun i => if i < lo w then look w i else bit x i
  have d : RV (base M) (fun a => tape (F (asN M a))) := by
    have b := Num.norm (V.root M)
    exact FnV.tape (Num.cond ((Num.norm (V.last _)).lt b.lo.up)
      (b.up.look (Num.norm (V.last _))) (RV.const x).bit)
  obtain ⟨f,hf,he⟩ := graph_exists_on (M:=M) M.omega (B:=fun r => M.mem r (cantor M))
    d.v (fun a _ => (M.power_spec _ _).mpr (tape (F (asN M a))).sub)
  refine ⟨f,?_⟩
  rintro y ⟨n,hn⟩
  let w := tab n (bit y)
  have eq : F w = bit y := by
    funext i
    unfold F w
    rw [lo_tab]
    rcases split_lt i n with h|h
    · rw [ite_eq_left h,look_tab (bitIn y) h]
    · rw [ite_eq_right (nlt h),hn i h]
  refine ⟨w.v,w.ok,?_⟩
  rw [read_spec hf (he _ w.ok),asN_v,eq]
  exact congrArg Real.v (view_eq y)

end
end InvariantsUniversality.Chapter6.InternalJ

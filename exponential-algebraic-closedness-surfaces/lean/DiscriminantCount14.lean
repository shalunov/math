module
public import TangentGeneric14
public import EndpointZeros14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14
variable {I J:Type} [Fintype I] [Fintype J]
def shifted (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j:J) (z:ℝ×ℝ) :=
  val e a b q j ![z.1,z.2]-((v j).1+(v j).2*z.2)
theorem shift_cont (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j:J) :
    Continuous (shifted e a b q v j) := by
  have h : Continuous (fun z:ℝ×ℝ=>(![z.1,z.2]:Space 2)) := (Homeomorph.finTwoArrow (X:=ℝ)).symm.continuous
  exact (((residual_smooth (e j) (specialise q (a j)) (specialise q (b j))).continuous).comp h).sub
    (continuous_const.add (continuous_const.mul continuous_snd))
theorem tangent_contact (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (j:J) (x t:ℝ)
    (zero:shifted e a b q v j (x,t)=0) (bad:¬VerticalRegular (shifted e a b q v j) x t) :
    ep (e j) (a j) (b j) q ![x,t]=pair (v j) := by
  let A:=specialise q (a j);let B:=specialise q (b j)
  let l:=velocity (e j) A B ![x,t]
  have hd : HasDerivAt (fun w=>shifted e a b q v j (x,w)) (l-(v j).2) t := by
    convert! (velocity_deriv (e j) A B x t).sub (((hasDerivAt_id' t).const_mul (v j).2).const_add (v j).1) using 1 <;> simp [l]
  have sm : ContDiff ℝ 1 (fun w=>shifted e a b q v j (x,w)) := by
    have h : ContDiff ℝ 1 (fun w:ℝ=>(![x,w]:Space 2)) := by
      apply contDiff_pi.mpr;intro i;fin_cases i
      · exact contDiff_const
      exact contDiff_id
    exact ((residual_smooth (e j) A B).comp h).sub (contDiff_const.add (contDiff_const.mul contDiff_id))
  have leq : l=(v j).2 := by
    by_contra ne;exact bad ⟨_,sub_ne_zero.mpr ne,sm.contDiffAt.hasStrictDerivAt' hd one_ne_zero⟩
  change residualFn (e j) A B ![x,t]-((v j).1+(v j).2*t)=0 at zero
  funext i;fin_cases i
  · change residualFn (e j) A B ![x,t]-t*l=(v j).1;rw [leq];linarith only [zero,mul_comm t (v j).2]
  exact leq
abbrev Origins (J:Type) := Bool ⊕ (Bool×J) ⊕ (J×J) ⊕ J
def box2 (L R:ℝ) := Icc (![-L,-R]:Space 2) ![L,R]
theorem box_in {L R x t:ℝ} (hx:x∈Icc (-L) L) (ht:t∈Icc (-R) R) : (![x,t]:Space 2)∈box2 L R := by
  constructor <;> intro i <;> fin_cases i <;> first | exact hx.1 | exact hx.2 | exact ht.1 | exact ht.2
def origin (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (L R:ℝ) : Origins J→Set ℝ
  | .inl s=>{if s then L else -L}
  | .inr (.inl (s,j))=>{x|meet e a b q v j ![x,if s then R else -R]}
  | .inr (.inr (.inl (j,k)))=>(fun z:Space 2=>z 0) '' {z|z∈box2 L R ∧ meet e a b q v j z ∧ meet e a b q v k z ∧ j≠k}
  | .inr (.inr (.inr j))=>(fun z:Space 2=>z 0) '' {z|z∈box2 L R ∧ ep (e j) (a j) (b j) q z=pair (v j)}
def clippedQuery (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) (L R:ℝ) (Q:(J→Fin 3)→Prop) :=
  Icc (-L) L ∩ accepted (shifted e a b q v) (-R) R Q
theorem origin_cover (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (v:J→ℝ×ℝ) {L:ℝ} (hL:0≤L) (R:ℝ) (Q:(J→Fin 3)→Prop)
    {x} (hx:x∈frontier (clippedQuery e a b q v L R Q)) : ∃i,x∈origin e a b q v L R i := by
  rcases frontier_inter_subset _ _ hx with sz|crit
  · have h:=sz.1;rw [frontier_Icc (neg_le_self hL)] at h
    rcases h with h|h
    · exact ⟨.inl false,h⟩
    exact ⟨.inl true,h⟩
  have haveL:x∈Icc (-L) L := by simpa only [isClosed_Icc.closure_eq] using crit.1
  obtain ⟨t,ht,j,hj,hbad⟩:=frontier_accepted (shift_cont e a b q v) _ _ Q crit.2
  have inside:=box_in haveL ht
  have meet_j : meet e a b q v j ![x,t] := sub_eq_zero.mp hj
  rcases hbad with left|right|⟨k,ne,hit⟩|critical
  · exact ⟨.inr (.inl (false,j)),show meet e a b q v j ![x,-R] from left ▸ meet_j⟩
  · exact ⟨.inr (.inl (true,j)),show meet e a b q v j ![x,R] from right ▸ meet_j⟩
  · exact ⟨.inr (.inr (.inl (j,k))),![x,t],⟨inside,meet_j,sub_eq_zero.mp hit,Ne.symm ne⟩,rfl⟩
  exact ⟨.inr (.inr (.inr j)),![x,t],⟨inside,tangent_contact e a b q v j x t hj critical⟩,rfl⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block

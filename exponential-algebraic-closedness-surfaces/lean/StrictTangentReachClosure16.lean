module
public import Advances
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A closed retained locus admitting local normal lifts with a single
uniform speed bound admits the full displacement, with no global
choice of sheets or globally compatible fan multiplicities. -/
theorem displacement_of_local {S:Set E} (cl:IsClosed S) (N:E→L[ℝ]F) (C:ℝ) (cp:0≤C)
    (step:∀x∈S,∀v:F,∀ᶠ t:ℝ in 𝓝[>] 0,∃y∈S,N (y-x)=t • v ∧ ‖y-x‖≤C*t*‖v‖)
    (z:E) (mem:z∈S) (h:F):∃w∈S,N (w-z)=h ∧ ‖w-z‖≤C*‖h‖:=by
  classical
  let D:Set (ℝ×E):={p|p.1∈Icc 0 1 ∧ p.2∈S ∧ N (p.2-z)=p.1 • h ∧ ‖p.2-z‖≤C*p.1*‖h‖}
  have cc₁:IsClosed {p:ℝ×E|N (p.2-z)=p.1 • h}:=isClosed_eq (by fun_prop) (by fun_prop)
  have cc₂:IsClosed {p:ℝ×E|‖p.2-z‖≤C*p.1*‖h‖}:=isClosed_le (by fun_prop) (by fun_prop)
  have dc:IsClosed D:= (isClosed_Icc.preimage continuous_fst).inter ((cl.preimage continuous_snd).inter (cc₁.inter cc₂))
  have incl:D⊆(Icc (0:ℝ) 1) ×ˢ closedBall z (C*‖h‖):=by
    intro p hp
    refine ⟨hp.1,?_⟩
    rw [mem_closedBall,dist_eq_norm]
    exact hp.2.2.2.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp.1.2 cp).trans_eq (mul_one C)) (norm_nonneg _))
  have cc:IsCompact D:=(isCompact_Icc.prod (isCompact_closedBall z _)).of_isClosed_subset dc incl
  have start:(0,z)∈D:=by simp [D,mem]
  obtain ⟨⟨a,x⟩,hit,big⟩:=cc.exists_isMaxOn ⟨_,start⟩ continuous_fst.continuousOn
  have a1:a=1:=by
    by_contra ne
    have lt:a<1:=lt_of_le_of_ne hit.1.2 ne
    have small:∀ᶠ t:ℝ in 𝓝[>] 0,t<1-a:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr lt))
    have positive:∀ᶠ t:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
    obtain ⟨t,positive,sm,w,ws,we,wb⟩:=(positive.and (small.and (step x hit.2.1 h))).exists
    have pos:0<t:=positive
    have nxt:(a+t,w)∈D:=by
      refine ⟨⟨by linarith [hit.1.1],by linarith⟩,ws,?_,?_⟩
      · rw [show w-z=(w-x)+(x-z) by abel,map_add,we,hit.2.2.1,add_smul,add_comm]
      · calc
          ‖w-z‖≤‖w-x‖+‖x-z‖:=by rw [show w-z=(w-x)+(x-z) by abel];exact norm_add_le _ _
          _≤C*t*‖h‖+C*a*‖h‖:=add_le_add wb hit.2.2.2
          _=C*(a+t)*‖h‖:=by ring
    have le:a+t≤a:=big nxt
    linarith
  exact ⟨x,hit.2.1,by simpa only [a1,one_smul] using hit.2.2.1,by simpa only [a1,mul_one] using hit.2.2.2⟩
end EAC.Tropical
end


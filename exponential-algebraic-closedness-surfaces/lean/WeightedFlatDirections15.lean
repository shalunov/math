module
public import WeightedFlatRadius15
public import WeightedRealExceptional15
@[expose] public section
noncomputable section
open Set Filter Topology InnerProductSpace
open scoped ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

theorem finite_positive_floor {Z:Type} {T:Set Z} (fin:T.Finite) (v:Z→ℝ)
    (p:∀z∈T,0<v z) : ∃ε:ℝ,0<ε ∧ ∀z∈T,2*ε<v z := by
  classical
  induction T,fin using Set.Finite.induction_on with
  | empty=>exact ⟨1,one_pos,by simp⟩
  | @insert z T hn ht ih=>
    obtain ⟨e,ep,small⟩:=ih (fun u h=>p u (Set.mem_insert_of_mem _ h))
    have pos:=p z (Set.mem_insert ..)
    refine ⟨min e (v z/4),lt_min ep (by positivity),fun u hu=>?_⟩
    obtain rfl|hu:=Set.mem_insert_iff.mp hu
    · linarith [min_le_right e (v u/4)]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) (small u hu)

theorem flat_radius_on_rays (w e:Fin n→ℕ) (L:ℕ) (lp:0<L) (deg:∀i,w i*e i=L)
    (T:Set (Vec n)) (fin:T.Finite) (nz:∀z∈T,z≠0) (a:ℕ):
    ∃p:ℕ,∃ε:ℝ,0<ε ∧
      (∀z:Vec n,z≠0→ContDiffAt ℝ ∞ (flatRadius e (p:ℂ) ε a L) z) ∧
      (∀t:ℂ,t≠0→∀z:Vec n,z≠0→flatRadius e (p:ℂ) ε a L (weightScale w t z)=
        (a:ℝ)*Real.log ‖t‖+flatRadius e (p:ℂ) ε a L z) ∧
      ∀z∈weightedSat w T,flatRadius e (p:ℂ) ε a L =ᶠ[𝓝 z]
        (fun x=>(a:ℝ)/L*Real.log ‖homogeneousPencil e (p:ℂ) x‖) := by
  obtain ⟨p,sep⟩:=separating_weighted_pencil w e L deg T fin nz
  have rp (z:Vec n) (mem:z∈T):0<radialRatio e (p:ℂ) z:=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sep z (subset_weightedSat w mem)))) (radial_mass_pos _ (nz _ mem))
  obtain ⟨ε,ep,small⟩:=finite_positive_floor fin _ rp
  refine ⟨p,ε,ep,fun _=>flat_radius_smooth _ _ ep _ _,fun t tn z zn=>flat_radius_scale _ _ _ lp deg _ t tn ep _ zn,?_⟩
  rintro _ ⟨z,hz,t,tn,rfl⟩
  have ne:weightScale w t z≠0:=by
    intro eq;apply nz z hz;funext j
    exact (mul_eq_zero.mp (congrFun eq j)).resolve_left (pow_ne_zero _ tn)
  apply flat_radius_local _ _ ep _ _ ne
  rw [radial_ratio_scale w e L deg _ t tn];exact small z hz
end EAC.ResultI.Weighted15
end

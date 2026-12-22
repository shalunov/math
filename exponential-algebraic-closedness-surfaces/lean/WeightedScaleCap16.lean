module
public import WeightedTrueOrders16
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Real Set Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15

variable {n b:ℕ}{V:Set (Point n)}
theorem rate_read_row (w:WeightedContact V)(H:Rows b n)(i:Fin b)(L:ℕ)
    (ord:∀j,(H*w.H) i j≠0→scaleWeights w j≤L)
    {t:ℂ}(nz:t≠0)(small:‖t‖≤1)(u v:Vec 2):
    ‖addMap H (restored w t u) i-addMap H (restored w t v) i‖*‖t‖^L≤
      (∑j,‖((H*w.H) i j:ℂ)‖)*‖w.s (t,u)-w.s (t,v)‖:=by
  let M:=H*w.H
  unfold restored
  rw [←add_comp,←add_comp]
  change ‖(∑j,(M i j:ℂ)*(w.s (t,u) j/t^scaleWeights w j))-(∑j,(M i j:ℂ)*(w.s (t,v) j/t^scaleWeights w j))‖*_≤_
  rw [←Finset.sum_sub_distrib]
  calc _ ≤ (∑j,‖(M i j:ℂ)*(w.s (t,u) j/t^scaleWeights w j)-(M i j:ℂ)*(w.s (t,v) j/t^scaleWeights w j)‖)*‖t‖^L:=
             mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
       _ ≤ _:=by
         rw [Finset.sum_mul,Finset.sum_mul];apply Finset.sum_le_sum;intro j _
         by_cases zero:M i j=0
         · change _≤‖(M i j:ℂ)‖*_;simp [zero]
         · rw [←mul_sub,←sub_div,norm_mul,norm_div,norm_pow]
           have tp:0<‖t‖^scaleWeights w j:=pow_pos (norm_pos_iff.mpr nz) _
           have le:=pow_le_pow_of_le_one (norm_nonneg t) small (ord j zero)
           have pc:‖w.s (t,u) j-w.s (t,v) j‖≤‖w.s (t,u)-w.s (t,v)‖:=norm_le_pi_norm (w.s (t,u)-w.s (t,v)) j
           calc _ ≤ (‖(M i j:ℂ)‖*(‖w.s (t,u) j-w.s (t,v) j‖/‖t‖^scaleWeights w j))*‖t‖^scaleWeights w j:=
                     mul_le_mul_of_nonneg_left le (by positivity)
                _ = ‖(M i j:ℂ)‖*‖w.s (t,u) j-w.s (t,v) j‖:=by field_simp
                _ ≤ _:=mul_le_mul_of_nonneg_left pc (norm_nonneg _)

theorem scale_cap (w:WeightedContact V)(v:Vec 2)(inside:v∈w.O)(H:Rows b n)(L:ℕ)
    (ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),v),IsOpen U ∧ ∀(t:ℂ)(x y:Vec 2),(t,x)∈U→(t,y)∈U→t≠0→‖t‖≤1→
      dist x y≤ε*‖t‖^L→∀i,‖addMap H (restored w t x) i-addMap H (restored w t y) i‖<1:=by
  obtain ⟨K,S,hood,lip⟩:=(w.hol v inside).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨U,sub,op,hit⟩:=_root_.mem_nhds_iff.mp hood
  let M:Fin b→ℝ:=fun i=>∑j,‖((H*w.H) i j:ℂ)‖
  let C:ℝ:=(∑i,M i)*(K:ℝ)+1
  have m0 (i):0≤M i:=Finset.sum_nonneg fun j _=>norm_nonneg _
  have cn:0<C:=by dsimp [C];positivity
  let ε:ℝ:=1/(2*C)
  refine ⟨ε,by dsimp [ε];positivity,U,op.mem_nhds hit,op,?_⟩
  intro t x y xu yu nz sm near i
  have sv:‖w.s (t,x)-w.s (t,y)‖≤K*dist x y:=by
    simpa [dist_eq_norm,Prod.norm_def] using lip.dist_le_mul (t,x) (sub xu) (t,y) (sub yu)
  have e:=rate_read_row w H i L (ord i) nz sm x y
  have mC:M i*(K:ℝ)<C:=by
    have le:M i≤∑j,M j:=Finset.single_le_sum (fun j _=>m0 j) (Finset.mem_univ i)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le K.coe_nonneg) (lt_add_one _)
  have ht:0<‖t‖^L:=pow_pos (norm_pos_iff.mpr nz) _
  have small:M i*(K:ℝ)*ε<1:=by dsimp [ε];rw [mul_one_div,div_lt_iff₀ (by positivity)];linarith
  have le:=e.trans (mul_le_mul_of_nonneg_left (sv.trans (mul_le_mul_of_nonneg_left near K.coe_nonneg)) (m0 i))
  change _≤M i * ((K:ℝ)*(ε*‖t‖^L)) at le
  rw [←mul_assoc,←mul_assoc] at le
  by_contra! g;exact (not_lt_of_ge (le_trans (by simpa using mul_le_mul_of_nonneg_right g ht.le) le)) (mul_lt_mul_of_pos_right small ht)
end EACJensen16.Raw16
end

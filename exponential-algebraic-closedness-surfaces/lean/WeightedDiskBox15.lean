module
public import WeightedGraphConcentration15
public import WeightedStripCauchy15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ENNReal Function
namespace EAC.ResultI.Weighted15

def diskBox {e:ℕ} (j:Fin e) (R ε:ℝ):Set (Vec e):=
  Set.pi univ (fun i=>if i=j then stripRect ε ε else stripRect R R)

theorem diskBox_meas {e:ℕ} (j:Fin e) (R ε:ℝ):MeasurableSet (diskBox j R ε):=by
  apply MeasurableSet.pi (to_countable _);intro i _;split <;>exact stripRect_meas ..

theorem diskBox_volume {e:ℕ} (j:Fin e) (R ε:ℝ):
    volume (diskBox j R ε)=((ENNReal.ofReal (2*R))^2)^(e-1)*4*(ENNReal.ofReal ε)^2:=by
  classical
  rw [diskBox,volume_pi_pi,←Finset.prod_erase_mul _ _ (a:=j) (Finset.mem_univ _)]
  have aux (i:Fin e) (h:i∈Finset.univ.erase j):
      volume (if i=j then stripRect ε ε else stripRect R R)=(ENNReal.ofReal (2*R))^2:=by
    simp [Finset.ne_of_mem_erase h,stripRect_volume,sq]
  rw [Finset.prod_congr rfl aux];simp only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,ite_true,stripRect_volume]
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]; ring

theorem in_diskBox {e:ℕ} {j:Fin e} {x:Vec e} {R ε:ℝ} (base:‖x‖≤R) (small:‖x j‖≤ε):x∈diskBox j R ε:=by
  intro i _
  by_cases ij:i=j
  · subst i
    have r:=abs_le.mp ((Complex.abs_re_le_norm _).trans small)
    have h:=abs_le.mp ((Complex.abs_im_le_norm _).trans small)
    simp [stripRect,r,h]
  · have b:‖x i‖≤R:=(norm_le_pi_norm x i).trans base
    have r:=abs_le.mp ((Complex.abs_re_le_norm _).trans b)
    have h:=abs_le.mp ((Complex.abs_im_le_norm _).trans b)
    simp [ij,stripRect,r,h]

theorem in_fullBox {e:ℕ} {x:Vec e} {R:ℝ} (base:‖x‖≤R) (ε:ℝ):x∈stripBox ∅ R 0 ε:=by
  intro i _
  have b:‖x i‖≤R:=(norm_le_pi_norm x i).trans base
  have r:=abs_le.mp ((Complex.abs_re_le_norm _).trans b)
  have h:=abs_le.mp ((Complex.abs_im_le_norm _).trans b)
  simp [stripRect,r,h]

end EAC.ResultI.Weighted15
end

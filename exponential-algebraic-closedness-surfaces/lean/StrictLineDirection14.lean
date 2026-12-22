module
public import StrictLineComplement14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n d : ℕ}

/-- Any nonzero rational direction in the additive *linear span* suffices
for the true good-cone conclusion; no rationality of the span or the cone
itself is assumed. The character basis is extended within the annihilator
of that one direction while retaining the whole rational envelope. -/
theorem goodCone_rational_direction {X : Set (Vec n)} {V W : Set (Point n)} {R}
    (h : FiberModel V R W) (hx : InitialComponent V X) (test : FiberTest W X)
    (u : Row n) (un : u ≠ 0) (hin : liftInteger u ∈ Submodule.span ℂ X) :
    GoodDirection W X := by
  classical
  obtain ⟨v,_⟩ := hx.2.2.2.1
  have L : 2 ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
  let H := Submodule.span ℂ X
  obtain ⟨r,P,ind,inP,total⟩ := rational_envelope H
  have lowdim := finrank_span_lower hx.2.2.2.1
  have hk := Submodule.finrank_mono inP
  have kr := complex_ker_dim ind
  have rlt : r < d+2 := by change finrank ℂ (Submodule.span ℂ X) ≤ _ at hk; omega
  have ann : Annihilates X P := fun x hX => (integralRows_apply P x).symm.trans
    (inP (Submodule.subset_span hX))
  have pdom := proper_annihilator_quotient h test P ind rlt ann
  let T := {a : Row (d+2) | integerDot a u = 0}
  obtain ⟨C,ci,ch⟩ := integer_line_equations u un
  have cdim : CharDim W C d := by
    simpa using h.defect (d+1) (by omega) (by omega) C ci
  have pT (i : Fin r) : P i ∈ T := by
    have eq := congrFun ((integralRows_apply P (liftInteger u)).symm.trans (inP hin)) i
    have hz : (integerDot (P i) u:ℂ) = 0 := (lin_integer (P i) u).symm.trans eq
    exact_mod_cast hz
  have high : ¬ AtLeast W Prod.snd (d+1) := by simpa using h.codim.2
  obtain ⟨D,domD,dT,inc⟩ := restricted_character_basis h.closed h.irred high T C ch cdim P pT pdom
  obtain ⟨A,ai,reg,out,copy⟩ := regular_complement_lines h.closed h.irred high D domD u un dT
  suffices full : H.map (integralRows A) = ⊤ by
    exact ⟨A,ai,projected_dominance hx.2.1 hx.2.2.2.2.2 full,reg⟩
  by_contra bad
  let a := separatingNormal A u
  have sep : ∃ i, integerDot (A i) u ≠ 0 := by
    by_contra! all
    apply out
    rw [integralRows_apply]
    exact funext fun j => (lin_integer (A j) u).trans (by rw [all]; simp)
  have ne : a ≠ 0 := separatingNormal_nonzero A ai u sep
  have ah := bad_projection_normal A u hin out bad
  have onP := total a ah
  have onA (z : Vec (d+2)) (hz : z ∈ (integralRows A).ker) : lin a z = 0 := by
    have az := (integralRows_apply A z).symm.trans hz
    change lin (separatingNormal A u) z = 0
    rw [separatingNormal_linear,show lin (A 0) z = 0 from congrFun az 0,
      show lin (A 1) z = 0 from congrFun az 1]
    ring
  obtain ⟨z,dot⟩ := singleton_indep ne (fun _ : Fin 1 => 1)
  obtain ⟨v,hv,equal⟩ := copy z
  have matchP : integralRows P v = integralRows P z := by
    rw [integralRows_apply,integralRows_apply] at equal ⊢
    funext j
    obtain ⟨i,he⟩ := inc j
    change lin (P j) v = lin (P j) z
    rw [← he]
    exact congrFun equal i
  have kp : z-v ∈ (integralRows P).ker := by
    change integralRows P (z-v) = 0
    rw [map_sub,matchP,sub_self]
  have cancel := onP (z-v) kp
  have linSub : lin a (z-v) = lin a z - lin a v := by simp [lin,mul_sub,Finset.sum_sub_distrib]
  rw [linSub,onA _ hv,sub_zero] at cancel
  exact zero_ne_one (cancel.symm.trans (congrFun dot 0))

end EAC.ResultI.StrictCone
end

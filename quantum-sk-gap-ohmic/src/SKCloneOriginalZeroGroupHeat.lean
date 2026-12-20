module
public import SKClonePhysicalGroupCoreSmoke
public import SKTVectorHeat
public import SKTHeatLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {d : ℕ} {F : ℝ→ℝ} {C : ℝ}

private theorem clone_logDraw_pushforward {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A→B} (hf : MeasurePreserving f μ ν)
    {g : B→ℝ} (hg : Measurable g) (m : ℝ) :
    logDraw μ m (fun z=>g (f z))=logDraw ν m g := by
  by_cases hm : m=0
  · simp only [logDraw,if_pos hm]
    exact sampled_integral hf hg
  · simp only [logDraw,if_neg hm]
    have hm' : Measurable (fun z=>Real.exp (m*g z)) := (measurable_const.mul hg).exp
    have e : (∫ z,Real.exp (m*g (f z)) ∂μ)=∫ z,Real.exp (m*g z) ∂ν := sampled_integral hf hm'
    rw [e]

theorem clone_zero_test_common_step (hd : 0<d) (hF : Measurable F)
    (a : ℕ→ℝ) (m x : ℝ) :
    cloneGroupLogStep (clonePhysicalStaticDriver a 0) (m/(d:ℝ))
        (fun y : Fin d→ℝ=>∑ i,F (y i)) (fun _=>x) =
      (d:ℝ)*massStep m (a 0) F x := by
  let f (z : Unit⊕Fin d→ℝ) := z (.inl ())
  let g (z : ℝ) := (d:ℝ)*F (x+a 0*z)
  have hf : MeasurePreserving f (white (Unit⊕Fin d)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Unit⊕Fin d=>gaussianReal 0 1) (.inl ())
  have hG : Measurable (fun z : ℝ=>(d:ℝ)*F z) := measurable_const.mul hF
  have hg : Measurable g := hG.comp (measurable_const.add (measurable_const.mul measurable_id))
  have e (z : Unit⊕Fin d→ℝ) :
      (∑ i,F (((fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver a 0) 0 z) i)) =
        g (f z) := by
    simp only [Pi.add_apply,cloneWindLinear,Fintype.sum_sum_type,clonePhysicalStaticDriver,
      Fintype.sum_unique,Pi.zero_apply,ite_self,zero_mul,Finset.sum_const_zero,add_zero,
      g,f,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  unfold cloneGroupLogStep
  simp_rw [e]
  rw [clone_logDraw_pushforward hf hg,draw_heat hG]
  exact clone_common_mass_step d m (a 0) x (Nat.cast_ne_zero.mpr hd.ne') F

theorem clone_zero_test_private_step (hF : controlledLog C F) (r : ℕ→ℝ) (m : ℝ) (x : Fin d→ℝ) :
    cloneGroupLogStep (clonePhysicalStaticDriver 0 r) m (fun y : Fin d→ℝ=>∑ i,F (y i)) x =
      ∑ i,massStep m (r 0) F (x i) := by
  let f (z : Unit⊕Fin d→ℝ) (i : Fin d) := z (.inr i)
  let g (z : Fin d→ℝ) := ∑ i,F (x i+r 0*z i)
  have hf : MeasurePreserving f (white (Unit⊕Fin d)) (white (Fin d)) := white_crop Sum.inr_injective
  have hg : Measurable g := Finset.measurable_fun_sum _ fun i _=>
    hF.1.comp (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
  have e (z : Unit⊕Fin d→ℝ) :
      (∑ i,F ((x+cloneWindLinear (clonePhysicalStaticDriver 0 r) 0 z) i))=g (f z) := by
    simp only [Pi.add_apply,cloneWindLinear,Fintype.sum_sum_type,clonePhysicalStaticDriver,
      Fintype.sum_unique,Pi.zero_apply,zero_mul,zero_add,ite_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,g,f]
  unfold cloneGroupLogStep
  simp_rw [e]
  rw [clone_logDraw_pushforward hf hg]
  by_cases h : m=0
  · subst m
    simpa [logDraw,g] using heat_vec_mean hF (r 0) x 0
  · rw [logDraw,if_neg h]
    have e' := heat_vec_exp hF (r 0) x 0 h
    simp only [add_zero] at e'
    change Real.log (∫ z,Real.exp (m*(∑ i,F (x i+r 0*z i))) ∂white (Fin d))/m=_
    rw [e',Real.log_exp,mul_div_cancel_left₀ _ h]

/-- Above the physical split the exact zero-tested original
group pressure becomes the sum of independent scalar towers. -/
theorem clone_zero_test_private_tower (hF : controlledLog C F)
    (w r : ℕ→ℝ) (hw : ∀ j,0≤w j) (l : ℕ) (x : Fin d→ℝ) :
    cloneGroupBackward (fun y : Fin d→ℝ=>∑ i,F (y i)) l
      (clonePhysicalStaticDriver 0 r) w x = ∑ i,heatTower w r l F (x i) := by
  induction l generalizing w r x with
  | zero => rfl
  | succ l ih =>
    change cloneGroupLogStep (clonePhysicalStaticDriver 0 r) (w 0)
      (cloneGroupBackward (fun y : Fin d→ℝ=>∑ i,F (y i)) l
        (clonePhysicalStaticDriver 0 (shiftSeq r)) (shiftSeq w)) x=_
    rw [funext (ih (shiftSeq w) (shiftSeq r) (fun j=>hw (j+1)))]
    obtain ⟨_,hF'⟩ := heat_tree_control (w:=shiftSeq w) l (shiftSeq r) hF (fun j=>hw (j+1))
    rw [clone_zero_test_private_step hF']
    simp only [heat_from_left]

/-- Below the split, only along the genuine common diagonal, the
original group pressure is d times the scalar tower, and m/d is
essential. The tower may be arbitrary off the diagonal. -/
theorem clone_zero_test_common_tower {H : (Fin d→ℝ)→ℝ}
    (hd : 0<d) (hF : controlledLog C F)
    (hH : ∀ x,H (fun _=>x)=(d:ℝ)*F x)
    (w r : ℕ→ℝ) (hw : ∀ j,0≤w j) (l : ℕ) (x : ℝ) :
    cloneGroupBackward H l (clonePhysicalStaticDriver r 0) (fun j=>w j/(d:ℝ)) (fun _=>x)
      =(d:ℝ)*heatTower w r l F x := by
  induction l generalizing w r x with
  | zero => exact hH x
  | succ l ih =>
    let F' := heatTower (shiftSeq w) (shiftSeq r) l F
    let H' := cloneGroupBackward H l (clonePhysicalStaticDriver (shiftSeq r) 0)
      (fun j=>w (j+1)/(d:ℝ))
    change logDraw (white (Unit⊕Fin d)) (w 0/(d:ℝ))
      (fun z=>H' ((fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver r 0) 0 z))=_
    have e (z : Unit⊕Fin d→ℝ) :
        (fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver r 0) 0 z =
          (fun _=>x+r 0*z (.inl ())) := by
      funext i
      simp only [Pi.add_apply,cloneWindLinear,Fintype.sum_sum_type,clonePhysicalStaticDriver,
        Fintype.sum_unique,Pi.zero_apply,ite_self,zero_mul,Finset.sum_const_zero,add_zero]
    have ee :
        (fun z=>H' ((fun _ : Fin d=>x)+cloneWindLinear (clonePhysicalStaticDriver r 0) 0 z)) =
          (fun z : Unit⊕Fin d→ℝ=>(d:ℝ)*F' (x+r 0*z (.inl ()))) := by
      funext z
      rw [e]
      exact ih (shiftSeq w) (shiftSeq r) (fun j=>hw (j+1)) (x+r 0*z (.inl ()))
    rw [ee,heat_from_left]
    obtain ⟨_,hF'⟩ := heat_tree_control (w:=shiftSeq w) l (shiftSeq r) hF (fun j=>hw (j+1))
    have hm : Measurable (fun y=>(d:ℝ)*F' y) := measurable_const.mul hF'.1
    have hf : MeasurePreserving (fun z : Unit⊕Fin d→ℝ=>z (.inl ()))
        (white (Unit⊕Fin d)) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Unit⊕Fin d=>gaussianReal 0 1) (.inl ())
    change logDraw (white (Unit⊕Fin d)) (w 0/(d:ℝ))
      (fun z=>(d:ℝ)*F' (x+r 0*z (.inl ())))=(d:ℝ)*massStep (w 0) (r 0) F' x
    have hmf : Measurable (fun y : ℝ=>(d:ℝ)*F' (x+r 0*y)) :=
      hm.comp (measurable_const.add (measurable_const.mul measurable_id))
    rw [clone_logDraw_pushforward hf hmf,draw_heat hm (w 0/(d:ℝ)) (r 0) x]
    exact clone_common_mass_step d (w 0) (r 0) x (Nat.cast_ne_zero.mpr hd.ne') F'

theorem clone_scalar_tower_append (w r : ℕ→ℝ) (a b : ℕ) (F : ℝ→ℝ) :
    heatTower w r (a+b) F =
      heatTower w r a (heatTower (fun j=>w (a+j)) (fun j=>r (a+j)) b F) := by
  induction b generalizing F with
  | zero => rfl
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega]
    change heatTower w r (a+b) (massStep (w (a+b)) (r (a+b)) F) = _
    exact ih _

theorem clone_group_tower_append {V J : Type} [Fintype V] [Fintype J]
    (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (a b : ℕ) (F : (V→ℝ)→ℝ) :
    cloneGroupBackward F (a+b) U w =
      cloneGroupBackward (cloneGroupBackward F b (fun j=>U (a+j)) (fun j=>w (a+j))) a U w := by
  induction a generalizing U w with
  | zero => simp only [zero_add,cloneGroupBackward]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    change cloneGroupLogStep U (w 0)
        (cloneGroupBackward F (a+b) (fun j=>U (j+1)) (shiftSeq w)) =
      cloneGroupLogStep U (w 0)
        (cloneGroupBackward (cloneGroupBackward F b (fun j=>U (a+1+j)) (fun j=>w (a+1+j)))
          a (fun j=>U (j+1)) (shiftSeq w))
    rw [ih]
    have eU : (fun j=>U (a+j+1))=(fun j=>U (a+1+j)) := funext fun j=>by
      rw [show a+j+1=a+1+j by omega]
    have eW : (fun j=>w (a+j+1))=(fun j=>w (a+1+j)) := funext fun j=>by
      rw [show a+j+1=a+1+j by omega]
    dsimp only [shiftSeq]
    rw [eU,eW]

/-- The exact zero-test R102 split-stage value on a common input
bias, with the actual physical one-site terminal law. It is
d times the original scalar heat tower with the supplied physical
mesh weights and Gaussian increments. -/
theorem clone_zero_test_original_split_value {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d) (X : Kern) (T : ℝ)
    (B : (Fin d→History 1)→ℝ)
    (w r : ℕ→ℝ) (hw : ∀ j,0≤w j) (a b : ℕ) (u : ℝ) :
    let F := printedScalarTerminal Γ β X T
    let M := cloneGroupBackward (cloneActualTerminalLog Γ β X T 0 B) b
      (clonePhysicalStaticDriver 0 (fun j=>r (a+j))) (fun j=>w (a+j))
    cloneGroupBackward M a (clonePhysicalStaticDriver r 0) (fun j=>w j/(d:ℝ)) (fun _=>u)
      =(d:ℝ)*heatTower w r (a+b) F u := by
  intro F M
  have hF : controlledLog |F 0| F := by
    refine ⟨(continuous_iff_continuousAt.mpr
      fun y=>(scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,?_⟩
    intro y
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have e : cloneActualTerminalLog Γ β X T 0 B = fun x : Fin d→ℝ=>∑ i,F (x i) :=
    funext (clone_actual_terminal_log_zero hΓ hβ X T B)
  let H := heatTower (fun j=>w (a+j)) (fun j=>r (a+j)) b F
  have hMH (x : ℝ) : M (fun _=>x)=(d:ℝ)*H x := by
    dsimp only [M]
    rw [e,clone_zero_test_private_tower hF _ _ (fun j=>hw (a+j))]
    simp [H,nsmul_eq_mul]
  obtain ⟨D,hH⟩ := heat_tree_control (w:=fun j=>w (a+j)) b (fun j=>r (a+j)) hF (fun j=>hw (a+j))
  rw [clone_zero_test_common_tower hd hH hMH w r hw a u,clone_scalar_tower_append]


end SK
end
end
#print axioms SK.clone_zero_test_private_tower
#print axioms SK.clone_zero_test_common_tower
#print axioms SK.clone_zero_test_original_split_value

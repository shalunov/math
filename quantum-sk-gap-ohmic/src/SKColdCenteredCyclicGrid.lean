module
public import SKColdDistinctCyclicQuadrature

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold

def centeredCycleGrid (q : ℕ) (h : ℝ) (i : Fin (2*q+1)) : ℝ := h*((i.val:ℝ)-q)

theorem centeredCycleGrid_regular (q : ℕ) (h : ℝ) : regular h (centeredCycleGrid q h) := by
  intro i j
  unfold centeredCycleGrid
  ring

theorem centeredCycleGrid_left (q : ℕ) (h : ℝ) :
    centeredCycleGrid q h 0= -(h*(2*(q:ℝ)))/2 := by simp [centeredCycleGrid]; ring

theorem centeredCycleGrid_right (q : ℕ) (h : ℝ) :
    centeredCycleGrid q h (Fin.last (2*q)) = (h*(2*(q:ℝ)))/2 := by
  simp [centeredCycleGrid]; ring

private def cycleWindowEquiv (g : Grid) (m q : ℕ)
    (hL : q≤(g.root m).val) (hR : (g.root m).val+q≤g.edges m) :
    Fin (2*q+1) ≃ {j : SiteAt g m // |site g m j|≤g.step m*q} where
  toFun i := ⟨⟨(g.root m).val-q+i.val,by have h:=i.isLt; omega⟩,by
    change |g.step m*((((g.root m).val-q+i.val:ℕ):ℝ)-(g.root m).val)|≤_
    rw [abs_le,Nat.cast_add,Nat.cast_sub hL]
    have hl : 0≤(i.val:ℝ) := by positivity
    have hi : (i.val:ℝ)≤2*(q:ℝ) := by exact_mod_cast (show i.val≤2*q by have h:=i.isLt; omega)
    constructor
    · nlinarith [mul_nonneg (g.pos m).le hl]
    · nlinarith [mul_nonneg (g.pos m).le (sub_nonneg.mpr hi)]⟩
  invFun j := ⟨j.val.val-((g.root m).val-q),by
    have hp := (abs_le.mp j.property).2
    have hh : g.step m*((j.val.val:ℝ)-(g.root m).val)≤g.step m*(q:ℝ) := hp
    have ha := (mul_le_mul_iff_right₀ (g.pos m)).mp hh
    have hj : j.val.val≤(g.root m).val+q := by
      have ha' : (j.val.val:ℝ)≤(g.root m).val+q := by linarith
      exact_mod_cast ha'
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (g.root m).val-q+i.val-((g.root m).val-q)=i.val
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hp := (abs_le.mp j.property).1
    have hh : g.step m*(-(q:ℝ))≤g.step m*((j.val.val:ℝ)-(g.root m).val) := by
      rw [mul_neg]
      exact hp
    have ha := (mul_le_mul_iff_right₀ (g.pos m)).mp hh
    have hj : (g.root m).val≤q+j.val.val := by
      have ha' : ((g.root m).val:ℝ)≤q+j.val.val := by linarith
      exact_mod_cast ha'
    change (g.root m).val-q+(j.val.val-((g.root m).val-q))=j.val.val
    omega

private theorem cycleWindowEquiv_site (g : Grid) (m q : ℕ)
    (hL : q≤(g.root m).val) (hR : (g.root m).val+q≤g.edges m) (i : Fin (2*q+1)) :
    site g m ((cycleWindowEquiv g m q hL hR) i).val = centeredCycleGrid q (g.step m) i := by
  change g.step m*((((g.root m).val-q+i.val:ℕ):ℝ)-(g.root m).val)=_
  rw [Nat.cast_add,Nat.cast_sub hL]
  unfold centeredCycleGrid
  ring

/-- Exact closed centered ordinary-time quadrature on its literal
inclusive physical grid. Neither opposite endpoint is counted twice
in the distinct cyclic comparison using this identity. -/
theorem closed_circle_quad_eq (g : Grid) (m q : ℕ)
    (hL : q≤(g.root m).val) (hR : (g.root m).val+q≤g.edges m)
    (f : ℝ→ℝ) :
    quadP g m (g.step m*q) f=g.step m*∑ i : Fin (2*q+1), f (centeredCycleGrid q (g.step m) i) := by
  unfold quadP
  congr 1
  let E := cycleWindowEquiv g m q hL hR
  let p (j : SiteAt g m) := |site g m j|≤g.step m*q
  let F (j : SiteAt g m) := meshFn (g.step m*q) f (site g m j)
  change (∑ j,F j)=_
  have hz : (∑ j : {j : SiteAt g m // ¬p j},F j.val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg j.property
  rw [←Fintype.sum_subtype_add_sum_subtype p F,hz,add_zero]
  exact Fintype.sum_equiv E.symm _ _ (fun j=>by
    have he := cycleWindowEquiv_site g m q hL hR (E.symm j)
    rw [show cycleWindowEquiv g m q hL hR (E.symm j)=j from E.apply_symm_apply j] at he
    rw [← he]
    exact if_pos j.property)

/-- Same exact finite inclusive circle action and actual nested
free-box quadrature; transpose of the finite double sum accounts
for the original orientation of `internalP`. -/
theorem inclusive_cyclic_action_eq (g : Grid) (m q : ℕ)
    (hL : q≤(g.root m).val) (hR : (g.root m).val+q≤g.edges m) (P : ℝ→ℝ) (y : PathP) :
    freeMeshAction g m (g.step m*q) P y =
      inclusiveCyclicAction (g.step m) P (centeredCycleGrid q (g.step m)) y := by
  let h := g.step m
  let x := centeredCycleGrid q h
  unfold freeMeshAction
  rw [closed_circle_quad_eq g m q hL hR]
  simp_rw [closed_circle_quad_eq g m q hL hR]
  unfold inclusiveCyclicAction
  simp_rw [←Finset.mul_sum]
  have hK : (∑ i : Fin (2*q+1),∑ j : Fin (2*q+1),internalP P y (x i) (x j))=
      ∑ i : Fin (2*q+1),∑ j : Fin (2*q+1),P (x j-x i)*(signP y (x i)*signP y (x j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold internalP
    ring
  change h*(h*(∑ i : Fin (2*q+1),∑ j : Fin (2*q+1),internalP P y (x i) (x j)))/2=_
  rw [hK]
  ring

end SKCold
end

#print axioms SKCold.closed_circle_quad_eq
#print axioms SKCold.inclusive_cyclic_action_eq

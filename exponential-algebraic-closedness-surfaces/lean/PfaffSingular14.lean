module
public import PfaffGraphRegular14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {I : Type} {d n:ℕ}
def newPar (p:ParamPoly I n) : ParamPoly (I⊕Fin d) n := MvPolynomial.map (rename Sum.inl).toRingHom p
theorem new_at (p:ParamPoly I n) (q:I→ℝ) (l:Space d) : specialise (Sum.elim q l) (newPar p) = specialise q p := by
  unfold specialise newPar;rw [MvPolynomial.map_map];congr 1;ext s <;> simp
theorem up_at (p:ParamPoly I d) (q:I→ℝ) : specialise q (up p)=up (specialise q p) := map_rename _ _ _
theorem move_den (e:Bool) {R S : Type} [CommRing R] [CommRing S] (k:R→+*S) (v:R) : k (den e v)=den e (k v) := by cases e <;> simp [den]
theorem move_num (e:Bool) {R S : Type} [CommRing R] [CommRing S] (k:R→+*S) (v:R) : k (num e v)=num e (k v) := by cases e <;> simp [num]
theorem D_at (e f:Bool) (a b:ParamPoly I d) (q:I→ℝ) : specialise q (D e f a b)=D e f (specialise q a) (specialise q b) := by
  simp [D,move_den,up_at]
theorem jet_at (e f:Bool) (a b:ParamPoly I d) (H:ParamPoly I (d+2)) (i:Fin d) (q:I→ℝ) :
    specialise q (jet e f a b H i)=jet e f (specialise q a) (specialise q b) (specialise q H) i := by
  simp only [jet,D,up,specialise,map_add,map_mul,move_num,move_den,map_rename,map_X,pderiv_map]
def rowP (e f:Bool) (a b:ParamPoly I d) (H:ParamPoly I (d+2)) (i:Fin d) :=
  newPar (jet e f a b H i) - C (X (.inr i))*newPar (D e f a b)
theorem row_at (e f:Bool) (a b:ParamPoly I d) (H:ParamPoly I (d+2)) (q:I→ℝ) (l:Space d) (i) :
    specialise (Sum.elim q l) (rowP e f a b H i)=jet e f (specialise q a) (specialise q b) (specialise q H) i -
    C (l i)*D e f (specialise q a) (specialise q b) := by
  simp only [rowP,map_sub,map_mul,new_at,jet_at,D_at]
  simp [specialise]
theorem grad_diff (e f:Bool) (a b:Poly d) (H:Poly (d+2)) : Differentiable ℝ (grad (energy e f a b H)) := by
  apply differentiable_pi.mpr;intro i
  have nz (x:Space d) : energy e f a b (D e f a b) x≠0 := by
    unfold energy;rw [eval_D];exact mul_ne_zero (den_ne _ _) (den_ne _ _)
  have eq : (fun x=>grad (energy e f a b H) x i)=(fun x=>energy e f a b (jet e f a b H i) x / energy e f a b (D e f a b) x) := by
    funext x;apply (eq_div_iff (nz x)).mpr;rw [mul_comm];exact (gradient ..).symm
  rw [eq]
  exact ((energy_sm e f a b (jet e f a b H i) 1).div (energy_sm e f a b (D e f a b) 1) nz).differentiable (by simp)
/-- The actual gradient graph, including all real tilt parameters uniformly. -/
theorem grad_count [Fintype I] (e f:Bool) (a b:ParamPoly I d) (H:ParamPoly I (d+2)) :
    ∃K,∀q,let E:=energy e f (specialise q a) (specialise q b) (specialise q H)
          ∀l,Size (fun x=>grad E x=l ∧ (fderiv ℝ (grad E) x).det≠0) K := by
  let U : ParamPoly (I⊕Fin d) (d+2) := newPar (up a)
  let V : ParamPoly (I⊕Fin d) (d+2) := newPar (up b)
  let Q := rowP e f a b H
  let j1 : Fin (d+2) := (0:Fin (d+1)).succ
  obtain ⟨K,cap⟩ := two_leaf_transverse f e V (X j1) U (X 0) Q
  refine ⟨K,fun q=>?_⟩
  let A:=specialise q a
  let B:=specialise q b
  let W:=specialise q H
  let g:=graph e f A B
  let E:=energy e f A B W
  let w:=energy e f A B (D e f A B)
  have wn (x:Space d) : w x≠0 := by
    change eval (graph e f A B x) _≠0;rw [eval_D];exact mul_ne_zero (den_ne _ _) (den_ne _ _)
  change ∀l : Space d, Size (fun x=>grad E x=l ∧ (fderiv ℝ (grad E) x).det≠0) K
  intro l s hs
  let t:=Sum.elim q l
  let rows := fun i=>specialise t (Q i)
  have sub (x:Space d) (i:Fin d) : eval (g x) (rows i)=w x*(grad E x i-l i) := by
    change eval (g x) (specialise (Sum.elim q l) (rowP e f a b H i))=_
    rw [row_at,map_sub,map_mul,eval_C]
    change eval (graph e f A B x) (jet e f A B W i)-l i*w x=_
    rw [gradient];change w x*grad E x i-l i*w x=w x*(grad E x i-l i);ring
  have det : specialise t (contact (system f e V (X j1) U (X 0) Q)) = jacobian (eqRows e f A B rows) := by
    rw [contact_at];apply congrArg jacobian
    funext i;cases i using Fin.cases with
    | zero=>change Constraint.leaf e (specialise t (newPar (up a))) (specialise t (X 0))=Constraint.leaf e (up A) (X 0)
            rw [show t=Sum.elim q l from rfl,new_at,up_at];simp [specialise];rfl
    | succ i=>cases i using Fin.cases with
      | zero=>change Constraint.leaf f (specialise t (newPar (up b))) (specialise t (X j1))=Constraint.leaf f (up B) (X j1)
              rw [show t=Sum.elim q l from rfl,new_at,up_at];simp [specialise];rfl
      | succ i=>rfl
  have bound := cap t (s.image g) (by
    intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;obtain ⟨hit,reg⟩:=hs x hx
    refine ⟨fun i=>?_,?_,?_,?_⟩
    · change eval (g x) (rows i)=0;rw [sub,hit,sub_self,mul_zero]
    · change eval (g x) (specialise t (X j1))=value f (eval (g x) (specialise t (newPar (up b))))
      rw [show t=Sum.elim q l from rfl,new_at,up_at];rw [eval_up];change eval _ (specialise _ (X j1))=value f (eval x B);simp only [specialise,map_X,eval_X];rfl
    · change eval (g x) (specialise t (X 0))=value e (eval (g x) (specialise t (newPar (up a))))
      rw [show t=Sum.elim q l from rfl,new_at,up_at];rw [eval_up];change eval _ (specialise _ (X 0))=value e (eval x A);simp only [specialise,map_X,eval_X];rfl
    · change eval (g x) (specialise t (contact _))≠0;rw [det]
      exact lift_regular e f A B rows (grad E) (grad_diff e f A B W) w ((energy_sm _ _ _ _ _ 1).differentiable (by simp)) l x (wn x) hit reg sub)
  have inj : Function.Injective g := fun x y h=>congrArg base h
  simpa only [Finset.card_image_of_injective _ inj] using bound
/-- Counts every isolated strict local minimum, including arbitrarily
degenerate ones, of any polynomial evaluated on two primitive graphs. Uniform
in all coefficients and the entire Euclidean domain. -/
theorem minima [Fintype I] (e f:Bool) (a b:ParamPoly I d) (H:ParamPoly I (d+2)) :
    ∃K,∀q,let E:=energy e f (specialise q a) (specialise q b) (specialise q H)
          Size (fun x=>∀ᶠ z in 𝓝 x,z≠x→E x<E z) K := by
  obtain ⟨K,h⟩ := grad_count e f a b H
  exact ⟨K,fun q=>minima_of_regular _ ((energy_sm _ _ _ _ _ 1).differentiable (by simp))
    (grad_diff e f _ _ _) (h q)⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end

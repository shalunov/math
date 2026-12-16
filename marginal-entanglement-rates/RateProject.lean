module

public import RatePartial
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Product tests are conjunctions of commuting factor tests. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {X : Type} [Fintype X] [DecidableEq X]

structure Projection (P : Op X) : Prop where
  self : Pᴴ = P
  square : P*P=P

lemma Projection.positive {P : Op X} (h : Projection P) : 0 ≤ P := by
  have hh := (posSemidef_conjTranspose_mul_self P).nonneg
  rwa [h.self,h.square] at hh

lemma Projection.bound {P : Op X} (h : Projection P) : P ≤ 1 :=
  projector_subunit h.self h.square

lemma Projection.compl {P : Op X} (h : Projection P) : Projection (1-P) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,h.self]
  · rw [sub_mul,one_mul,mul_sub,mul_one,h.square,sub_self,sub_zero]

lemma Projection.product {P Q : Op X} (hp : Projection P) (hq : Projection Q)
    (hc : P*Q=Q*P) : Projection (P*Q) := by
  constructor
  · rw [conjTranspose_mul,hp.self,hq.self,hc]
  · rw [mul_assoc,← mul_assoc Q P,← hc,mul_assoc P Q Q,hq.square,← mul_assoc,hp.square]

lemma Projection.dom {P Q : Op X} (hp : Projection P) (hq : Projection Q)
    (he : P*Q=Q) : Q ≤ P := by
  have h' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hp.self,hq.self] at h'
  have pos := (hp.product hq.compl (by rw [mul_sub,sub_mul,mul_one,one_mul,he,h'])).positive
  rw [mul_sub,mul_one,he] at pos
  exact sub_nonneg.mp pos

lemma Projection.union {P Q : Op X} (hp : Projection P) (hq : Projection Q)
    (hc : P*Q=Q*P) : 1-P*Q ≤ (1-P)+(1-Q) := by
  have pos := (hp.compl.product hq.compl (by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hc];abel)).positive
  apply sub_nonneg.mp
  convert pos using 1
  simp only [sub_mul,mul_sub,one_mul,mul_one];abel

lemma project_one : Projection (1:Op X) := ⟨conjTranspose_one,one_mul _⟩
lemma project_pure {v : X → ℂ} (hv : UnitVec v) : Projection (pure v) :=
  ⟨pure_herm _,pure_square hv⟩

lemma project_tensor (P : ∀ i, Op (D i)) (hp : ∀ i, Projection (P i)) :
    Projection (tensor P) := by
  constructor
  · rw [tensor_star]
    exact congrArg tensor (funext fun i => (hp i).self)
  · rw [tensor_mul]
    exact congrArg tensor (funext fun i => (hp i).square)

lemma project_act (i : L) {P : Op (D i)} (hp : Projection P) :
    Projection (act (D:=D) i P) := by
  apply project_tensor
  intro j
  by_cases h : j=i
  · subst j;rw [local_same];exact hp
  rw [local_other _ _ h];exact project_one

lemma tensor_dom (P : ∀ i, Op (D i)) (hp : ∀ i, Projection (P i)) (i : L) :
    tensor P ≤ act i (P i) := by
  refine (project_act _ (hp i)).dom (project_tensor P hp) ?_
  rw [act,tensor_mul]
  apply congrArg tensor
  funext j
  by_cases h : j=i
  · subst j;rw [local_same,(hp i).square]
  rw [local_other _ _ h,one_mul]

def someTest (P : ∀ i, Op (D i)) (S : Finset L) :=
  tensor (fun i => if i ∈ S then P i else 1)

lemma union_le (P : ∀ i, Op (D i)) (hp : ∀ i, Projection (P i)) (S : Finset L) :
    (1:Op (Product D)) - someTest P S ≤ ∑ i ∈ S, (1-act (D:=D) i (P i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [someTest,notMem_empty,ite_false,tensor_one,sub_self,sum_empty,le_refl]
  | @insert i S h ih =>
    have hh : Projection (someTest P S) := by
      apply project_tensor;intro j
      split
      · exact hp j
      · exact project_one
    have hl : act i (P i) * someTest P S = someTest P (insert i S) := by
      rw [act,someTest,someTest,tensor_mul]
      apply congrArg tensor
      funext j
      by_cases he : j=i
      · subst j;simp [h]
      simp [he,local_other _ _ he]
    have hc : act i (P i) * someTest P S = someTest P S * act i (P i) := by
      rw [act,someTest,tensor_mul,tensor_mul]
      apply congrArg tensor
      funext j
      by_cases he : j=i
      · subst j;simp [h]
      simp [local_other _ _ he]
    rw [← hl,sum_insert h]
    exact ((project_act _ (hp i)).union hh hc).trans (add_le_add_right ih _)

lemma tensor_union (P : ∀ i, Op (D i)) (hp : ∀ i, Projection (P i)) {ρ : Op (Product D)}
    (hs : State ρ) :
    1-prob ρ (tensor P) ≤ ∑ i, (1-prob (marginal i ρ) (P i)) := by
  have h := prob_mono hs.1 (union_le P hp univ)
  have e : someTest P univ = tensor P := by simp [someTest]
  rw [e,complement hs] at h
  refine h.trans_eq ?_
  simp_rw [← marginal_prob,← complement hs]
  simp only [prob,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

#print axioms tensor_dom
#print axioms tensor_union
end Marginal.Seed
end

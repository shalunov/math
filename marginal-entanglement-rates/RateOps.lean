module

public import RatePartial

@[expose] public section

/-! Product of finite Kraus families on the actual, possibly correlated
input state. Marginal test probabilities are unchanged by arbitrary
other factors' trace-preserving operations. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X : Type} [Fintype X] [DecidableEq X]

structure Ops (X : Type) [Fintype X] [DecidableEq X] where
  Index : Type
  [fin : Fintype Index]
  K : Index → Op X
  full : ∑ i, (K i)ᴴ * K i = 1

attribute [instance] Ops.fin

def Ops.run (F : Ops X) (ρ : Op X) := ∑ i, substate (F.K i) ρ
def Ops.pull (F : Ops X) (M : Op X) := ∑ i, (F.K i)ᴴ * M * F.K i

lemma Ops.pull_one (F : Ops X) : F.pull 1 = 1 := by simp only [pull,mul_one,F.full]

lemma Ops.prob_pull (F : Ops X) (ρ E : Op X) : prob (F.run ρ) E = prob ρ (F.pull E) := by
  have he (i : F.Index) := mass_relation (F.K i) ρ E
  simp only [run,pull,prob,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => he i

lemma Ops.run_state (F : Ops X) {ρ : Op X} (h : State ρ) : State (F.run ρ) := by
  refine ⟨sum_nonneg fun _ _ => substate_nonneg h _,?_⟩
  rw [prob_pull,pull_one];exact h.2

variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def togetherK (F : ∀ i, Ops (D i)) (o : ∀ i,(F i).Index) :=
  tensor (fun i => (F i).K (o i))

lemma sum_togetherK (F : ∀ i, Ops (D i)) (E : ∀ i, Op (D i)) :
    (∑ o, (togetherK F o)ᴴ * tensor E * togetherK F o) =
    tensor (fun i => (F i).pull (E i)) := by
  simp only [togetherK,tensor_star,tensor_mul]
  ext a b
  simp only [tensor,Ops.pull,of_apply,Matrix.sum_apply]
  rw [Fintype.prod_sum]

def parallel (F : ∀ i, Ops (D i)) : Ops (Product D) where
  Index := ∀ i,(F i).Index
  fin := inferInstance
  K := togetherK F
  full := by
    have h := sum_togetherK F (fun i => 1)
    simp only [tensor_one,mul_one,Ops.pull_one] at h
    exact h

lemma parallel_pull (F : ∀ i, Ops (D i)) (c : L) (E : Op (D c)) :
    (parallel F).pull (act c E) = act (D:=D) c ((F c).pull E) := by
  unfold act
  rw [show (parallel F).pull (tensor (scopedOp (D:=D) c E)) =
    tensor (fun i => (F i).pull (scopedOp (D:=D) c E i)) from sum_togetherK F _]
  apply congrArg tensor
  funext i
  by_cases hi : i=c
  · subst i;simp
  rw [local_other _ _ hi,local_other _ _ hi,Ops.pull_one]

lemma non_signalling (F : ∀ i, Ops (D i)) (c : L) (E : Op (D c)) (ρ : Op (Product D)) :
    prob (marginal c ((parallel F).run ρ)) E = prob ((F c).run (marginal c ρ)) E := by
  rw [← marginal_prob,Ops.prob_pull,parallel_pull,marginal_prob,Ops.prob_pull]

#print axioms non_signalling
end Marginal.Seed
end

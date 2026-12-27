import DDLimit
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable {X : Type} [TopologicalSpace X] {ι : Sort*}

theorem all_closed {p : X → ι → Prop} (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem some_closed [Finite ι] {p : X → ι → Prop} (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∃ i, p x i} := by
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite h

theorem bounded_closed {p : X → ℤ → Prop} {L : ℤ}
    (b : ∀ x i, p x i → i ∈ Finset.Icc L (0:ℤ)) (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∃ i, p x i} := by
  have he : {x | ∃ i, p x i} = ⋃ i ∈ Finset.Icc L (0:ℤ), {x | p x i} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,b x i hi,hi⟩,fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩
  rw [he]
  exact isClosed_biUnion_finset fun i _ => h i

theorem and_closed {p q : X → Prop} (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

theorem fixed_closed (p : Prop) : IsClosed {_x : X | p} := by
  by_cases h : p <;> simp [h]

theorem occurs_closed (a : ℤ) (w : List Letter) : IsClosed {x | occurs x a w} := by
  refine all_closed fun i => all_closed fun hi => ?_
  simp only [List.getElem?_eq_getElem hi,Option.some.injEq]
  exact isClosed_eq continuous_const (continuous_apply _)

theorem centered_closed (w : List Letter) (Q : ℕ) : IsClosed {x | centered x w Q} := by
  refine bounded_closed (L:=-(Q:ℤ)) (fun x i hi => ?_) fun i => ?_
  · rw [Finset.mem_Icc]
    obtain ⟨h,k,_⟩ := hi
    omega
  exact and_closed (fixed_closed _) (and_closed (fixed_closed _)
    (and_closed (occurs_closed _ _) (and_closed (occurs_closed _ _) (occurs_closed _ _))))

variable (T : Trees) (e : Tolerances) {n : ℕ}

theorem near_closed (j : Row T (n+1)) (c : Fin (number T e n)) :
    IsClosed {x | nearOrigin T e x j c} := by
  refine bounded_closed (L:= -(ticksAt T e n * (widthAt T e n:ℤ))) (fun x u hu => ?_)
    fun i => and_closed (fixed_closed _) (all_closed fun k => occurs_closed _ _)
  obtain ⟨⟨ha,hb⟩,_⟩ := hu
  have hp : 0 ≤ (guardTicks T e n+2:ℤ)*widthAt T e n := by positivity
  rw [Finset.mem_Icc]
  omega

def zeroRows (n : ℕ) : Row T n := (code T n).symm (fun _ => 0)

end ToralAbC.Nested.Descent.Shift.Paired

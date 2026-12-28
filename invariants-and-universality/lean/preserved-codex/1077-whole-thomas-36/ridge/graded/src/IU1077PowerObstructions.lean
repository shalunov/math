import IU1077PowerDisk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

def mixed_sphere : Prop :=
  ∃ u : Disk P.Label, u ≠ [] ∧ P.Beyond u ∧ boundary P.relator u = 1 ∧
    counts u ≠ 0 ∧ ¬GradedPair P.relator P.rank u

def mixed_disk : Prop :=
  ∃ (k : ℕ) (d : Disk P.Label), 0 < k ∧ P.Beyond d ∧
    boundary P.relator d = spell (repeatWord (tape (20*k+1)) P.p.val) ∧
    (∀ j ∈ complexity P.rank d, j ≤ k) ∧
    ∀ (n : ℕ) (A : Word), 0 < A.length → A.length ≤ k →
      ¬ List.IsInfix (repeatWord A 20) (repeatWord (tape (20*k+1)) n)

theorem sphere_more (hp : Odd P.p.val) (h : P.sphere_failure) : P.mixed_sphere := by
  obtain ⟨u,ne,cl,nz,fail⟩ := h
  refine ⟨u,ne,?_,cl,nz,fail⟩
  by_contra no
  exact fail (P.pure_one_sphere hp
    (fun c hc => Classical.byContradiction (fun n => no ⟨c,hc,n⟩)) ne cl)

theorem graded_remainder (hd : 3 ≤ P.d) (hg : 2 ≤ P.gaps)
    (hp : P.gaps < P.p.val) (hl : 39 ≤ P.p.val) :
    P.mixed_sphere ∨ P.mixed_disk ∨ P.long_pair ∨
      (Monster P.GroupAtInfinity P.p ∧
        Nonempty (Cover.Multiplier P.GroupAtInfinity ≃* FreeCentre)) := by
  rcases P.graded_fork hd hg hp with a|b|k
  · exact Or.inl (P.sphere_more (P.p.property.odd_of_ne_two (by omega)) a)
  · obtain ⟨n,d,hn,t,e,g⟩ := P.disk_more hl b
    exact Or.inr (.inl ⟨n,d,hn,t,e,g,no_periodic_infix n⟩)
  exact Or.inr (.inr k)

end
end IU1077.Graded.Parameters

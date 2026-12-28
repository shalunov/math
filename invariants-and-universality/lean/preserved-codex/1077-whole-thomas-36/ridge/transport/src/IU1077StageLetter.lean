import IU1077MixedMetric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open Spin
include h
/-- One prescribed equation, with all the conditions for repeating either
type of filling on the output group. -/
theorem stage_letter {H : Subgroup Seed} (inf : Infinite (H.map L.π))
    (nc : ¬ IsCyclic (H.map L.π)) (s : Letter) (R : ℕ) :
    ∃ y ∈ H, let M := identify L s y
      M.π s.val = M.π y ∧ keeps L M (seedWords.ball R) ∧ Eligible M ∧
      PrimeTorsion M ∧ Kazhdan M.Q := by
  obtain ⟨a,_,b,_,_,nb,_⟩ := subgroup_axes h inf nc
  obtain ⟨r,lr,sub⟩ := seedWords.finite_request
    ((Set.finite_singleton (a*b)).insert (b*a)) R
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨B,cap⟩ := (metric L).bounded_torsion hh
  let m := 50000*(B+r+r+1)
  obtain ⟨y,t,hy,eq,⟨A⟩⟩ := forcing_word h inf nc s hh (show 3 ≤ m by unfold m; omega)
  refine ⟨y,hy,letter_identified s y,?_⟩
  rw [eq]
  let M := L.add {t}
  let f := L.next ({t} : Set L.Q)
  have he : f.ker = normalClosure ({t} : Set L.Q) := L.next_ker _
  have hf : Surjective f := L.next_onto _
  have l : 50000*(B+1) ≤ m := by unfold m; omega
  have k := keeps_marked A hh (show 50000*(r+r+1) ≤ m by unfold m; omega)
  have ne : ¬ Commute (M.π b) (M.π a) := by
    intro z
    have e := k (b*a) (sub (by simp)) (a*b) (sub (by simp)) (by rw [map_mul,map_mul]; exact z)
    rw [map_mul,map_mul] at e
    exact nb e
  have nv := A.survives hh l f he
  have hp : PrimeTorsion M := inherits_prime h A hh l f hf he cap
  have four := A.metric_four hh l f he (projected_next L {t})
  have ic : icc M.Q := nonabelian_classes four hp nv ne
  have i : Infinite M.Q := Infinite.of_injective (fun n : ℕ => f (A.f 1)^n)
    (injective_pow_iff_not_isOfFinOrder.mpr nv)
  exact ⟨fun _ hx _ hy => k _ (seedWords.mono lr hx) _ (seedWords.mono lr hy),
    ⟨i,ic,⟨_,four⟩,mixed_finite hp,
      fun x nx fx => ⟨(hp x nx fx).odd,fun _ c => mixed_commute hp nx fx c⟩⟩,hp,stage_property _⟩

end
end IU1077.Cap.Filling

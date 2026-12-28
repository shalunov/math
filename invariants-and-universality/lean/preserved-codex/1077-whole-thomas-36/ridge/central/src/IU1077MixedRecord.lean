import IU1077MixedRotation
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
variable (D : Ledger L)
include h
/-- The coset may be arbitrary, and the lift may carry any chosen central value. -/
theorem mixed_record {H : Subgroup Seed} (inf : Infinite (H.map L.π))
    (nc : ¬ IsCyclic (H.map L.π)) (s : Seed) (z : FreeCentre) (R : ℕ) :
    ∃ M : Stage, ∃ C : Ledger M, D.K ≤ C.K ∧ Eligible M ∧ keeps L M (seedWords.ball R) ∧
      ∃ y ∈ H, (y*s,z) ∈ C.K := by
  obtain ⟨a,_,b,_,_,nb,_⟩ := subgroup_axes h inf nc
  obtain ⟨r,lr,sub⟩ := seedWords.finite_request
    ((Set.finite_singleton (a*b)).insert (b*a)) R
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨B,cap⟩ := (metric L).bounded_torsion hh
  let m := 50000*(B+r+r+1)

  obtain ⟨t,⟨y,hy,ey⟩,⟨A⟩⟩ := marked_coset h inf nc (L.π s) hh (show 3 ≤ m by unfold m; omega)
  have e : L.π (y*s) = t := by rw [map_mul,ey,inv_mul_cancel_right]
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

  obtain ⟨rot⟩ := word_rotation A hh l
  have next : ∃ C : Ledger M, D.K ≤ C.K ∧ (y*s,z) ∈ C.K := by
    unfold M
    have q := extend_record D (y*s) z rot (e.trans (pow_one _).symm)
    rwa [e] at q
  obtain ⟨C,p,v⟩ := next
  exact ⟨M,C,p,⟨i,ic,⟨_,four⟩,mixed_finite hp,
    fun x nx fx => ⟨(hp x nx fx).odd,fun _ c => mixed_commute hp nx fx c⟩⟩,
    fun _ hx _ hy => k _ (seedWords.mono lr hx) _ (seedWords.mono lr hy),y,hy,v⟩

end
end IU1077.Cap.Filling

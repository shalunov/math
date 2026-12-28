import IU1077NormalForcing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem wrapped_image (L : Stage) (x : Seed) :
    (wrapped L x).map L.π = normalClosure {L.π x} :=
  by
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    intro k
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L.N g
    exact ⟨x,k,rfl⟩

theorem normally_generates (x : Seed) (a : Letter → wrapped L x) :
    let M := force L (wrapped L x) a
    normalClosure ({M.π x} : Set M.Q) = ⊤ := by
  let H := wrapped L x
  let f := L.next (L.forceWords seedWords H a)
  let M := force L H a
  have k : (H.map L.π).map f = ⊤ := by
    rw [Subgroup.map_map]
    exact L.force_image seedWords H a
  rw [wrapped_image,Subgroup.map_normalClosure _ _ (L.next_onto _),image_singleton] at k
  exact k

theorem finite_reached {H : Subgroup Seed} (r : Reached L)
    (a : Letter → H) (nc : ¬ IsCyclic (H.map L.π)) (inf : Infinite (H.map L.π))
    (m : Eligible (force L H a)) : Reached (force L H a) := by
  obtain ⟨x,hx,y,hy,_,n,_⟩ := subgroup_axes r.ready inf nc
  let : Finite Letter := seedWords.finite.to_subtype
  let F : Set Seed := insert x (insert y (Set.range fun j => (a j).val))
  let T := Subgroup.closure F
  have fg : T.FG := (Subgroup.fg_iff _).mpr ⟨F,rfl,((Set.finite_range _).insert _).insert _⟩
  have nx : x ∈ T := subset_closure (Set.mem_insert _ _)
  have ny : y ∈ T := subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have ne : ¬ elementary L T := mt (cyclic_iff r T).mp (inf_image x y nx ny n r.ready).2
  let b : Letter → T := fun i => ⟨(a i).val,subset_closure
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self _)))⟩
  exact Reached.even (a := b) r fg ne m

end
end IU1077.Cap.Filling

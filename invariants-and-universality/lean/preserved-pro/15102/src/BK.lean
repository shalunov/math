import BSystem

namespace Blocks.System
universe u
open scoped Classical
variable {k D B L I : Type u} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
  {P : I → Sheet k D B L} (A : System P lie T n)

noncomputable def K : Submodule k A.E.V where
  carrier := {x | ∀ i s, (P i).base (A.p i (retain A.gen A.del s x)) = 0}
  zero_mem' := fun i s => by simp
  add_mem' := fun {x y} hx hy i s => by simp only [map_add,hx i s,hy i s,zero_add]
  smul_mem' := fun a x hx i s => by simp only [map_smul,hx i s,smul_zero]

theorem invariant (s : Set B) (x : A.E.V) (hx : x ∈ A.K) :
    retain A.gen A.del s x ∈ A.K := by
  intro i t
  rw [retain_inter]
  exact hx i (t ∩ s)

theorem ann : Ann A.E.op A.K := by
  intro x hx y
  constructor <;> apply A.sep <;> intro i s <;>
    obtain ⟨Q,π,_,_,ha,_,_,eq⟩ := (A.good i).2.2.2 <;>
    rw [retain_mul,A.mul,map_zero,map_zero]
  · exact (ha _ ((eq _).mp (hx i s)) _).1
  · exact (ha _ ((eq _).mp (hx i s)) _).2

theorem top (v : Fin (n+1) → A.E.V) : word A.E.op n v ∈ A.K := by
  intro i s
  obtain ⟨Q,π,_,hom,_,nil,_,eq⟩ := (A.good i).2.2.2
  rw [eq, map_word _ (retain_mul A.gen A.del s), map_word _ (A.mul i), map_word _ hom,nil]

theorem base_cut (i : I) (s : Set B) (x : A.E.V) (hx : A.p i x = 0) :
    (P i).base (A.p i (retain A.gen A.del s x)) = 0 := by
  obtain ⟨Q,π,onto,hom,_,_,del,eq⟩ := (A.good i).2.2.2
  have gen := generates_image (A.good i).2.1 π hom onto
  have cut (z) : π (A.p i (retain A.gen A.del s z)) = retain gen del s (π (A.p i z)) := by
    refine A.gen (fun y => π (A.p i (retain A.gen A.del s y)) =
      retain gen del s (π (A.p i y))) (by simp) ?_ ?_ ?_ ?_ z
    · intro j
      by_cases h : j.1 ∈ s
      · rw [retain_keep A.gen A.del s j h,A.seed]
        exact (retain_keep gen del s j h).symm
      · rw [retain_kill A.gen A.del s j h,map_zero,map_zero,A.seed]
        exact (retain_kill gen del s j h).symm
    · intro u v hu hv
      simp only [map_add,hu,hv]
    · intro a u hu
      simp only [map_smul,hu]
    · intro u v hu hv
      simp only [retain_mul,A.mul,hom,hu,hv]
  rw [eq,cut,hx,map_zero,map_zero]

end Blocks.System

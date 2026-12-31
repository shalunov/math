import MartinLR.Marks

/-! Reduction to a cofinal family of captured marks or to the lower-return
problem for streams. No effective or set-theoretic choice of a stream is made. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump cofinal_cone dichotomy)
open FirstJump.Minima.Internal (random_not_le)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {x r A B : Real M} {F : Real M → M.obj}
  {H R : Real M → Real M → Prop}
set_option maxHeartbeats 1800000

theorem strict_of_streams (ad : AD M) (f : DegreeMap F)
    (a : OnCone (Above F)) (p : Cofinal (RandomBelow F)) : OnCone (Raises F) := by
  rcases dichotomy ad f a with i|g
  · obtain ⟨b,t⟩ := i
    obtain ⟨x,l,y,d,e,h,z⟩ := p b
    exact (random_not_le z (h.trans ((degree_eq _ _).mp (e.symm.trans (t x l))).1)).elim
  exact g

theorem strict_of_ranks (ad : AD M) (f : DegreeMap F)
    (a : OnCone (Above F)) (p : Cofinal (RankedAt R F)) : OnCone (Raises F) := by
  apply strict_of_streams ad f a
  apply often_map p
  rintro x ⟨A,r,e,d,h,_⟩
  exact ⟨A,r,e,d,h⟩

theorem ranks_jump_random (a : OnCone (Above F)) (p : OnCone (Preserves F))
    (s : Cofinal (RankedAt R F)) :
    Cofinal (fun x => ∃ A r, F x = degree A ∧ TLe x A ∧ TLe r A ∧ MartinLof x r ∧
      MartinLof (jump x) r ∧ R x r) := by
  apply often_map (cofinal_cone s (onCone_inter a p))
  rintro x ⟨⟨A,r,e,d,h,k⟩,l,t⟩
  have u := above_rep l e
  exact ⟨A,r,e,u,d,h,t.jump_random e u d h,k⟩

/-- A witness on the stream side. The LR lower argument is exactly x ⊕ r.
The two inequalities about B are consequences, never upper-bound assumptions. -/
def StreamAt (H : Real M → Real M → Prop) (F : Real M → M.obj) (x : Real M) :=
  ∃ A B r, F x = degree A ∧ TLe x A ∧ TLe r A ∧ MartinLof x r ∧
    MartinLof (jump x) r ∧ H x B ∧ LR A B ∧ LR (join x r) B ∧
    ¬MartinLof B r ∧ ¬LR B (jump x)

theorem stream_case (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (p : OnCone (Preserves F)) (b : Cofinal (BoundedAt H F)) :
    Cofinal (StreamAt H F) := by
  apply often_map (cofinal_cone b (onCone_inter p (streams ad dc f g)))
  rintro x ⟨⟨A,B,e,h,v⟩,t,s⟩
  obtain ⟨l,r,d,z,w,u⟩ := s A e
  have j := w t
  have n : ¬MartinLof B r := fun q => random_not_le (v r q) d
  exact ⟨A,B,r,e,l,d,z,j,h,v,u B v,n,fun a => n (a r j)⟩

/-- This is the dichotomy before the finite-projection and weighted-order
arguments. The upper predicate is arbitrary here, even if not definable. -/
theorem reduction (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt H F)) (n : ¬OnCone (AboveJump F)) :
    OnCone (fun x => ¬AboveJump F x) ∧
      (Cofinal (CaptureAt H F) ∨ OnCone (Preserves F) ∧ Cofinal (StreamAt H F)) := by
  refine ⟨jump_failure ad f n,?_⟩
  rcases capture_or_preserve ad f (strict_above g) n b with c|t
  · exact Or.inl c
  have p : OnCone (Preserves F) := cone_map t fun _ v => v.fixed
  exact Or.inr ⟨p,stream_case ad dc f g p b⟩

theorem stream_ranks {x : Real M} (s : StreamAt H F x)
    (ranks : ∀ r B : Real M, MartinLof x r → H x B → LR (join x r) B → R x r) :
    RankedAt R F x := by
  obtain ⟨A,B,r,e,_,d,h,_,v,_,u,_⟩ := s
  exact ⟨A,r,e,d,h,ranks r B h v u⟩

/-- A fixed-level LR comparison at the jump already excludes preservation
on a cone. This uses only the stream and the actual fixed minimum. -/
theorem excludes_preservation (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (p : OnCone (Preserves F)) :
    OnCone (fun x => ∀ A, F x = degree A → ¬LR A (jump x)) := by
  apply cone_map (onCone_inter p (streams ad dc f g))
  rintro x ⟨w,t⟩ A e v
  obtain ⟨_,r,d,_,j,_⟩ := t A e
  exact random_not_le (v _ (j w)) d

end MartinLR

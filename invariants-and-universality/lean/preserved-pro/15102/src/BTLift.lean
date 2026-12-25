import BDefs

/-! Lift a quotient presentation and transfer deletions to a padded family. -/
namespace Blocks
universe u
variable {k A Q J B R S : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup Q] [Module k Q] {m : A →ₗ[k] A →ₗ[k] A} {q : Q →ₗ[k] Q →ₗ[k] Q}
  {g : J → Q} {b : J → B}

theorem generates_of_lifts (gen : Width.AlgGenerates q g) (π : A →ₗ[k] Q)
    (hom : ∀ x y, π (m x y) = q (π x) (π y)) (f : R → A)
    (covers : ∀ j, g j ≠ 0 → ∃ i, π (f i) = g j)
    (ker : ∀ x, π x = 0 → ∃ i, f i = x) : Width.AlgGenerates m f := by
  intro P zero seed add smul mul x
  have rep : ∀ y : Q, ∃ z, P z ∧ π z = y := by
    apply gen (fun y => ∃ z, P z ∧ π z = y)
    · exact ⟨0, zero, map_zero _⟩
    · intro j
      by_cases h : g j = 0
      · exact ⟨0, zero, (map_zero π).trans h.symm⟩
      obtain ⟨i,hi⟩ := covers j h
      exact ⟨f i, seed i, hi⟩
    · rintro _ _ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
      exact ⟨_, add y z hy hz, map_add _ _ _⟩
    · rintro r _ ⟨y,hy,rfl⟩
      exact ⟨_, smul r y hy, map_smul _ _ _⟩
    · rintro _ _ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
      exact ⟨_, mul y z hy hz, hom y z⟩
  obtain ⟨z,hz,he⟩ := rep (π x)
  obtain ⟨i,hi⟩ := ker (x-z) (by rw [map_sub,he,sub_self])
  simpa only [hi, sub_add_cancel] using add _ _ (seed i) hz

theorem deletes_of_rows (del : Width.BlockDeletes q g b)
    {I : Set B} (e : I ↪ R) (f : R × S → Q)
    (read : ∀ p, f p = 0 ∨ ∃ (i : I) (j : J), e i = p.1 ∧ b j = i.val ∧ f p = g j) :
    Width.BlockDeletes q f Prod.fst := by
  intro l
  by_cases hl : l ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hl
    obtain ⟨d,hd,kill,keep⟩ := del i.val
    refine ⟨d,hd,?_,?_⟩
    · intro p hp
      rcases read p with h | ⟨t,j,ht,hj,h⟩
      · rw [h,map_zero]
      · have hti : t = i := e.injective (ht.trans hp)
        rw [h]
        exact kill j (hj.trans (congrArg Subtype.val hti))
    · intro p hp
      rcases read p with h | ⟨t,j,ht,hj,h⟩
      · rw [h,map_zero]
      · rw [h]
        exact keep j (fun he => hp (ht.symm.trans
          (congrArg e (Subtype.ext (hj.symm.trans he)))))
  · refine ⟨LinearMap.id,fun _ _ => rfl,?_,fun _ _ => rfl⟩
    intro p hp
    rcases read p with h | ⟨t,j,ht,hj,h⟩
    · exact h
    · exact (hl ⟨t,ht.trans hp⟩).elim

end Blocks

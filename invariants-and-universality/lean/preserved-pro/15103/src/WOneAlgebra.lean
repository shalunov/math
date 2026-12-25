import WAlgebraWidth

open Cardinal
namespace Width
universe u
variable {k A Q I : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup Q] [Module k Q]
  {m : A →ₗ[k] A →ₗ[k] A} {q : Q →ₗ[k] Q →ₗ[k] Q} {lie : Bool}

theorem quotient_law (law : Law lie m) (π : A →ₗ[k] Q) (onto : Function.Surjective π)
    (mul : ∀ x y, π (m x y) = q (π x) (π y)) : Law lie q := by
  unfold Law at *
  split at law
  · next h =>
      rw [ite_eq_left h]
      constructor
      · intro x
        obtain ⟨x,rfl⟩ := onto x
        rw [← mul, law.1, map_zero]
      · intro x y z
        obtain ⟨x,rfl⟩ := onto x
        obtain ⟨y,rfl⟩ := onto y
        obtain ⟨z,rfl⟩ := onto z
        simpa only [map_add, mul, map_zero] using congrArg π (law.2 x y z)
  · next h =>
      rw [ite_eq_right h]
      intro x y z
      obtain ⟨x,rfl⟩ := onto x
      obtain ⟨y,rfl⟩ := onto y
      obtain ⟨z,rfl⟩ := onto z
      simpa only [mul] using congrArg π (law x y z)

def SharpOneAlgebra (lie : Bool) (m : A →ₗ[k] A →ₗ[k] A) (I : Type u) : Prop :=
  ∃ (Q : Type u) (_add : AddCommGroup Q) (_mod : Module k Q)
      (q : Q →ₗ[k] Q →ₗ[k] Q) (π : A →ₗ[k] Q),
    Law lie q ∧ Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
    (∀ x y z, q (q x y) z = 0) ∧ (∀ x y z, q x (q y z) = 0) ∧
    (∀ x, π x = 0 → ∀ y, m x y = 0 ∧ m y x = 0) ∧
    ∃ s : Module.Basis I k Q, AlgGenerates q s ∧ BlockDeletes q s (fun _ => PUnit.unit)

theorem one_algebra_basis (law : Law lie m) (ho : OneAlgebra m I) (hd : AlgDiag m I) :
    SharpOneAlgebra lie m I := by
  obtain ⟨Q, add, mod, q, π, onto, mul, twoL, twoR, ker, g, hg⟩ := ho
  obtain ⟨a, b, w, t, diag, off, move⟩ := hd
  have hw : π w ≠ 0 := fun h => move (ker _ h t).1
  have li : LinearIndependent k (π ∘ a) := by
    apply LinearIndependent.of_comp q
    apply Block.diagonal_independent _ (π ∘ b)
    · intro i
      simp only [Function.comp_apply, ← mul, diag]
      exact hw
    · intro i j hij
      simp only [Function.comp_apply, ← mul, off i j hij, map_zero]
  have upper : Module.rank k Q ≤ #I := by
    rw [← rank_top k Q, ← hg]
    exact (rank_span_le _).trans mk_range_le
  have hr := le_antisymm upper li.cardinal_le_rank
  let c := Module.Free.chooseBasis k Q
  obtain ⟨e⟩ := Cardinal.eq.mp (c.mk_eq_rank''.trans hr)
  let s := c.reindex e
  refine ⟨Q,add,mod,q,π,quotient_law law π onto mul,onto,mul,twoL,twoR,ker,s,?_,?_⟩
  · intro P zero gen sum smul _ x
    have hx : x ∈ Submodule.span k (Set.range s) := by rw [s.span_eq]; trivial
    exact Submodule.span_induction (p := fun y _ => P y)
      (by rintro _ ⟨i,rfl⟩; exact gen i) zero
      (fun x y _ _ => sum x y) (fun r y _ => smul r y) hx
  · rintro ⟨⟩
    exact ⟨0, by intros; simp, fun _ _ => rfl, fun _ h => False.elim (h rfl)⟩

end Width

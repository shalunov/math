module
public import JointGroupsContinuumLowerExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

/-- A local subset cover for a continuum alphabet recovers any alphabet
of cardinal `max b c`: below c relabel, and at or above c use the whole carrier. -/
theorem max_continuum_setCover {I : Type u} (J : ExceptionIdeal I) {X : I → Type u}
    {a b : I → Cardinal.{u}} (hX : ∀ i, Cardinal.mk (X i) = max (b i) (2 ^ ℵ₀))
    (q : Cardinal.{u}) :
    SetCover J X a b q ↔ SetCover J (fun _ => RealAlphabet) a b q := by
  let e (i : I) : RealAlphabet ↪ X i := Classical.choice
    ((Cardinal.le_def _ _).mp (mk_real_alphabet.le.trans
      ((le_max_right (b i) (2 ^ ℵ₀)).trans_eq (hX i).symm)))
  refine ⟨setCover_embedding J e q,?_⟩
  have rep (i : I) (h : ¬ (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i) : Nonempty (RealAlphabet ≃ X i) :=
    Cardinal.eq.mp (mk_real_alphabet.trans ((hX i).trans
      (max_eq_right (le_of_lt (lt_of_not_ge h)))).symm)
  let iso (i : I) (h : ¬ (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i) := Classical.choice (rep i h)
  let emptySet (i : I) : SmallSubset RealAlphabet (a i) := ⟨∅,by simp⟩
  let fullSet (i : I) (h : (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i) : SmallSubset (X i) (b i) :=
    ⟨Set.univ,Cardinal.mk_univ.trans_le ((hX i).trans_le (max_le le_rfl h))⟩
  let read (i : I) (S : SmallSubset RealAlphabet (b i)) : SmallSubset (X i) (b i) :=
    if h : (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i then fullSet i h else smallImage (iso i h) S
  let ask (i : I) (S : SmallSubset (X i) (a i)) : SmallSubset RealAlphabet (a i) :=
    if h : (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i then emptySet i else smallImage (iso i h).symm S
  refine joint_cover_of_coding J ask read ?_ q
  intro i S T h x hx
  by_cases he : (2 : Cardinal.{u}) ^ ℵ₀ ≤ b i
  · simp [read,he,fullSet]
  · have hAsk : ask i S = smallImage (iso i he).symm S := by
      unfold ask
      exact dite_eq_right he
    have hRead : read i T = smallImage (iso i he) T := by
      unfold read
      exact dite_eq_right he
    have h₀ : (iso i he).symm x ∈ (ask i S).val := by
      rw [hAsk]
      exact ⟨x,hx,rfl⟩
    rw [hRead]
    exact ⟨(iso i he).symm x,h h₀,(iso i he).apply_symm_apply x⟩

#print axioms max_continuum_setCover
end
end IU.Root.Ch17.JointGroups

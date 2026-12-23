module
public import JointGroupsTableLowerExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem setCover_embedding {I : Type u} (J : ExceptionIdeal I) {X Y : I → Type u}
    {a b : I → Cardinal.{u}} (e : ∀ i, Y i ↪ X i) (q : Cardinal.{u}) :
    SetCover J X a b q → SetCover J Y a b q :=
  joint_cover_of_coding J (fun i => smallImage (e i)) (fun i => smallPreimage (e i))
    (fun _ _ _ h x hx => h ⟨x,hx,rfl⟩) q

abbrev RealAlphabet := Set (ULift.{u} ℕ)

theorem mk_real_alphabet : Cardinal.mk (RealAlphabet : Type u) = 2 ^ ℵ₀ := by
  rw [Cardinal.mk_set]
  simp

abbrev DigitAlphabet (p : ℕ) := ULift.{u} ℕ → ULift.{u} (Fin p)

theorem mk_digit_alphabet {p : ℕ} (hp : 2 ≤ p) :
    Cardinal.mk (DigitAlphabet.{u} p) = 2 ^ ℵ₀ := by
  rw [Cardinal.mk_arrow]
  simpa using (Cardinal.nat_power_eq (c:=ℵ₀) le_rfl hp)

theorem continuum_table_lower {I : Type u} (J : ExceptionIdeal I) {X : I → Type u}
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i)
    (hX : ∀ i, Cardinal.mk (X i) = 2 ^ ℵ₀) (q : Cardinal.{u})
    (h : TableCover J X a b q) :
    TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
  let e (i : I) : RealAlphabet ↪ X i := Classical.choice
    ((Cardinal.le_def _ _).mp ((mk_real_alphabet.trans (hX i).symm).le))
  let x (i : I) := e i ∅
  let y (i : I) := e i Set.univ
  have hx (i : I) : x i ≠ y i := (e i).injective.ne Set.empty_ne_univ
  obtain ⟨hB,hE⟩ := tableCover_both_lower J ha hb x y hx q h
  exact ⟨hB,setCover_embedding J e q hE⟩

theorem digit_table_lower {I : Type u} (J : ExceptionIdeal I) {p : ℕ} (hp : 2 ≤ p)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i)
    (q : Cardinal.{u}) (h : TableCover J (fun _ => DigitAlphabet p) a b q) :
    TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q :=
  continuum_table_lower J ha hb (fun _ => mk_digit_alphabet hp) q h

#print axioms digit_table_lower
end
end IU.Root.Ch17.JointGroups

import IU921Certificates

open Set Primrec
open InvariantsUniversality.RowPermutation (Ω)
namespace InvariantsUniversality.TypicalConstantSelection

/-- An explicit recursive prefix tree, with downward closure on arbitrary
nodes, including nodes which are not the prefix of any successful path. -/
def TreeProjection {X α : Type} [Primcodable α] (read : X → ℕ → α)
    (trim : α → ℕ → α) (S : Set X) : Prop :=
  ∃ T : α × Word → Prop, ComputablePred T ∧
    (∀ a w i, i ≤ List.length w → T (a,w) → T (trim a i,w.take i)) ∧
    ∀ x, x ∈ S ↔ ∃ w : Baire, ∀ n, T (read x n,pref w n)

theorem normalize {X α : Type} [Primcodable α] {read : X → ℕ → α}
    {trim : α → ℕ → α} (ht : Primrec₂ trim)
    (down : ∀ a i j, j ≤ i → trim (trim a i) j = trim a j)
    (compat : ∀ x i j, j ≤ i → trim (read x i) j = read x j) (S : Set X) :
    Projection read S ↔ TreeProjection read trim S := by
  constructor
  · rintro ⟨T,hT,he⟩
    let U := fun z : α × Word => ∀ i < z.2.length+1, T (trim z.1 i,z.2.take i)
    refine ⟨U,?_,?_,fun x => ?_⟩
    · apply cp_ball (nat_add.comp (list_length.comp snd) (const 1))
      exact cp_comp hT ((ht.comp (fst.comp fst) snd).pair
        (list_take.comp snd (snd.comp fst)))
    · intro a w i hi ha j hj
      simp only [List.length_take_of_le hi] at hj
      have h := Nat.le_of_lt_succ hj
      dsimp only
      rw [down _ _ _ h,List.take_take,min_eq_left h]
      exact ha j (Nat.lt_succ_of_le (h.trans hi))
    · rw [he]
      apply exists_congr
      intro w
      constructor
      · intro h i j hj
        simp only [plen] at hj
        have hji := Nat.le_of_lt_succ hj
        dsimp only
        rw [compat _ _ _ hji,ptake _ hji]
        exact h j
      · intro h i
        have hh := h i i (by simp)
        simpa only [compat x i i le_rfl,ptake w (le_refl i)] using hh
  · rintro ⟨T,ht,_,he⟩
    exact ⟨T,ht,he⟩

def fieldTrim (a : Bits × Word) (n : ℕ) := (a.1.take n,a.2.take n)

theorem field_tree (P : Set (Ω × Baire)) :
    LightfaceDelta11 P ↔ TreeProjection fieldRead fieldTrim P ∧
      TreeProjection fieldRead fieldTrim Pᶜ := by
  have h : Primrec₂ fieldTrim :=
    ((list_take.comp snd (fst.comp fst)).pair (list_take.comp snd (snd.comp fst))).to₂
  have e := normalize (read := fieldRead) h
    (fun a i j hj => by simp [fieldTrim,List.take_take,min_eq_left hj])
    (fun x i j hj => by simp [fieldTrim,fieldRead,ptake _ hj])
  exact and_congr (e P) (e Pᶜ)

theorem section_tree (S : Set Baire) :
    LightfaceSet S ↔ TreeProjection pref (fun a n => a.take n) S ∧
      TreeProjection pref (fun a n => a.take n) Sᶜ := by
  have h : Primrec₂ (fun (a : Word) (n : ℕ) => a.take n) := (list_take.comp snd fst).to₂
  have e := normalize (read := pref) h
    (fun a i j hj => by simp [List.take_take,min_eq_left hj]) (fun x _ _ hj => ptake x hj)
  exact and_congr (e S) (e Sᶜ)

theorem digit_tree (y : Baire) :
    Hyperarithmetic y ↔ TreeProjection digitRead (fun p _ => p) {p | y p.1 = p.2} ∧
      TreeProjection digitRead (fun p _ => p) {p | y p.1 ≠ p.2} := by
  have h : Primrec₂ (fun (a : ℕ × ℕ) (_ : ℕ) => a) := fst.to₂
  have e := normalize (read := digitRead) h (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact and_congr (e _) (e _)

end InvariantsUniversality.TypicalConstantSelection

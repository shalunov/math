module

public import SmallCoverEndpoints

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- A restriction of independent coordinates cannot make the product harder.
Codes at omitted coordinates are empty, and coordinate pools are transported
by honest bijections rather than identified across potentially distinct hosts. -/
theorem independent_menu_cover_restrict {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {a : I → Cardinal.{u}} {b : J → Cardinal.{u}} {q : Cardinal.{u}}
    (f : J ↪ I) (e : ∀ j, Y j ≃ X (f j)) (hEq : ∀ j, b j = a (f j))
    (h : IndependentMenuCover X a q) : IndependentMenuCover Y b q := by
  classical
  -- The read-out does not need to retain any of the omitted coordinates.
  let read' (s : IndependentMenu X a) (j : J) : SmallSubset (Y j) (b j) :=
    ⟨e j ⁻¹' (s (f j)).val,
      ((Cardinal.mk_preimage_of_injective (e j) _ (e j).injective).trans
        (s (f j)).property).trans_eq (hEq j).symm⟩
  let move (s : IndependentMenu Y b) (i : I) (j : J) (hij : f j = i) :
      SmallSubset (X i) (a i) :=
    hij ▸ ⟨(smallImage (e j) (s j)).val,(smallImage (e j) (s j)).property.trans_eq (hEq j)⟩
  let extend (s : IndependentMenu Y b) (i : I) : SmallSubset (X i) (a i) :=
    if hi : ∃ z, f z = i then move s i (Classical.choose hi) (Classical.choose_spec hi)
    else (⟨∅,by simp⟩ : SmallSubset (X i) (a i))
  have hMove (s : IndependentMenu Y b) (j z : J) (h : f z = f j) :
      (move s (f j) z h).val = e j '' (s j).val := by
    have he : z = j := f.injective h
    subst z
    rfl
  have hExt (s : IndependentMenu Y b) (j : J) :
      (extend s (f j)).val = e j '' (s j).val := by
    have hi : ∃ z, f z = f j := ⟨j,rfl⟩
    have hext : extend s (f j) = move s (f j) (Classical.choose hi) (Classical.choose_spec hi) :=
      dite_eq_left hi
    exact (congrArg (fun B : SmallSubset (X (f j)) (a (f j)) => B.val) hext).trans (hMove s j _ _)
  refine cofinalAt_of_coding (S := fun (s t : IndependentMenu X a) => ∀ i, (s i).val ⊆ (t i).val)
    extend read' ?_ q h
  intro s t hst j y hy
  exact hst (f j) (by rw [hExt]; exact ⟨y,hy,rfl⟩)

theorem finite_successor_description_product_antitone
    (θ : Cardinal.{u}) (X : ℕ → ULift.{u} ℕ → Type u)
    (hX : ∀ j i, Cardinal.mk (X j i) = (finiteSuccessorTail θ j i) ^ θ)
    {j k : ℕ} (hjk : j ≤ k) (q : Cardinal.{u})
    (h : IndependentMenuCover (X j) (finiteSuccessorTail θ j) q) :
    IndependentMenuCover (X k) (finiteSuccessorTail θ k) q := by
  classical
  let f : ULift.{u} ℕ ↪ ULift.{u} ℕ :=
    ⟨fun i => ULift.up ((k-j) + i.down),by
      intro x y hxy
      apply ULift.ext
      exact Nat.add_left_cancel (congrArg ULift.down hxy)⟩
  have he (i : ULift.{u} ℕ) : finiteSuccessorTail θ k i = finiteSuccessorTail θ j (f i) := by
    unfold finiteSuccessorTail
    change Order.succ^[k + i.down] θ = Order.succ^[j + ((k-j)+i.down)] θ
    rw [← Nat.add_assoc,Nat.add_sub_of_le hjk]
  let e (i : ULift.{u} ℕ) : X k i ≃ X j (f i) :=
    Classical.choice (Cardinal.eq.mp (by rw [hX,hX,he]))
  exact independent_menu_cover_restrict f e he h

/-- Exact minimum-over-tails statement for the L_κ(θ) term: a budget reaches
some successor tail iff it covers all λ-small requests in 2^θ. Together
with finite_successor_reals_eventual, this completes the printed
capacity calculation, apart from the spelling E_(aleph_omega) for reals. -/
theorem finite_successor_description_minimum
    (θ κ q : Cardinal.{u}) (Z : Type u) (X : ℕ → ULift.{u} ℕ → Type u)
    (hθ : ℵ₀ ≤ θ) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ θ)
    (hX : ∀ j i, Cardinal.mk (X j i) = (finiteSuccessorTail θ j i) ^ θ)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) :
    (∃ j : ℕ, 1 ≤ j ∧ IndependentMenuCover (X j) (finiteSuccessorTail θ j) q) ↔
      GlobalSubsetCover Z κ κ q := by
  obtain ⟨k,hk,hAll⟩ := finite_successor_description_product_eventual θ κ Z X hθ hZ hX hSup
  constructor
  · rintro ⟨j,_,h⟩
    exact (hAll (max j k) (le_max_right _ _) q).mp
      (finite_successor_description_product_antitone θ X hX (le_max_left _ _) q h)
  · intro h
    exact ⟨k,hk,(hAll k le_rfl q).mpr h⟩

#print axioms finite_successor_description_minimum

end IU.Root


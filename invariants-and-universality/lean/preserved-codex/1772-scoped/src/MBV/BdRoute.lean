import MBV.BdRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {W : Type u} {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}

/-- Choices for roots and for the children of each assigned point. The child
choices need only be injective for a fixed vertex and parent address. -/
structure RouteData (r : Rooted (P := P) (ρ := ρ) G) (par : W → W) (mark start : V → W → B)
    (step : V → W → V → W → B) : Prop where
  start_cover : ∀ x, r.root x ≤ ⨆ i, start x i
  start_ok : ∀ x i, start x i ≤ r.root x ⊓ mark x i
  start_fix : ∀ x i, start x i ≠ ⊥ → par i = i
  start_single : ∀ x i j, i ≠ j → Disjoint (start x i) (start x j)
  start_inj : ∀ x y i, x ≠ y → Disjoint (start x i) (start y i)
  step_cover : ∀ x i y, mark x i ⊓ r.down x y ≤ ⨆ j, step x i y j
  step_ok : ∀ x i y j, step x i y j ≤ r.down x y ⊓ mark y j
  step_par : ∀ x i y j, step x i y j ≠ ⊥ → par j = i ∧ j ≠ i
  step_single : ∀ x i y j k, j ≠ k → Disjoint (step x i y j) (step x i y k)
  step_inj : ∀ x i y z j, y ≠ z → Disjoint (step x i y j) (step x i z j)

/-- The resulting assignment is closed under taking parents, and every
downward guest edge uses one of the prescribed choices. -/
structure Routes (r : Rooted (P := P) (ρ := ρ) G) (par : W → W) (mark : V → W → B)
    (step : V → W → V → W → B) where
  f : V → W → B
  total : ∀ x, (⨆ i, f x i) = ⊤
  single : ∀ x i j, i ≠ j → Disjoint (f x i) (f x j)
  inj : ∀ x y i, x ≠ y → Disjoint (f x i) (f y i)
  on : ∀ x i, f x i ≤ mark x i
  closed : ∀ x i, par i ≠ i → f x i ≤ ⨆ y, f y (par i) ⊓ r.down y x
  send : ∀ x i y, f x i ⊓ r.down x y ≤ ⨆ j, f y j ⊓ step x i y j

variable {r : Rooted (P := P) (ρ := ρ) G} {par : W → W}
variable {mark start : DeltaCount.Stage ρ → W → PosetRO P}
    {step : DeltaCount.Stage ρ → W → DeltaCount.Stage ρ → W → PosetRO P}

/-- Define each column from the one column at its parent. -/
private theorem route_columns (ht : W → ℕ)
    (height : ∀ i, par i ≠ i → ht (par i) < ht i)
    (start : V → W → B) (step : V → W → V → W → B) :
    ∃ f : V → W → B,
      (∀ x i, par i = i → f x i = start x i) ∧
      (∀ x i, par i ≠ i → f x i = ⨆ y, f y (par i) ⊓ step y (par i) x i) := by
  let wf : WellFounded (fun i j : W => ht i < ht j) := InvImage.wf ht wellFounded_lt
  let put (i : W) (prev : ∀ j, ht j < ht i → V → B) (x : V) :=
    if hi : par i = i then start x i
    else ⨆ y, prev (par i) (height i hi) y ⊓ step y (par i) x i
  let cols := wf.fix (C := fun _ => V → B) put
  have eq (i : W) : cols i = put i (fun j _ => cols j) := wf.fix_eq _ _
  refine ⟨fun x i => cols i x,?_,?_⟩
  · intro x i hi
    change cols i x = _
    rw [eq i]
    unfold put
    rw [dite_eq_left hi]
  · intro x i hi
    change cols i x = _
    rw [eq i]
    unfold put
    rw [dite_eq_right hi]

/-- Starting at the chosen root addresses, follow every edge to a child
address. Uniqueness follows by induction on the height of an address. -/
theorem route (ht : W → ℕ) (height : ∀ i, par i ≠ i → ht (par i) < ht i)
    (h : RouteData r par mark start step) : Nonempty (Routes r par mark step) := by
  obtain ⟨f,base,child⟩ := route_columns ht height start step
  have good (x : V) (i : W) : f x i ≤ mark x i := by
    by_cases hi : par i = i
    · rw [base x i hi]
      exact (h.start_ok x i).trans inf_le_right
    rw [child x i hi]
    exact iSup_le fun y => inf_le_right.trans ((h.step_ok y (par i) x i).trans inf_le_right)
  have closed (x : V) (i : W) (hi : par i ≠ i) :
      f x i ≤ ⨆ y, f y (par i) ⊓ r.down y x := by
    rw [child x i hi]
    exact iSup_mono fun y => inf_le_inf_left _ ((h.step_ok y (par i) x i).trans inf_le_left)
  have send (x : V) (i : W) (y : V) :
      f x i ⊓ r.down x y ≤ ⨆ j, f y j ⊓ step x i y j := by
    have le := (inf_le_inf_right (r.down x y) (good x i)).trans (h.step_cover x i y)
    apply (le_inf inf_le_left le).trans
    rw [inf_iSup_eq]
    apply iSup_mono
    intro j
    by_cases hk : step x i y j = ⊥
    · rw [hk,inf_bot_eq,inf_bot_eq]
    obtain ⟨eq,ne⟩ := h.step_par x i y j hk
    refine le_inf ?_ inf_le_right
    rw [child y j (fun hj => ne (hj.symm.trans eq)),eq]
    exact le_iSup_of_le x le_rfl
  have total : ∀ x, (⨆ i, f x i) = ⊤ := by
    apply r.reach (fun x => ⨆ i, f x i)
    · intro x
      apply (h.start_cover x).trans
      apply iSup_mono
      intro i
      by_cases hi : start x i = ⊥
      · rw [hi]; exact bot_le
      exact (base x i (h.start_fix x i hi)).ge
    · intro x y
      rw [iSup_inf_eq]
      exact iSup_le fun i => (send x i y).trans (iSup_mono fun _ => inf_le_left)
  let wf : WellFounded (fun i j : W => ht i < ht j) := InvImage.wf ht wellFounded_lt
  have inj (i : W) : ∀ x y, x ≠ y → Disjoint (f x i) (f y i) := by
    induction i using wf.induction with
    | h i ih =>
      intro x y ne
      by_cases hi : par i = i
      · rw [base x i hi,base y i hi]
        exact h.start_inj x y i ne
      rw [child x i hi,child y i hi,disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro a
      rw [inf_iSup_eq]
      apply iSup_le
      intro b
      apply disjoint_iff_inf_le.mp
      by_cases hab : a = b
      · subst b
        exact (h.step_inj a (par i) x y i ne).mono inf_le_right inf_le_right
      exact (ih (par i) (height i hi) a b hab).mono inf_le_left inf_le_left
  have diff (x : V) (i j : W) (hi : par i = i) (hj : par j ≠ j) :
      Disjoint (f x i) (f x j) := by
    rw [base x i hi,child x j hj,disjoint_iff_inf_le,inf_iSup_eq]
    apply iSup_le
    intro y
    exact disjoint_iff_inf_le.mp ((r.first y x).mono ((h.start_ok x i).trans inf_le_left)
      (inf_le_right.trans ((h.step_ok y (par j) x j).trans inf_le_left)))
  have single (i : W) : ∀ x j, i ≠ j → Disjoint (f x i) (f x j) := by
    induction i using wf.induction with
    | h i ih =>
      intro x j ne
      by_cases hi : par i = i
      · by_cases hj : par j = j
        · rw [base x i hi,base x j hj]
          exact h.start_single x i j ne
        exact diff x i j hi hj
      by_cases hj : par j = j
      · exact (diff x j i hj hi).symm
      rw [child x i hi,child x j hj,disjoint_iff_inf_le,iSup_inf_eq]
      apply iSup_le
      intro a
      rw [inf_iSup_eq]
      apply iSup_le
      intro b
      apply disjoint_iff_inf_le.mp
      by_cases hab : a = b
      · subst b
        by_cases hp : par i = par j
        · rw [hp]
          exact (h.step_single a (par j) x i j ne).mono inf_le_right inf_le_right
        exact (ih (par i) (height i hi) a (par j) hp).mono inf_le_left inf_le_left
      exact (r.one a b x hab).mono
        (inf_le_right.trans ((h.step_ok a (par i) x i).trans inf_le_left))
        (inf_le_right.trans ((h.step_ok b (par j) x j).trans inf_le_left))
  exact ⟨⟨f,total,fun x i => single i x,fun x y i => inj i x y,good,closed,send⟩⟩

#check route
#print axioms RouteData
#print axioms Routes
#print axioms route_columns
#print axioms route
end Wood
end MixedBV
end

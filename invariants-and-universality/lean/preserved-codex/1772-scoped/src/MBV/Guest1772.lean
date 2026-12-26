import MBV.Frame1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P I : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- The stem, the coordinate graph, and its equally large universal clique. -/
private abbrev Branch1772 (k : Cardinal.{u}) :=
  Option (DeltaCount.Stage k ⊕ DeltaCount.Stage k)

private def branchGraph1772 {k : Cardinal.{u}} (G : BooleanSimpleGraph B (DeltaCount.Stage k)) :
    BooleanSimpleGraph B (Branch1772 k) := by
  classical
  let E : Branch1772 k → Branch1772 k → B
    | none, none => ⊥
    | some (.inl x), some (.inl y) => G.bit x y
    | some (.inr x), some (.inr y) => if x = y then ⊥ else ⊤
    | _, _ => ⊤
  refine ⟨E,?_,?_⟩
  · rintro (_|x|x) (_|y|y) <;> try rfl
    · exact G.symm x y
    · change (if x = y then (⊥ : B) else ⊤) = (if y = x then ⊥ else ⊤)
      simp only [eq_comm]
  · rintro (_|x|x)
    · rfl
    · exact G.loopless x
    · exact ite_eq_left rfl

private abbrev RootRoster1772 (b : I → Cardinal.{u}) :=
  Option (Σ i, Branch1772 (b i))

/-- Only the stems meet the root, and edges away from it stay inside a branch. -/
private def rosterGraph1772 (b : I → Cardinal.{u})
    (G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i))) :
    BooleanSimpleGraph B (RootRoster1772 b) := by
  classical
  let E : RootRoster1772 b → RootRoster1772 b → B
    | none, none => ⊥
    | none, some ⟨_,y⟩ => if y = none then ⊤ else ⊥
    | some ⟨_,x⟩, none => if x = none then ⊤ else ⊥
    | some ⟨i,x⟩, some ⟨j,y⟩ =>
      if h : j = i then (branchGraph1772 (G i)).bit x (h ▸ y) else ⊥
  refine ⟨E,?_,?_⟩
  · rintro (_|⟨i,x⟩) (_|⟨j,y⟩) <;> try rfl
    by_cases h : j = i
    · subst j
      simp only [E,dite_eq_left rfl]
      exact (branchGraph1772 (G i)).symm x y
    · simp only [E,dite_eq_right h,dite_eq_right (Ne.symm h)]
  · rintro (_|⟨i,x⟩)
    · rfl
    · simp only [E,dite_eq_left rfl]
      exact (branchGraph1772 (G i)).loopless x

/-- The lower-bound guest of the root calculation. An injection into the ground
roster puts the root, stems, graphs and padding cliques on separate vertices.
Any unused slots are isolated. -/
theorem root_guest (hρ : ρ.IsSingular) (l : Levels ρ) (b : I → Cardinal.{u})
    (small : #I < ρ) (inf : ∀ i, ℵ₀ ≤ b i) (lt : ∀ i, b i < ρ)
    (G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i))) :
    ∃ X : BooleanSimpleGraph B V, Capped l X ∧
      ∃ R : RootFrame b G X, ∀ i x, R.leaf i x ≠ R.root := by
  classical
  let U := RootRoster1772 b
  let T := rosterGraph1772 b G
  have width (i : I) : #(Branch1772 (b i)) = b i := by
    unfold Branch1772
    rw [mk_option,mk_sum,Cardinal.lift_id,
      show #(DeltaCount.Stage (b i)) = b i from mk_ord_toType _,add_eq_self (inf i),
      add_eq_left (inf i) (one_le_aleph0.trans (inf i))]
  have size : #U ≤ ρ := by
    change #(Option (Σ i, Branch1772 (b i))) ≤ ρ
    rw [mk_option,mk_sigma]
    apply Cardinal.add_le_of_le hρ.aleph0_le _ (one_le_aleph0.trans hρ.aleph0_le)
    apply (Cardinal.sum_le_mk_mul_iSup _).trans
    exact (mul_le_mul' small.le (ciSup_le' (fun i => (width i).trans_le (lt i).le))).trans_eq
      ((mul_eq_max hρ.aleph0_le hρ.aleph0_le).trans (max_self ρ))
  obtain ⟨e⟩ := (Cardinal.le_def U V).mp (size.trans_eq (mk_ord_toType _).symm)
  let A (x y : V) := if x ∈ range e ∧ y ∈ range e then
      T.bit (Function.invFun e x) (Function.invFun e y) else ⊥
  let X : BooleanSimpleGraph B V :=
    ⟨A,fun x y => by unfold A; rw [T.symm]; simp only [and_comm],fun x => by simp [A,T.loopless]⟩
  have embed (x y : U) : X.bit (e x) (e y) = T.bit x y := by
    change A _ _ = _
    unfold A
    rw [ite_eq_left ⟨mem_range_self x,mem_range_self y⟩,
      Function.leftInverse_invFun e.injective x,Function.leftInverse_invFun e.injective y]
  have hit (x y : V) (h : X.bit x y ≠ ⊥) : x ∈ range e ∧ y ∈ range e :=
    by_contra fun hn => h (ite_eq_right hn)
  have degree (x : U) : #{y | X.bit (e x) y ≠ ⊥} ≤ #{y | T.bit x y ≠ ⊥} := by
    have sub : {y | X.bit (e x) y ≠ ⊥} ⊆ e '' {y | T.bit x y ≠ ⊥} := by
      intro y hy
      obtain ⟨z,rfl⟩ := (hit _ _ hy).2
      exact ⟨z,fun h => hy ((embed x z).trans h),rfl⟩
    exact (mk_le_mk_of_subset sub).trans mk_image_le
  let stem (i : I) : U := some ⟨i,none⟩
  have rootBound : #{y | X.bit (e none) y ≠ ⊥} ≤ #I := by
    apply (degree none).trans
    have sub : {y | T.bit none y ≠ ⊥} ⊆ range stem := by
      rintro (_|⟨i,(_|y)⟩) hy
      · exact (hy rfl).elim
      · exact ⟨i,rfl⟩
      · exact (hy rfl).elim
    exact (mk_le_mk_of_subset sub).trans mk_range_le
  have branchBound (i : I) (x : Branch1772 (b i)) :
      #{y | X.bit (e (some ⟨i,x⟩)) y ≠ ⊥} ≤ b i := by
    apply (degree _).trans
    let arm (z : Branch1772 (b i)) : U := some ⟨i,z⟩
    have sub : {y | T.bit (some ⟨i,x⟩) y ≠ ⊥} ⊆ {none} ∪ range arm := by
      rintro (_|⟨j,y⟩) hy
      · exact Or.inl rfl
      · by_cases h : j = i
        · subst j
          exact Or.inr ⟨y,rfl⟩
        · exact (hy (dite_eq_right h)).elim
    apply (mk_le_mk_of_subset sub).trans
    apply (mk_union_le _ _).trans
    exact Cardinal.add_le_of_le (inf i) ((mk_singleton _).trans_le (one_le_aleph0.trans (inf i)))
      (mk_range_le.trans_eq (width i))
  refine ⟨X,capped_of_small l ?_,⟨⟨e none,fun i => e (stem i),
    fun i x => e (some ⟨i,some (.inl x)⟩),?_,?_,?_,?_,rootBound,fun i => branchBound i none⟩,?_⟩⟩
  · intro x
    by_cases hx : x ∈ range e
    · obtain ⟨(_|⟨i,y⟩),rfl⟩ := hx
      · exact rootBound.trans_lt small
      · exact (branchBound i y).trans_lt (lt i)
    · have hempty : IsEmpty {y | X.bit x y ≠ ⊥} :=
        ⟨fun y => hx (hit _ _ y.property).1⟩
      exact (mk_eq_zero _).trans_lt hρ.pos
  · intro i x y h
    have a := Option.some.inj (e.injective h)
    exact Sum.inl.inj (Option.some.inj (eq_of_heq (Sigma.mk.inj a).2))
  · intro i
    rw [embed]
    simp [T,stem,rosterGraph1772]
  · intro i x
    rw [embed]
    simp only [T,stem,rosterGraph1772]
    rfl
  · intro i x y
    rw [embed]
    simp only [T,rosterGraph1772]
    rfl
  · intro i x h
    exact Option.some_ne_none _ (e.injective h)

#print axioms root_guest
end MixedBV
end

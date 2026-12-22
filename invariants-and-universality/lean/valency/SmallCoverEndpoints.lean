module

public import FiniteSuccessorMenuEquality

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Genuine range-covering injections used to encode earlier entries by
later graph coordinates. A small covering set is extended to exact size. -/
theorem small_cover_range_injections {X : Type u} {r q : Cardinal.{u}}
    (hr : ℵ₀ ≤ r) (hX : r ≤ Cardinal.mk X) (h : HasSmallCover X r q) :
    ∃ (J : Type u) (e : J → r.ord.ToType ↪ X), Cardinal.mk J ≤ q ∧
      ∀ s : SmallSubset X r, ∃ j, s.val ⊆ Set.range (e j) := by
  classical
  let f : r.ord.ToType ↪ X :=
    Classical.choice ((Cardinal.le_def _ _).mp ((Cardinal.mk_ord_toType r).trans_le hX))
  obtain ⟨J,A,hJ,hA⟩ := hasSmallCover_iff_family.mp h
  let U (j : J) : Set X := (A j).val ∪ Set.range f
  have hU (j : J) : Cardinal.mk (U j) = r := by
    apply le_antisymm
    · exact (Cardinal.mk_union_le _ _).trans ((add_le_add (A j).property
        (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType r))).trans_eq (Cardinal.add_eq_self hr))
    · rw [← Cardinal.mk_ord_toType r]
      exact Cardinal.mk_le_of_injective
        (f := fun x : r.ord.ToType => (⟨f x,Or.inr ⟨x,rfl⟩⟩ : U j))
        (fun _ _ h => f.injective (congrArg Subtype.val h))
  let e0 (j : J) : r.ord.ToType ≃ U j :=
    Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType r).trans (hU j).symm))
  let e (j : J) : r.ord.ToType ↪ X :=
    e0 j |>.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨J,e,hJ,?_⟩
  intro s
  obtain ⟨j,hj⟩ := hA s
  refine ⟨j,fun x hx => ?_⟩
  let y : U j := ⟨x,Or.inl (hj hx)⟩
  exact ⟨(e0 j).symm y, congrArg Subtype.val ((e0 j).apply_symm_apply y)⟩

/-- The cutoff k is literal: coordinate i is θ^(+(k+i)). -/
noncomputable def finiteSuccessorTail (θ : Cardinal.{u}) (k : ℕ) (i : ULift.{u} ℕ) : Cardinal.{u} :=
  Order.succ^[k + i.down] θ

theorem finiteSuccessorTail_cardinalSup (θ κ : Cardinal.{u})
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) (k : ℕ) :
    (⨆ i, finiteSuccessorTail θ k i) = κ := by
  apply le_antisymm
  · apply ciSup_le'
    intro i
    exact (le_ciSup (f := fun j : ULift.{u} ℕ => Order.succ^[j.down] θ)
      Cardinal.bddAbove_of_small (ULift.up (k+i.down))).trans_eq hSup
  · rw [← hSup]
    apply ciSup_le'
    intro i
    have hmono := Function.monotone_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x)
    exact (hmono (Nat.le_add_left i.down k) θ).trans
      (le_ciSup (f := finiteSuccessorTail θ k) Cardinal.bddAbove_of_small i)

/-- No cofinality or lateness assumption is left to supply: every tail
after one natural-number cutoff has exactly the budgets E_θ(ρ,κ). -/
theorem finite_successor_reals_eventual (θ κ ρ : Cardinal.{u}) (X : Type u)
    (hθ : ℵ₀ ≤ θ) (hX : Cardinal.mk X = (2 : Cardinal.{u}) ^ θ) (hρ : ρ ≤ κ)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ j ≥ k, ∀ q,
      SmallMenuCover X (ULift.{u} ℕ) (finiteSuccessorTail θ j) ρ q ↔
        GlobalSubsetCover X ρ κ q := by
  have H (j : ℕ)
      (hLate : (2 : Cardinal.{u}) ^ θ < κ → ∀ i, (2 : Cardinal.{u}) ^ θ ≤ finiteSuccessorTail θ j i)
      (q : Cardinal.{u}) :
      SmallMenuCover X (ULift.{u} ℕ) (finiteSuccessorTail θ j) ρ q ↔ GlobalSubsetCover X ρ κ q := by
    refine finite_successor_reals_menu_equality θ κ ρ q X (ULift.{u} ℕ) (finiteSuccessorTail θ j)
      hθ hX hρ (by simp) (fun i => ?_) (fun i => ?_) hSup
      (finiteSuccessorTail_cardinalSup θ κ hSup j) hLate
    · exact Function.id_le_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x) _ θ
    · exact (le_ciSup (f := finiteSuccessorTail θ j) Cardinal.bddAbove_of_small i).trans_eq
        (finiteSuccessorTail_cardinalSup θ κ hSup j)
  by_cases hK : (2 : Cardinal.{u}) ^ θ < κ
  · obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (hK.trans_le hSup.ge)
    refine ⟨max 1 i.down,le_max_left _ _,fun j hj q => H j (fun _ m => ?_) q⟩
    have hmono := Function.monotone_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x)
    exact hi.le.trans (hmono ((le_max_right _ _).trans (hj.trans (Nat.le_add_right j m.down))) θ)
  · exact ⟨1,le_rfl,fun j _ q => H j (fun hf => (hK hf).elim) q⟩

/-- The product with independent object pools, as used to define L_κ(θ). -/
abbrev IndependentMenu {I : Type u} (X : I → Type u) (b : I → Cardinal.{u}) :=
  ∀ i, SmallSubset (X i) (b i)

def IndependentMenuCover {I : Type u} (X : I → Type u) (b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (s t : IndependentMenu X b) => ∀ i, (s i).val ⊆ (t i).val) q

theorem independent_menu_cover_equiv {I : Type u} {X Y : I → Type u} {b : I → Cardinal.{u}}
    {q : Cardinal.{u}} (e : ∀ i, X i ≃ Y i) (h : IndependentMenuCover X b q) :
    IndependentMenuCover Y b q := by
  refine cofinalAt_of_coding (S := fun (s t : IndependentMenu X b) => ∀ i, (s i).val ⊆ (t i).val)
    (fun s i => smallPreimage (e i).toEmbedding (s i)) (fun t i => smallImage (e i) (t i)) ?_ q h
  intro s _t hst i y hy
  refine ⟨(e i).symm y,hst i ?_,(e i).apply_symm_apply y⟩
  change e i ((e i).symm y) ∈ (s i).val
  simpa only [(e i).apply_symm_apply] using hy

theorem independent_const_menu_iff {I X : Type u} {b : I → Cardinal.{u}}
    {κ q : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (hb : ∀ i, b i ≤ κ) :
    IndependentMenuCover (fun _ : I => X) b q ↔ SmallMenuCover X I b κ q := by
  have hAll (s : SmallMenu X I b) : Cardinal.mk s.Union ≤ κ :=
    ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' hI
      (ciSup_le' fun i => (s i).property.trans (hb i)))).trans_eq (Cardinal.mul_eq_self hκ)
  constructor
  · refine cofinalAt_of_coding (S := fun (s t : IndependentMenu (fun _ : I => X) b) =>
        ∀ i, (s i).val ⊆ (t i).val) Subtype.val id (fun _ _ h => h) q
  · refine cofinalAt_of_coding (S := fun (s : {S : SmallMenu X I b // Cardinal.mk S.Union ≤ κ}) t =>
        s.val.Covers t) (fun s => ⟨s,hAll s⟩) id (fun _ _ h => h) q

/-- The actual independent description pools b^θ, not just uniform real
labels, have the E_θ(κ,κ) budget on every sufficiently late tail. -/
theorem finite_successor_description_product_eventual
    (θ κ : Cardinal.{u}) (Z : Type u) (X : ℕ → ULift.{u} ℕ → Type u)
    (hθ : ℵ₀ ≤ θ) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ θ)
    (hX : ∀ j i, Cardinal.mk (X j i) = (finiteSuccessorTail θ j i) ^ θ)
    (hSup : (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] θ) = κ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ j ≥ k, ∀ q,
      IndependentMenuCover (X j) (finiteSuccessorTail θ j) q ↔
        GlobalSubsetCover Z κ κ q := by
  classical
  obtain ⟨k,hk,hE⟩ := finite_successor_reals_eventual θ κ κ Z hθ hZ le_rfl hSup
  have hω : ℵ₀ ≤ κ := by
    rw [← hSup]
    exact hθ.trans (le_ciSup (f := fun i : ULift.{u} ℕ => Order.succ^[i.down] θ)
      Cardinal.bddAbove_of_small (ULift.up 0))
  have hb (j : ℕ) (i : ULift.{u} ℕ) : finiteSuccessorTail θ j i ≤ κ :=
    (le_ciSup (f := finiteSuccessorTail θ j) Cardinal.bddAbove_of_small i).trans_eq
      (finiteSuccessorTail_cardinalSup θ κ hSup j)
  have hθb (j : ℕ) (i : ULift.{u} ℕ) : θ ≤ finiteSuccessorTail θ j i :=
    Function.id_le_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x) _ θ
  rcases (ne_iff_lt_or_gt.mp (two_power_ne_finite_successor_sup θ κ hθ hSup)) with hs | hl
  · obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (hs.trans_le hSup.ge)
    refine ⟨max 1 i.down,le_max_left _ _,fun j hj q => ?_⟩
    have hMono := Function.monotone_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x)
    have hLate (m : ULift.{u} ℕ) : (2 : Cardinal.{u}) ^ θ ≤ finiteSuccessorTail θ j m :=
      hi.le.trans (hMono ((le_max_right _ _).trans (hj.trans (Nat.le_add_right j m.down))) θ)
    have hA (m : ULift.{u} ℕ) : Cardinal.mk (X j m) = finiteSuccessorTail θ j m := by
      rw [hX,finiteSuccessorTail, finite_successor_power_eq_max θ hθ]
      exact max_eq_left (hLate m)
    let e : IndependentMenu (X j) (finiteSuccessorTail θ j) := fun m => ⟨∅,by simp⟩
    let _ : Nonempty (IndependentMenu (X j) (finiteSuccessorTail θ j)) := ⟨e⟩
    have hf : IndependentMenuCover (X j) (finiteSuccessorTail θ j) q ↔ 1 ≤ q := by
      refine ⟨?_,fun hq => ?_⟩
      · rintro ⟨A,hA',hC⟩
        obtain ⟨a,ha,_⟩ := hC e
        exact (Cardinal.one_le_iff_ne_zero.mpr
          (Cardinal.mk_ne_zero_iff.mpr ⟨⟨a,ha⟩⟩)).trans hA'
      · let U : IndependentMenu (X j) (finiteSuccessorTail θ j) :=
          fun m => ⟨Set.univ,Cardinal.mk_univ.trans_le (hA m).le⟩
        exact ⟨{U}, (Cardinal.mk_singleton U).trans_le hq,fun _ => ⟨U,Set.mem_singleton _,fun _ => Set.subset_univ _⟩⟩
    have hG : GlobalSubsetCover Z κ κ q ↔ 1 ≤ q := by
      constructor
      · intro h
        obtain ⟨A,hA',hC⟩ := h
        obtain ⟨a,ha,_⟩ := hC ⟨∅,by simp⟩
        exact (Cardinal.one_le_iff_ne_zero.mpr
          (Cardinal.mk_ne_zero_iff.mpr ⟨⟨a,ha⟩⟩)).trans hA'
      · intro hq
        let U : SmallSubset Z κ := ⟨Set.univ,Cardinal.mk_univ.trans_le (hZ.trans_le hs.le)⟩
        exact ⟨{U},(Cardinal.mk_singleton U).trans_le hq,fun _ => ⟨U,Set.mem_singleton _,Set.subset_univ _⟩⟩
    exact hf.trans hG.symm
  · refine ⟨k,hk,fun j hj q => ?_⟩
    let e (i : ULift.{u} ℕ) : X j i ≃ Z := Classical.choice
      (Cardinal.eq.mp ((hX j i).trans ((finite_successor_large_description_pool θ _ κ hθ
        (hθb j i) (hb j i) hl).trans hZ.symm)))
    have hp : IndependentMenuCover (X j) (finiteSuccessorTail θ j) q ↔
        IndependentMenuCover (fun _ => Z) (finiteSuccessorTail θ j) q :=
      ⟨independent_menu_cover_equiv e, independent_menu_cover_equiv (fun i => (e i).symm)⟩
    exact hp.trans ((independent_const_menu_iff hω (by simpa using hω) (hb j)).trans (hE j hj q))

#print axioms finite_successor_description_product_eventual

#print axioms small_cover_range_injections
#print axioms finite_successor_reals_eventual

end IU.Root


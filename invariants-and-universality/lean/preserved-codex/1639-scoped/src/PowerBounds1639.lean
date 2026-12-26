import Counts1639

/-! §16.3.9. Exact powers of checked rosters. Use the public Boolean graph
test for size, so that the covering assignment can be an arbitrary name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1631 IU1632 EastonBV EastonBV.Name
namespace IU1639
universe u
variable {B X I J : Type u} [CompleteBooleanAlgebra B] {θ : Cardinal.{u}}

theorem disjoint_count (hc : CCC B) (f : I → B)
    (hs : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    #{i | f i ≠ ⊥} ≤ ℵ₀ := by
  let D := {i | f i ≠ ⊥}
  let g (i : D) := f i.val
  have hi : Function.Injective g := by
    intro i j he
    by_contra hn
    have h : Disjoint (g i) (g j) := hs _ _ fun e => hn (Subtype.ext e)
    rw [← he,disjoint_self] at h
    exact i.property h
  change #D ≤ ℵ₀
  rw [← mk_range_eq g hi]
  apply le_aleph0_iff_set_countable.mpr
  apply hc
  constructor
  · rintro ⟨i,h⟩
    exact i.property h
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    exact hs _ _ (fun h => hn (congrArg f h))

theorem ccc_matrix (hc : CCC B) (R : I → J → B) {p : B}
    (hp : ⊥ < p) (ht : ∀ i, p ≤ ⨆ j, R i j)
    (hs : ∀ j i k, i ≠ k → Disjoint (R i j) (R k j)) :
    #I ≤ max #J ℵ₀ := by
  let D (j : J) : Set I := {i | R i j ≠ ⊥}
  have hall : (⋃ j, D j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    by_contra h
    apply hp.not_ge
    exact (ht i).trans <| iSup_le fun j => le_of_eq
      (by_contra fun hn => h (Set.mem_iUnion.mpr ⟨j,hn⟩))
  have hD (j) : #(D j) ≤ ℵ₀ := disjoint_count hc _ (hs j)
  have h : #(⋃ j, D j) ≤ max #J ℵ₀ :=
    (mk_iUnion_le D).trans ((mul_le_mul' (le_max_left _ _)
      ((ciSup_le' hD).trans (le_max_right _ _))).trans_eq (mul_eq_self (le_max_right _ _)))
  rwa [hall,mk_univ] at h

/-- The named set has exactly the prescribed subsets as its members,
and admits a named enumeration precisely at the indicated minimum. -/
def ExactPower (B X : Type u) [CompleteBooleanAlgebra B] (θ : Cardinal.{u}) : Prop :=
  ∃ P : Name B, (∀ A, mem A P = sub A (check (roster X))) ∧ Raw.smallValue P θ = ⊤ ∧
    ∀ μ < θ, Raw.smallValue P μ = ⊥

theorem named_subset {A T D : Name B} (ht : sub T D = ⊤) :
    beq A T ≤ sub A D := by
  have has : beq A T ≤ sub A T := (beq_iff A T).le.trans inf_le_left
  refine le_iInf fun i => le_himp_iff.mpr ?_
  have hm : (⊤ : B) ⊓ mem (A.item i) T ≤ mem (A.item i) D :=
    mem_congr_set ht.ge
  rw [top_inf_eq] at hm
  exact (sub_apply has i).trans hm

theorem asSet_typed (a : X → B) : sub (asSet a) (check (roster X)) = ⊤ := by
  apply top_unique
  change ⊤ ≤ ⨅ x : X, a x ⇨ mem (check (Raw.label x)) (check (roster X))
  refine le_iInf fun x => le_himp_iff.mpr ?_
  exact le_top.trans (entry_mem (check (roster X) : Name B) x)

theorem subset_range [Nontrivial B] (hu : ℵ₀ < θ) (h : #(X → B) ≤ θ) :
    ∃ P : Name B, (∀ A, mem A P = sub A (check (roster X))) ∧ Raw.smallValue P θ = ⊤ := by
  obtain ⟨F,hF,hcov⟩ := enumerate_subsets h
  obtain ⟨j⟩ := slot_nonempty hu.le
  refine ⟨namedFamilyValues F,fun A => ?_,range_small F j⟩
  rw [range_mem]
  apply le_antisymm (iSup_le fun i => named_subset (hF i))
  obtain ⟨i,hi⟩ := hcov _ A le_rfl
  exact le_iSup_of_le i hi

theorem exact_power [Nontrivial B] (hu : ℵ₀ < θ) (hc : CCC B)
    (h : #(X → B) ≤ θ) (a : I → X → B) (hn : #I = θ)
    (hs : ∀ i j, i ≠ j → beq (asSet (a i)) (asSet (a j)) = ⊥) :
    ExactPower B X θ := by
  obtain ⟨P,hP,hθ⟩ := subset_range hu h
  refine ⟨P,hP,hθ,fun μ hμ => ?_⟩
  by_contra hne
  let p := Raw.smallValue P μ
  have hp : ⊥ < p := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨e,_,he⟩ := Raw.enumerate hp (show p ≤ Raw.smallValue P μ from le_rfl)
  let R (i : I) (j : Slot μ) := beq (asSet (a i)) (e j)
  have ht (i) : p ≤ ⨆ j, R i j := by
    have h' := he (asSet (a i))
    rwa [hP,asSet_typed,inf_top_eq] at h'
  have hd (j : Slot μ) (i k) (hik : i ≠ k) : Disjoint (R i j) (R k j) := by
    apply disjoint_iff.mpr
    unfold R
    rw [beq_symm (asSet (a k)) (e j)]
    exact bot_unique ((beq_trans _ _ _).trans_eq (hs i k hik))
  have hb := ccc_matrix hc R hp ht hd
  rw [hn,mk_ord_toType] at hb
  exact (max_lt hμ hu).not_ge hb

end IU1639

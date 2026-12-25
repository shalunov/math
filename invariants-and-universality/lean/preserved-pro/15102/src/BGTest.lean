import BGLookup
import BGSearch

/-! Countable searches over full words and all repeated-label patterns. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks


variable {D : Type} [CommGroup D] [MeasurableSpace D] [StandardBorelSpace D]
variable {T : Set Law} {n m : ℕ}

theorem tuple_reduce (v : Fin m → Labels) :
    ∃ (l : ℕ) (a : Fin l → Fin m) (b : Fin m → Fin l),
      Function.Injective (v ∘ a) ∧ (v ∘ a) ∘ b = v := by
  let S := Finset.univ.image v
  let j : Fin S.card → Labels := fun i => (S.equivFin.symm i).val
  have hj : Function.Injective j := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  have he : Set.range j = Set.range v := by
    have hs : Set.range j = (S : Set Labels) := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact (S.equivFin.symm i).property
      · intro hy
        exact ⟨S.equivFin ⟨y,hy⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,hy⟩)⟩
    rw [hs]
    simp [S]
  obtain ⟨a,ha⟩ := Set.range_subset_range_iff_exists_comp.mp he.le
  obtain ⟨b,hb⟩ := Set.range_subset_range_iff_exists_comp.mp he.ge
  exact ⟨_,a,b,by rwa [←ha],by rw [←ha,←hb]⟩

theorem tuple_inj_meas (m : ℕ) :
    MeasurableSet {v : Fin m → Labels | Function.Injective v} := by
  have h : {v : Fin m → Labels | Function.Injective v} =
      {v | ∀ i j, v i = v j → i = j} := by
    ext v
    exact ⟨fun f _ _ h => f h,fun f {_ _} => f _ _⟩
  rw [h]
  exact mAll fun i => mAll fun j =>
    mImp (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)) (mConst _)

variable (R : (Fin (n+1) → Labels) → Rows T n D) (hR : Measurable R)
    (hm : Measurable (fun p : D × D => p.1*p.2)) (hi : Measurable (fun x : D => x⁻¹))

include hR hm hi

theorem fixed_total (L : List (Piece T n m)) :
    Measurable (fun v => total (readRows T n D R) v L) := by
  induction L with
  | nil => exact measurable_const
  | cons p L ih =>
    exact hm.comp ((p.cost_measurable R hR hm hi).val.prodMk ih)

variable (hBound : ∀ (G : Type) [Group G], Models T G → centralLayer G (n+1) = ⊥)
include hBound

local notation "Ω" => readers T ℵ₀ (readRows T n D R)

theorem measured_distinct (w : Local T ℵ₀ m) {U : Set D} (hU : MeasurableSet U) :
    MeasurableSet {v : Fin m → Labels | Function.Injective v ∧
      ∃ d ∈ U, lookup Ω (expand T ℵ₀ v w) = some d} := by
  have : Countable (Local T ℵ₀ m) := countable_local T m
  let H := readRows T n D R
  have he : {v : Fin m → Labels | Function.Injective v ∧
      ∃ d ∈ U, lookup Ω (expand T ℵ₀ v w) = some d} =
      {v | Function.Injective v ∧ ∃ L : List (Piece T n m),
        pieces L = w ∧ goodList H v L ∧ total H v L ∈ U} := by
    ext v
    constructor
    · rintro ⟨hv,d,hd,hval⟩
      obtain ⟨L,hL,hok,ht⟩ := (list_test H (hBound _ (relativelyFree_models T _)) hv w d).mp
        ((lookup_iff _ _ _).mp hval)
      exact ⟨hv,L,hL,hok,ht.symm ▸ hd⟩
    · rintro ⟨hv,L,hL,hok,ht⟩
      exact ⟨hv,_,ht,(lookup_iff _ _ _).mpr ((list_test H (hBound _ (relativelyFree_models T _))
        hv w _).mpr ⟨L,hL,hok,rfl⟩)⟩
  rw [he]
  refine mAnd (tuple_inj_meas _) (mExists fun L => mAnd (mConst _) (mAnd ?_
    (fixed_total R hR hm hi L hU)))
  exact mAll fun p => mImp (mConst _) (p.cost_measurable R hR hm hi).bit

theorem measured_values (w : Local T ℵ₀ m) {U : Set D} (hU : MeasurableSet U) :
    MeasurableSet {v : Fin m → Labels | ∃ d ∈ U, lookup Ω (expand T ℵ₀ v w) = some d} := by
  have he : {v : Fin m → Labels | ∃ d ∈ U, lookup Ω (expand T ℵ₀ v w) = some d} =
      {v | ∃ (l : ℕ) (a : Fin l → Fin m) (b : Fin m → Fin l),
        ((v ∘ a) ∘ b = v) ∧ Function.Injective (v ∘ a) ∧
        ∃ d ∈ U, lookup Ω (expand T ℵ₀ (v ∘ a) (expand T ℵ₀ b w)) = some d} := by
    ext v
    constructor
    · intro hv
      obtain ⟨l,a,b,hj,he⟩ := tuple_reduce v
      refine ⟨l,a,b,he,hj,?_⟩
      rwa [expand_comp,he]
    · rintro ⟨l,a,b,he,_,hv⟩
      rwa [expand_comp,he] at hv
  rw [he]
  refine mExists fun l => mExists fun a => mExists fun b => mAnd ?_ ?_
  · exact measurableSet_eq_fun (Measurable.of_eval fun i => measurable_pi_apply (a (b i))) measurable_id
  · have h : Measurable (fun v : Fin m → Labels => v ∘ a) :=
      Measurable.of_eval fun i => measurable_pi_apply (a i)
    exact h (measured_distinct R hR hm hi hBound (expand T ℵ₀ b w) hU)

theorem lookup_measurable (x : Local T ℵ₀ m) :
    MeasOpt (fun v : Fin m → Labels => lookup Ω (expand T ℵ₀ v x)) := by
  let f := fun v : Fin m → Labels => lookup Ω (expand T ℵ₀ v x)
  have hb : MeasurableSet {v | f v ≠ none} := by
    have e : {v | f v ≠ none} = {v | ∃ d ∈ Set.univ, f v = some d} := by
      ext v
      cases h : f v <;> simp [h]
    rw [e]
    exact measured_values R hR hm hi hBound x MeasurableSet.univ
  refine ⟨hb,?_⟩
  intro U hU
  have e : (fun v => (f v).getD 1) ⁻¹' U =
      {v | ∃ d ∈ U, f v = some d} ∪ ({v | f v ≠ none}ᶜ ∩ {_v | (1 : D) ∈ U}) := by
    ext v
    cases h : f v <;> simp [h]
  exact e.symm ▸ ((measured_values R hR hm hi hBound x hU).union (hb.compl.inter (mConst _)))

#print axioms lookup_measurable
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end


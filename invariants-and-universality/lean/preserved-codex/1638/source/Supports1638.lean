import ExactTransfer1631
import IU1637Cohen

/-! §16.3.8. Counting the actual retained conditions and supported
ordinal names by exact transfer on the retained suborder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
universe u
open Cardinal Set EastonGround IU1637Cohen IU1631 IU1632
variable {θ κ : Cardinal.{u}} {X : Type u} {T : Set X} {S : Set (Word ℵ₀ θ)}

theorem cohenCC (θ : Cardinal.{u}) : CohenCC ℵ₀ θ :=
  cohenCC_of_power isRegular_aleph0 (powerlt_aleph0 le_rfl).le

theorem retained_cc (T : Set X) :
    DeltaCount.ChainCondition (Order.succ ℵ₀)
      (@SparseNames.Compatible (Retained ℵ₀ T) _) := by
  apply DeltaCount.cc_of_stage
  intro f
  obtain ⟨i, j, hij, p, hi, hj⟩ := DeltaCount.stage_of_cc
    (chainCondition (X := X) isRegular_aleph0 (powerlt_aleph0 le_rfl).le)
    (fun p => ⟨p, le_rfl, le_rfl⟩) (fun i => (f i).val)
  exact ⟨i, j, hij, project T p, (project_le_iff _ _).2 hi, (project_le_iff _ _).2 hj⟩

theorem retained_coords_le (hκ : ℵ₀ ≤ κ) (hT : #T ≤ κ) :
    #(Retained ℵ₀ T) ≤ κ := by
  let V : Set (X × Bool) := T ×ˢ Set.univ
  have hV : #V ≤ κ := by
    let f (x : V) : T × ULift.{u} Bool := (⟨x.val.1, x.property.1⟩, ⟨x.val.2⟩)
    have hi : Function.Injective f :=
      fun _ _ e => Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) e)
        (congrArg (fun z => z.2.down) e))
    have hb : #(ULift.{u} Bool) ≤ κ :=
      (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans hκ
    refine (mk_le_of_injective hi).trans ?_
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hT hb).trans_eq (mul_eq_self hκ)
  have hs (p : Cond ℵ₀ X) : #p.graph < ℵ₀ := by
    let f (x : p.graph) : dom p := ⟨x.val.1, ⟨x.val, x.property, rfl⟩⟩
    have hi : Function.Injective f := by
      rintro ⟨⟨x,b⟩, hb⟩ ⟨⟨y,c⟩, hc⟩ e
      have exy : x = y := congrArg Subtype.val e
      subst y
      exact Subtype.ext (Prod.ext rfl (p.functional hb hc))
    exact (mk_le_of_injective hi).trans_lt p.small
  let tag (p : Retained ℵ₀ T) : {A : Set (X × Bool) // A ⊆ V ∧ #A < ℵ₀} :=
    ⟨p.val.graph, fun a ha => ⟨p.property ⟨a, ha, rfl⟩, mem_univ _⟩, hs p.val⟩
  have hi : Function.Injective tag := fun _ _ e =>
    Subtype.ext (graph_ext (congrArg Subtype.val e))
  exact (mk_le_of_injective hi).trans
    (DeltaCount.small_subsets_in_card_le V hκ hκ hV (powerlt_aleph0 hκ).le)

theorem retained_le (hκ : ℵ₀ ≤ κ) (hS : #S ≤ κ) :
    #(Retained ℵ₀ (coords S)) ≤ κ := by
  apply retained_coords_le hκ
  have hsub : coords S ⊆ S ×ˢ (Set.univ : Set (Carrier ℵ₀)) :=
    fun _ h => ⟨h, mem_univ _⟩
  refine (mk_le_mk_of_subset hsub).trans ?_
  rw [mk_setProd, mk_univ, show #(Carrier ℵ₀) = ℵ₀ from mk_ord_toType _]
  exact (mul_le_mul' hS hκ).trans_eq (mul_eq_self hκ)

/-- Restriction to the retained order. The trace is already regular
because every retained strengthening lifts along the projection. -/
def retainedTruth (T : Set X) (b : PosetRO (Cond ℵ₀ X)) : PosetRO (Retained ℵ₀ T) := by
  let U : LowerSet (Retained ℵ₀ T) :=
    ⟨{q | condition q.val ≤ b}, fun {r q} h hr =>
      (condition_mono (show q.val ≤ r.val from h)).trans hr⟩
  refine ⟨U, le_antisymm ?_ le_compl_compl⟩
  intro q h
  apply (condition_le_iff _ b).2
  apply (regularize_roSet b _).1
  intro p hp
  obtain ⟨r, hr, hb⟩ := (lower_mem_double U q).1 h _ ((project_le_iff p q).2 hp)
  obtain ⟨t, ht, htr, _⟩ := lift_refinement le_rfl p r hr
  exact ⟨t, ht, (condition_le_iff _ b).1 ((condition_mono htr).trans hb)⟩

theorem retainedTruth_at (b : PosetRO (Cond ℵ₀ X)) (q : Retained ℵ₀ T) :
    q ∈ roSet (retainedTruth T b) ↔ condition q.val ≤ b := Iff.rfl

/-- A partition of the full completion supported on T is a partition
in the smaller completion, with the identical set of possible labels. -/
def retainedIndex {K : Type u} (a : Index (PosetRO (Cond ℵ₀ X)) K)
    (ha : ∀ i, Supported T (a.piece i)) : Index (PosetRO (Retained ℵ₀ T)) K where
  piece i := retainedTruth T (a.piece i)
  total := by
    apply eq_top_of_all_roSet
    intro q
    apply (roSet_iSup_any _ _).2
    intro r _
    obtain ⟨p, hp, i, hi⟩ := condition_choose (p := r.val) (D := a.piece)
      (le_top.trans a.total.ge)
    exact ⟨project T p, (project_le_iff _ r).2 hp, i,
      (retainedTruth_at _ _).2 (ha i p hi)⟩
  apart := by
    intro i j hij
    apply disjoint_iff_inf_le.2
    intro q h
    have hi := (retainedTruth_at _ _).1 ((roSet_inf _ _ q).1 h).1
    have hj := (retainedTruth_at _ _).1 ((roSet_inf _ _ q).1 h).2
    exact (positive q.val (bot_unique ((le_inf hi hj).trans (a.apart hij).le_bot))).elim

theorem retainedIndex_injective {K : Type u} (T : Set X) :
    Function.Injective (fun a : {a : Index (PosetRO (Cond ℵ₀ X)) K //
      ∀ i, Supported T (a.piece i)} => retainedIndex a.val a.property) := by
  intro a b e
  apply Subtype.ext
  apply partition_rigid
  intro i p hp
  have ha : project T p ∈ roSet ((retainedIndex a.val a.property).piece i) :=
    (retainedTruth_at _ _).2 (a.property i p ((condition_le_iff _ _).2 hp))
  change retainedIndex a.val a.property = retainedIndex b.val b.property at e
  rw [e] at ha
  exact (condition_le_iff p _).1
    ((condition_mono (weaken T p)).trans ((retainedTruth_at _ _).1 ha))

theorem retained_transfer (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hS : #S ≤ κ) :
    Result (PosetRO (Retained ℵ₀ (coords S))) κ := by
  let : Nonempty (Retained ℵ₀ (coords S)) := ⟨project _ (blank le_rfl)⟩
  refine (exactTransfer κ hκ).2 _ (retained_cc _) ?_ hp
  exact ⟨Set.univ, mk_univ.trans_le (retained_le hκ hS), fun p => ⟨p, le_rfl, mem_univ _⟩⟩

theorem names_le (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hS : #S ≤ κ) :
    #{a : Index (PosetRO (Cohen ℵ₀ θ)) (Color κ) //
      ∀ i, Supported (coords S) (a.piece i)} ≤ κ :=
  (mk_le_of_injective (retainedIndex_injective (coords S))).trans_eq
    (retained_transfer hκ hp hS).count

section Palette
variable {B K J : Type u} [CompleteBooleanAlgebra B]

/-- Change the palette by taking joins on the fibres. -/
def recolorIndex (f : K → J) (a : Index B K) : Index B J where
  piece j := ⨆ k : {k : K // f k = j}, a.piece k.val
  total := top_unique (a.total.ge.trans (iSup_le fun k =>
    le_iSup_of_le (f k) (le_iSup_of_le ⟨k,rfl⟩ le_rfl)))
  apart := by
    intro i j hij
    refine iSup_disjoint_iff.2 fun k => disjoint_iSup_iff.2 fun l => a.apart ?_
    exact fun e => hij (k.property.symm.trans ((congrArg f e).trans l.property))

theorem recolorIndex_injective {f : K → J} (hf : Function.Injective f) :
    Function.Injective (recolorIndex (B := B) f) := by
  intro a b e
  apply partition_rigid
  intro i
  have h : a.piece i ≤ (recolorIndex f a).piece (f i) := le_iSup_of_le ⟨i, rfl⟩ le_rfl
  rw [e] at h
  exact h.trans (iSup_le fun j => (congrArg b.piece (hf j.property)).le)

theorem names_le_of_mk (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hS : #S ≤ κ)
    (hK : #K ≤ κ) :
    #{a : Index (PosetRO (Cohen ℵ₀ θ)) K //
      ∀ i, Supported (coords S) (a.piece i)} ≤ κ := by
  obtain ⟨f⟩ := (Cardinal.le_def K (Color κ)).mp (hK.trans_eq (mk_ord_toType κ).symm)
  refine (mk_le_of_injective (retainedIndex_injective (K := K) (coords S))).trans ?_
  exact (mk_le_of_injective (recolorIndex_injective f.injective)).trans_eq
    (retained_transfer hκ hp hS).count

theorem names_nonempty (S : Set (Word ℵ₀ θ)) {K : Type u} [Nonempty K] :
    Nonempty {a : Index (PosetRO (Cohen ℵ₀ θ)) K //
      ∀ i, Supported (coords S) (a.piece i)} := by
  let a : Index (PosetRO (Cohen ℵ₀ θ)) PUnit.{u+1} :=
    ⟨fun _ => ⊤, top_unique (le_iSup (fun _ : PUnit.{u+1} => (⊤ : PosetRO (Cohen ℵ₀ θ))) PUnit.unit),
      fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  exact ⟨recolorIndex (fun _ => Classical.arbitrary K) a,
    fun _ => Supported.iSup le_rfl (fun _ _ _ => le_top)⟩

end Palette
end IU1638
end

#print axioms IU1638.cohenCC
#print axioms IU1638.retained_le
#print axioms IU1638.retained_transfer
#print axioms IU1638.names_le

#print axioms IU1638.names_le_of_mk
#print axioms IU1638.names_nonempty

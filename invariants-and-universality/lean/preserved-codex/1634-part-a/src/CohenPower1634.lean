import Cohen1634

/-! §16.3.4. Exact name counts for the two Cohen endings. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1634
open Cardinal EastonGround EastonBV EastonBV.Name IU1631 IU1632 IU1637Cohen
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

/-- Exact cardinality of the full power set in the extension. The first
clause tests every name, including subsets typed only on a Boolean piece.
The size predicates quantify over all named covering graphs. -/
def Power (B : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) : Prop :=
  ∃ E : Name B, (∀ x : Name B, mem x E = sub x (check (ordPreset a.ord))) ∧
    Raw.smallValue E κ = ⊤ ∧ ∀ μ : Cardinal.{u}, μ < κ → Raw.smallValue E μ = ⊥

/-- The W-name for the subset given by Boolean membership coefficients. -/
def bitsName (f : Color a → B) : Name B :=
  .sup (Color a) (fun i => check (ordLabel a.ord i)) f

theorem bitsName_mem (f : Color a → B) (i : Color a) :
    mem (check (ordLabel a.ord i)) (bitsName f) = f i := by
  classical
  refine le_antisymm (iSup_le fun j => ?_) (entry_mem (bitsName f) i)
  change Color a at j
  change f j ⊓ beq (check (ordLabel a.ord i)) (check (ordLabel a.ord j)) ≤ f i
  by_cases e : i = j
  · subst j
    exact inf_le_left
  · rw [check_beq, ite_eq_right (fun h => e (ordLabel_inj _ _ _ h)), inf_bot_eq]
    exact bot_le

theorem bitsName_sub (f : Color a → B) :
    sub (bitsName f) (check (ordPreset a.ord)) = ⊤ := by
  refine top_unique (le_iInf fun i => le_himp_iff.mpr ?_)
  exact le_top.trans (checkedRoster_mem_at a.ord i).ge

theorem bitsName_eq (f g : Color a → B) :
    beq (bitsName f) (bitsName g) = ⨅ i, (f i ⇨ g i) ⊓ (g i ⇨ f i) := by
  rw [beq_iff, iInf_inf_eq]
  have h (u v : Color a → B) : sub (bitsName u) (bitsName v) = ⨅ i, u i ⇨ v i := by
    change (⨅ i, u i ⇨ mem (check (ordLabel a.ord i)) (bitsName v)) = _
    simp only [bitsName_mem]
  rw [h,h]

/-- A ground list of coefficient vectors gives a named covering graph.
For each locally typed subset the normalization theorem gives the required
entry on the original Boolean piece. -/
theorem power_upper (hκ : ℵ₀ ≤ κ) (hcount : #B ^ a ≤ κ) :
    ∃ E : Name B, (∀ x : Name B, mem x E = sub x (check (ordPreset a.ord))) ∧
      Raw.smallValue E κ = ⊤ := by
  have h : #(Color a → B) ≤ #(Color κ) := by
    simp only [Color, mk_arrow, lift_id, mk_ord_toType]
    exact hcount
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let f (i : Color κ) := bitsName (Function.invFun e i)
  refine ⟨namedFamilyValues f, fun x => ?_, range_small f (zeroColor hκ)⟩
  rw [range_mem]
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · have hs : beq x (f i) ≤ sub x (f i) := by rw [beq_iff]; exact inf_le_left
    refine le_iInf fun j => le_himp_iff.mpr ((sub_apply hs j).trans ?_)
    have hu : (⊤ : B) ≤ sub (f i) (check (ordPreset a.ord)) := (bitsName_sub _).ge
    simpa only [top_inf_eq] using mem_congr_set (z := x.item j) hu
  · let g (j : Color a) := mem (check (ordLabel a.ord j)) x
    refine le_iSup_of_le (e g) ?_
    unfold f
    rw [Function.leftInverse_invFun e.injective g]
    have hnorm := normalize_check_subset (ordPreset a.ord)
      (le_refl (sub x (check (ordPreset a.ord))))
    rw [check_ordPreset] at hnorm ⊢
    exact hnorm

/-- At one place of a named list, values with zero pairwise equality
can appear only on an antichain of positive Boolean pieces. -/
private theorem count_matches {I : Type u} {ρ : Cardinal.{u}}
    (hcc : ∀ A : Set B, IsAntichainBV A → #A ≤ ρ) (f : I → Name B)
    (hne : ∀ i j, i ≠ j → beq (f i) (f j) = ⊥) (x : Name B) :
    #{i : I | ⊥ < beq (f i) x} ≤ ρ := by
  let D := {i : I | ⊥ < beq (f i) x}
  let b (i : I) := beq (f i) x
  have hdis (i j : I) (hij : i ≠ j) : Disjoint (b i) (b j) := by
    apply disjoint_iff.mpr
    unfold b
    rw [beq_symm (f j) x]
    exact bot_unique ((beq_trans _ _ _).trans_eq (hne i j hij))
  have hi : Set.InjOn b D := by
    intro i hi j _ e
    by_contra h
    have hd := hdis i j h
    rw [← e, disjoint_self] at hd
    exact (show ⊥ < b i from hi).ne' hd
  rw [← mk_image_eq_of_injOn _ _ hi]
  apply hcc
  constructor
  · rintro ⟨i,hi,e⟩
    exact (show ⊥ < b i from hi).ne' e
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ h
    exact hdis i j (fun e => h (congrArg b e))

/-- The graph enumeration theorem and an antichain bound exclude
all shorter lists, including those under a local condition. -/
theorem power_lower {I : Type u} {ρ : Cardinal.{u}}
    (hcc : ∀ A : Set B, IsAntichainBV A → #A ≤ ρ) (hρ : ℵ₀ ≤ ρ) (hk : ρ < κ)
    (f : I → Color a → B) (hi : #I = κ)
    (hne : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥)
    (E : Name B) (hE : ∀ x, mem x E = sub x (check (ordPreset a.ord)))
    (μ : Cardinal.{u}) (hμ : μ < κ) : Raw.smallValue E μ = ⊥ := by
  by_contra hn
  have hp : ⊥ < Raw.smallValue E μ := bot_lt_iff_ne_bot.mpr hn
  obtain ⟨e,_,hc⟩ := Raw.enumerate hp le_rfl
  let g (i : I) := bitsName (f i)
  let T (j : Color μ) := {i : I | ⊥ < beq (g i) (e j)}
  have hT (j : Color μ) : #(T j) ≤ ρ := count_matches hcc g hne (e j)
  have hs : (Set.univ : Set I) ⊆ ⋃ j : Color μ, T j := by
    intro i _
    have hx := hc (bitsName (f i))
    rw [hE, bitsName_sub, inf_top_eq] at hx
    obtain ⟨j,hj⟩ := positivePiece hp hx
    exact Set.mem_iUnion.mpr ⟨j,hj.trans_le inf_le_right⟩
  have hsmall : #(⋃ j : Color μ, T j) < κ :=
    (mk_iUnion_le T).trans_lt ((mul_le_max _ _).trans_lt
      (max_lt (max_lt ((mk_ord_toType μ).trans_lt hμ) ((ciSup_le' hT).trans_lt hk)) (hρ.trans_lt hk)))
  have hbad := (mk_le_mk_of_subset hs).trans_lt hsmall
  rw [mk_univ,hi] at hbad
  exact (lt_irrefl _) hbad

theorem power_exact {I : Type u} (hcc : CCC B) (hκ : ℵ₀ < κ) (hcount : #B ^ a ≤ κ)
    (f : I → Color a → B) (hi : #I = κ)
    (hne : ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥) :
    Power B a κ := by
  obtain ⟨E,hE,he⟩ := power_upper hκ.le hcount
  exact ⟨E,hE,he,power_lower (fun A hA => (hcc A hA).le_aleph0) le_rfl hκ f hi hne E hE⟩

/-- One fresh real per column and the exact transfer size estimate. -/
theorem add_continuum (hκ : ℵ₀ < κ) (hp : κ ^ ℵ₀ = κ) :
    Power (PosetRO (Add κ)) ℵ₀ κ := by
  have hcount : #(PosetRO (Add κ)) ^ ℵ₀ ≤ κ :=
    (power_le_power_right (add_transfer hκ.le hp).size).trans_eq hp
  refine power_exact (add_ro_ccc κ) hκ hcount (fun i n => bit ℵ₀ (i,n))
    (mk_ord_toType κ) (fun i j hij => ?_)
  rw [bitsName_eq]
  exact add_distinct i j hij

/-- The higher power keeps its ground value. All ground subsets yield
pairwise distinct names and the new coefficient vectors still fit. -/
theorem add_higher (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (ha : ℵ₀ ≤ a) (hk : κ ≤ 2 ^ a) :
    Power (PosetRO (Add κ)) a (2 ^ a) := by
  classical
  let B' := PosetRO (Add κ)
  have hcount : #B' ^ a ≤ 2 ^ a := by
    refine (power_le_power_right ((add_transfer hκ hp).size.trans hk)).trans ?_
    rw [← power_mul,mul_eq_self ha]
  let f (s : Set (Color a)) (i : Color a) : B' := if i ∈ s then ⊤ else ⊥
  have hsize : #(Set (Color a)) = 2 ^ a := by rw [mk_set, mk_ord_toType]
  refine power_exact (add_ro_ccc κ) (ha.trans_lt (cantor a)) hcount f hsize ?_
  intro s t hst
  obtain ⟨i,hi⟩ := Set.ext_iff.not.mp hst |> not_forall.mp
  rw [bitsName_eq]
  refine bot_unique ((iInf_le _ i).trans ?_)
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun h => hi (iff_of_true hs h)
    simp [f,hs,ht]
  · have ht : i ∈ t := Classical.byContradiction fun h => hi (iff_of_false hs h)
    simp [f,hs,ht]

/-- At countable cofinality use finite closure, and at every larger
regular bound use ccc. The public graph criterion handles singular μ. -/
theorem add_preserved (κ μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) :
    (cardinalCollapseTruth μ : PosetRO (Add κ)) = ⊥ := by
  have hpr {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
      Protects (Add κ) (DeltaCount.Stage ψ) ρ := by
    rcases le_or_gt ψ ℵ₀ with h | h
    · exact Protects.of_closedBelow hψ hρψ (hρψ.trans_le h) (closedBelow isRegular_aleph0)
    · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono (add_ccc κ) (Order.succ_le_of_lt h))
  let A : Name (PosetRO (Add κ)) := check (ordPreset μ.ord)
  let R (J : Name (PosetRO (Add κ))) := ⨆ G : Name (PosetRO (Add κ)),
    SetFormula.bankFunctionTruth A J G ⊓ SetFormula.bankCoverageTruth A J G
  have hr : ∀ x y, beq x y ⊓ R x ≤ R y := by
    intro x y
    unfold R
    rw [inf_iSup_eq]
    exact iSup_mono fun G => predicate_inf (functionalGraph_domain_congr A G)
      (coversGraph_domain_congr A G) x y
  change allNameSome A R = ⊥
  rw [allNameSome_checkOrdinal μ.ord R hr]
  exact bot_unique (iSup_le fun i => iSup_le fun G =>
    (noInfiniteCardinalCollapse_of_regularCofinalGraph (P := Add κ)
      (fun hψ hρψ => hpr hψ hρψ) hμ i.toOrd.property G).le)

end IU1634
end

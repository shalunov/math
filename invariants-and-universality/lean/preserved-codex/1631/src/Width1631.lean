import IUPrintedSmallForcing1771
import Antichain1631

/-! §16.3.1. Counting independent assignments and transferring the public
chain-condition theorem to arbitrary complete Boolean algebras. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace IU1631
open Cardinal Order Set IU1632 EastonBV EastonBV.Name EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- Two colors suffice to recover every Boolean value. -/
theorem size_le (hκ : ℵ₀ ≤ κ) (h : #(Index B κ.ord.ToType) = κ) : #B ≤ κ := by
  classical
  let : Nonempty κ.ord.ToType := nonempty_ord_toType (aleph0_pos.trans_le hκ).ne'
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  let i := Classical.arbitrary κ.ord.ToType
  obtain ⟨j,hj⟩ := exists_gt i
  suffices Function.Surjective (fun a : Index B κ.ord.ToType => a.piece i) from
    (mk_le_of_surjective this).trans_eq h
  intro b
  let f (x : κ.ord.ToType) := if x = i then b else bᶜ
  have hf : (⊤ : B) ≤ ⨆ x, f x := by
    rw [← sup_compl_eq_top (x := b)]
    exact sup_le (le_iSup_of_le i (by simp [f])) (le_iSup_of_le j (by simp [f,hj.ne']))
  obtain ⟨a, ha⟩ := Index.select f hf
  simp only [top_inf_eq] at ha
  refine ⟨a, le_antisymm (by simpa only [f,ite_eq_left rfl] using ha i) ?_⟩
  calc
    b = ⨆ x, b ⊓ a.piece x := by rw [← inf_iSup_eq,a.total,inf_top_eq]
    _ ≤ a.piece i := by
      apply iSup_le
      intro x
      by_cases e : x = i
      · subst x
        exact inf_le_right
      · have hx : a.piece x ≤ bᶜ := by simpa only [f,ite_eq_right e] using ha x
        exact ((inf_le_inf_left b hx).trans_eq inf_compl_eq_bot).trans bot_le

/-- Encode a completely independent color assignment on A. A need not be
maximal. Totalization only adds the unused remainder to a default color. -/
private theorem extendAssignment (hκ : ℵ₀ ≤ κ) (A : Set B)
    (hA : IsAntichainBV A) (f : A → κ.ord.ToType) :
    ∃ a : Index B κ.ord.ToType, ∀ x : A, x.val ≤ a.piece (f x) := by
  let g (i : κ.ord.ToType) := ⨆ x : {x : A // f x = i}, x.val.val
  have hdisj (i j) (hne : i ≠ j) : Disjoint (g i) (g j) := by
    apply iSup_disjoint_iff.2
    intro x
    apply disjoint_iSup_iff.2
    intro y
    apply hA.2 _ x.val.property _ y.val.property
    intro he
    exact hne (x.property.symm.trans ((congrArg f (Subtype.ext he)).trans y.property))
  obtain ⟨d⟩ := nonempty_ord_toType (aleph0_pos.trans_le hκ).ne'
  obtain ⟨p,ht,hd,hle⟩ := totalize_partial d g hdisj
  exact ⟨⟨p, ht, fun {_ _} e => hd _ _ e⟩,
    fun x => (le_iSup (fun y : {y : A // f y = f x} => y.val.val) ⟨x,rfl⟩).trans (hle _)⟩

theorem power_of_antichain (hκ : ℵ₀ ≤ κ) (h : #(Index B κ.ord.ToType) = κ)
    (A : Set B) (hA : IsAntichainBV A) (hne : A.Nonempty) : κ ^ #A = κ := by
  choose a ha using extendAssignment hκ A hA
  have hinj : Function.Injective a := by
    intro f g e
    funext x
    by_contra hne'
    have hfg := ha f x
    rw [e] at hfg
    have hx := ((a g).apart hne').mono hfg (ha g x)
    exact hA.1 ((disjoint_self.mp hx) ▸ x.property)
  have hcount := (mk_le_of_injective hinj).trans_eq h
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType] at hcount
  exact hcount.antisymm (self_le_power _ (Cardinal.one_le_iff_ne_zero.2
    (mk_ne_zero_iff.2 hne.to_subtype)))

/-- König's strict inequality gives the cofinality bound even for singular κ. -/
theorem width (hκ : ℵ₀ ≤ κ) (h : #(Index B κ.ord.ToType) = κ)
    (A : Set B) (hA : IsAntichainBV A) : #A < κ.ord.cof := by
  rcases A.eq_empty_or_nonempty with he | hne
  · rw [he,mk_eq_zero]
    exact (isRegular_cof (isSuccLimit_ord hκ)).pos
  by_contra! hle
  exact (lt_power_cof_ord hκ).not_ge ((power_le_power_left
    (aleph0_pos.trans_le hκ).ne' hle).trans_eq (power_of_antichain hκ h A hA hne))

private abbrev Positive (B : Type u) [CompleteBooleanAlgebra B] := {p : B // p ≠ ⊥}

private theorem cone_cc (hκ : ℵ₀ ≤ κ) (h : #(Index B κ.ord.ToType) = κ) :
    DeltaCount.ChainCondition κ.ord.cof (@SparseNames.Compatible (Positive B) _) := by
  intro S hS
  let v (p : S) : B := p.val.val
  have hv : Function.Injective v := fun _ _ e => Subtype.ext (Subtype.ext e)
  rw [← mk_range_eq v hv]
  apply width hκ h
  constructor
  · rintro ⟨p,hp⟩
    exact p.val.property hp
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ hpq
    rw [disjoint_iff]
    by_contra he
    exact hS _ p.property _ q.property (fun e => hpq (congrArg Subtype.val e))
      ⟨⟨_, he⟩, inf_le_left, inf_le_right⟩

/-- Realize B as the regular open completion of its forcing order. -/
private def below (b : B) : LowerSet (Positive B) :=
  ⟨{p | p.val ≤ b}, fun _ _ h hp => le_trans h hp⟩

private theorem below_compl (b : B) : (below b)ᶜ = below bᶜ := by
  ext p
  change p ∈ (below b)ᶜ ↔ p ∈ below bᶜ
  rw [lower_mem_hnot]
  change (∀ q : Positive B, q ≤ p → ¬q.val ≤ b) ↔ p.val ≤ bᶜ
  rw [le_compl_iff_disjoint_right,disjoint_iff]
  constructor
  · intro h
    by_contra hn
    exact h ⟨_,hn⟩ inf_le_left inf_le_right
  · intro he q hqp hqb
    exact q.property (bot_unique ((le_inf hqp hqb).trans_eq he))

private def toRO (b : B) : PosetRO (Positive B) :=
  ⟨below b, by rw [Heyting.IsRegular,below_compl,below_compl,compl_compl]⟩

private def fromRO (R : PosetRO (Positive B)) : B := ⨆ p : roSet R, p.val.val

private theorem from_to (b : B) : fromRO (toRO b) = b := by
  apply le_antisymm (iSup_le fun p => p.property)
  by_cases h : b = ⊥
  · exact h.le.trans bot_le
  · exact le_iSup (fun p : roSet (toRO b) => p.val.val) ⟨⟨b,h⟩,le_rfl⟩

private theorem to_from (R : PosetRO (Positive B)) : toRO (fromRO R) = R := by
  apply le_antisymm
  · intro p hp
    apply (regularize_roSet R p).1
    intro q hq
    have hle : q.val ≤ fromRO R := le_trans hq hp
    unfold fromRO at hle
    have hne : (⨆ r : roSet R, q.val ⊓ r.val.val) ≠ ⊥ := by
      rw [← inf_iSup_eq,inf_eq_left.mpr hle]
      exact q.property
    rw [ne_eq,iSup_eq_bot] at hne
    obtain ⟨r,hr⟩ := not_forall.mp hne
    exact ⟨⟨_,hr⟩,inf_le_left,(R : LowerSet (Positive B)).lower inf_le_right r.property⟩
  · intro p hp
    exact le_iSup (fun r : roSet R => r.val.val) ⟨p,hp⟩

private def coneIso (B : Type u) [CompleteBooleanAlgebra B] : B ≃o PosetRO (Positive B) where
  toFun := toRO
  invFun := fromRO
  left_inv := from_to
  right_inv := to_from
  map_rel_iff' := by
    intro b c
    constructor
    · intro h
      by_cases e : b = ⊥
      · exact e.le.trans bot_le
      · exact h (show (⟨b,e⟩ : Positive B) ∈ below b from le_rfl)
    · exact fun h _ hp => le_trans hp h

section Transport
variable {C : Type u} [CompleteBooleanAlgebra C] (e : B ≃o C)

private theorem move_empty : mapWeights e empty = empty := by
  simp only [empty,mapWeights]
  congr 1 <;> funext i <;> cases i

private theorem move_insert (x y : Name B) :
    mapWeights e (insertTop x y) = insertTop (mapWeights e x) (mapWeights e y) := by
  cases y
  simp only [mapWeights,insertTop,idx,item,weight]
  congr 1 <;> funext i <;> cases i <;> simp only [Option.elim,e.map_top]

private theorem move_pair (x y : Name B) : mapWeights e (pair x y) = pair (mapWeights e x) (mapWeights e y) := by
  simp only [pair,move_insert,move_empty]

private theorem transport_imp (x y : B) : e (x ⇨ y) = e x ⇨ e y := by
  apply eq_of_forall_le_iff
  intro z
  obtain ⟨w,rfl⟩ := e.surjective z
  rw [e.le_iff_le,le_himp_iff,le_himp_iff,← e.map_inf,e.le_iff_le]

private theorem move_function (A J G : Name B) :
    e (SetFormula.bankFunctionTruth A J G) =
      SetFormula.bankFunctionTruth (mapWeights e A) (mapWeights e J) (mapWeights e G) := by
  unfold SetFormula.bankFunctionTruth
  rw [e.map_iInf,← (mapWeights_surjective e).iInf_comp]
  apply iInf_congr
  intro i
  rw [transport_imp,← mapWeights_mem,e.map_iInf,← (mapWeights_surjective e).iInf_comp]
  congr 1
  apply iInf_congr
  intro a
  rw [transport_imp,← mapWeights_mem,e.map_iInf,← (mapWeights_surjective e).iInf_comp]
  congr 1
  apply iInf_congr
  intro b
  simp only [transport_imp,← mapWeights_mem,e.map_inf,← mapWeights_beq,move_pair]

private theorem move_coverage (A J G : Name B) :
    e (SetFormula.bankCoverageTruth A J G) =
      SetFormula.bankCoverageTruth (mapWeights e A) (mapWeights e J) (mapWeights e G) := by
  unfold SetFormula.bankCoverageTruth
  rw [e.map_iInf,← (mapWeights_surjective e).iInf_comp]
  apply iInf_congr
  intro a
  rw [transport_imp,← mapWeights_mem,e.map_iSup,← (mapWeights_surjective e).iSup_comp]
  simp only [e.map_inf,← mapWeights_mem,move_pair]

private theorem move_collapse (μ : Cardinal.{u}) :
    e (cardinalCollapseTruth μ) = cardinalCollapseTruth μ := by
  unfold cardinalCollapseTruth allNameSome
  dsimp only
  rw [e.map_iSup,← (mapWeights_surjective e).iSup_comp]
  apply iSup_congr
  intro J
  rw [e.map_inf,← mapWeights_mem,mapWeights_check,e.map_iSup,← (mapWeights_surjective e).iSup_comp]
  simp only [e.map_inf,move_function,move_coverage,mapWeights_check]

end Transport

/-- A shorter domain has size below a regular ψ between cf κ and κ.
In the singular case ψ may depend on the domain. -/
private theorem choose_regular (hκ : ℵ₀ ≤ κ) {d : Ordinal.{u}} (hd : d < κ.ord) :
    ∃ ψ : Cardinal.{u}, ψ.IsRegular ∧ #d.ToType < ψ ∧ κ.ord.cof ≤ ψ ∧ ψ ≤ κ := by
  by_cases h : #d.ToType < κ.ord.cof
  · exact ⟨κ.ord.cof, isRegular_cof (isSuccLimit_ord hκ), h, le_rfl, Ordinal.cof_ord_le κ⟩
  have hle := le_of_not_gt h
  have hinf := (isRegular_cof (isSuccLimit_ord hκ)).aleph0_le.trans hle
  exact ⟨succ #d.ToType, isRegular_succ hinf, lt_succ _, hle.trans (le_succ _),
    succ_le_of_lt ((mk_toType d).trans_lt (lt_ord.mp hd))⟩

/-- The cofinality chain condition supplies the missing endpoint κ itself.
The graph name may be a partial function and its domain a variable name. -/
private theorem no_collapse_at {P : Type u} [Preorder P] (hκ : ℵ₀ ≤ κ)
    (cc : DeltaCount.ChainCondition κ.ord.cof (@SparseNames.Compatible P _)) :
    (cardinalCollapseTruth κ : PosetRO P) = ⊥ := by
  let A : Name (PosetRO P) := check (ordPreset κ.ord)
  apply bot_unique
  apply iSup_le
  intro J
  rw [checkedRoster_mem,iSup_inf_eq]
  apply iSup_le
  intro i
  let d := i.toOrd.val
  obtain ⟨ψ,hψ,hdψ,hcf,hψκ⟩ := choose_regular hκ i.toOrd.property
  let : NoMaxOrder ψ.ord.ToType := Cardinal.noMaxOrder hψ.aleph0_le
  have hsub := Cardinal.ord_le_ord.2 hψκ
  have protect := Protects.of_cc hψ hdψ (SparseNames.cc_mono cc hcf)
  rw [inf_iSup_eq]
  apply iSup_le
  intro G
  have hfun := functionalGraph_domain_congr A G J (check (ordPreset d))
  have hcov := coversGraph_domain_congr A G J (check (ordPreset d))
  have hrestrict := bankFunctionTruth_mono_codomain
    (J := (check (ordPreset d) : Name (PosetRO P))) (G := G) (checkedOrdinal_sub_of_le hsub)
  have hcof := coverage_forces_cofinalCheckedOrdinal (d := d) hsub G
  refine le_trans ?_ (protect.actualCofinalGraph le_rfl
    (Classical.choice (stage_nonempty_of_regular hψ)) G).le
  exact le_inf ((inf_le_inf_left _ inf_le_left).trans (hfun.trans hrestrict))
    ((inf_le_inf_left _ inf_le_right).trans (hcov.trans hcof))

/-- The literal existential over all alleged collapsing graph names has
value bottom for every ground cardinal at least κ. -/
theorem preserved (hκ : ℵ₀ ≤ κ) (h : #(Index B κ.ord.ToType) = κ) :
    ∀ μ : Cardinal.{u}, κ ≤ μ → (cardinalCollapseTruth μ : B) = ⊥ := by
  intro μ hμ
  apply (coneIso B).injective
  rw [move_collapse,OrderIso.map_bot]
  rcases hμ.eq_or_lt with rfl | hlt
  · exact no_collapse_at hκ (cone_cc hκ h)
  · exact smallForcing_largeCardinalNoCollapse hκ
      ((mk_subtype_le _).trans (size_le hκ h)) hlt

/-- Transport the public singleton theorem without any size hypothesis. -/
theorem one_preserved (B : Type u) [CompleteBooleanAlgebra B] :
    (cardinalCollapseTruth 1 : B) = ⊥ := by
  apply (coneIso B).injective
  rw [move_collapse,OrderIso.map_bot]
  exact cardinalCollapseTruth_one

end IU1631
end

#print axioms IU1631.size_le
#print axioms IU1631.power_of_antichain
#print axioms IU1631.width
#print axioms IU1631.preserved
#print axioms IU1631.one_preserved

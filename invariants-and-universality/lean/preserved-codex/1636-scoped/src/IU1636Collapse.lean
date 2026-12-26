import UniFSigma1633

/-! Cardinal preservation for the actual W-name semantics of §16.3.3.
A partial graph from any shorter ordinal has only countably many
possible images at each point on its Boolean region of functionality. -/
namespace IU.Model1636
open Cardinal EastonBV EastonBV.Name

private theorem support_le_aleph0 {B X : Type} [CompleteBooleanAlgebra B]
    (hc : IU1631.CCC B) (f : X → B) (hd : ∀ x y, x ≠ y → Disjoint (f x) (f y)) :
    #{x | f x ≠ ⊥} ≤ ℵ₀ := by
  let A := {x | f x ≠ ⊥}
  let v (x : A) := f x.val
  have hinj : Function.Injective v := by
    intro x y h
    by_contra hn
    have hxy : Disjoint (v x) (v y) := hd _ _ (fun e => hn (Subtype.ext e))
    rw [h] at hxy
    exact y.property (disjoint_self.mp hxy)
  change #A ≤ ℵ₀
  rw [← mk_range_eq v hinj]
  apply le_aleph0_iff_set_countable.mpr
  apply hc
  constructor
  · rintro ⟨x, hx⟩
    exact x.property hx
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact hd _ _ (fun e => h (congrArg f e))

private theorem ccc_short_graph {B : Type} [CompleteBooleanAlgebra B]
    (hc : IU1631.CCC B) (μ : Cardinal.{0}) (hμ : ℵ₀ < μ)
    (d : Ordinal.{0}) (hd : d < μ.ord) (G : Name B) :
    SetFormula.bankFunctionTruth (check (ordPreset μ.ord)) (check (ordPreset d)) G ⊓
      SetFormula.bankCoverageTruth (check (ordPreset μ.ord)) (check (ordPreset d)) G ≤ ⊥ := by
  let c := SetFormula.bankFunctionTruth (check (ordPreset μ.ord)) (check (ordPreset d)) G
  let S (i : d.ToType) := {y : μ.ord.ToType | c ⊓ checkedGraphRead d μ.ord G i y ≠ ⊥}
  have hsmall : #(⋃ i, S i) < μ := calc
    #(⋃ i, S i) ≤ sum (fun i => #(S i)) := mk_iUnion_le_sum_mk
    _ ≤ sum (fun _ : d.ToType => ℵ₀) := sum_le_sum _ _ fun i =>
      support_le_aleph0 hc _ (checkedGraphRead_disjoint d μ.ord G c le_rfl i)
    _ = #d.ToType * ℵ₀ := by rw [sum_const, lift_id, lift_id]
    _ < μ := Cardinal.mul_lt_of_lt hμ.le ((mk_toType d).trans_lt (lt_ord.mp hd)) hμ
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ⋃ i, S i := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, mk_univ, mk_ord_toType] at hsmall
    exact lt_irrefl _ hsmall
  let z : Name B := check (ordLabel μ.ord y)
  have h := iInf_le (fun a : Name B => mem a (check (ordPreset μ.ord)) ⇨
    ⨆ i : Name B, mem i (check (ordPreset d)) ⊓ mem (pair i a) G) z
  rw [show mem z (check (ordPreset μ.ord)) = ⊤ from checkedRoster_mem_at _ y, top_himp] at h
  change _ ≤ allNameSome (check (ordPreset d)) (fun i => mem (pair i z) G) at h
  rw [allNameSome_checkOrdinal _ _ (predicate_graph G z)] at h
  refine (inf_le_inf_left c h).trans ?_
  rw [inf_iSup_eq]
  apply iSup_le
  intro i
  by_contra hn
  exact hy (Set.mem_iUnion.mpr ⟨i, fun he => hn (le_of_eq he)⟩)

/-- No name for a smaller ordinal and no name for a functional graph
can witness a collapse, including at ℵ₁ or a singular uncountable cardinal. -/
theorem ccc_cardinals {B : Type} [CompleteBooleanAlgebra B] [Nontrivial B]
    (hc : IU1631.CCC B) (μ : Cardinal.{0}) (hμ : ℵ₀ < μ) :
    (cardinalCollapseTruth μ : B) = ⊥ := by
  let A : Name B := check (ordPreset μ.ord)
  apply bot_unique
  apply iSup_le
  intro J
  rw [checkedRoster_mem, iSup_inf_eq]
  apply iSup_le
  intro i
  let d := i.toOrd.val
  rw [inf_iSup_eq]
  apply iSup_le
  intro G
  refine le_trans ?_ (ccc_short_graph hc μ hμ d i.toOrd.property G)
  exact le_inf ((inf_le_inf_left _ inf_le_left).trans
      (functionalGraph_domain_congr A G J (check (ordPreset d))))
    ((inf_le_inf_left _ inf_le_right).trans
      (coversGraph_domain_congr A G J (check (ordPreset d))))

#print axioms ccc_cardinals
end IU.Model1636

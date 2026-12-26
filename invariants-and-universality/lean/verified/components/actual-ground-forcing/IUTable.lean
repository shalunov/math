import IUDecisions

set_option autoImplicit false

namespace IUActualGroundForcing

open ZFSet

universe u

variable {M : ZFSet.{u}} (P : InternalForcing M) (τ : ZFSet.{u})

theorem groundMembershipTable_subset :
    groundMembershipTable P τ ⊆ prod P.carrier P.carrier := by
  intro z hz
  obtain ⟨p, hp, q, hq, rfl, _⟩ := mem_pairSep.mp hz
  exact pair_mem_prod.mpr ⟨hp, hq⟩

theorem mem_groundMembershipTable (p q : P.Conditions) :
    pair p.val q.val ∈ groundMembershipTable P τ ↔
      AtomicForcesMem P q (checkName P p.val) τ := by
  rw [groundMembershipTable, mem_pairSep]
  constructor
  · rintro ⟨a, _, b, _, he, _, hf⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp he
    exact hf
  · exact fun hf => ⟨_, p.property, _, q.property, rfl, q.property, hf⟩

/-- One formula of the ground membership structure. The parameters include a
graph `F` of the check-name recursion and the internal forcing codes `C,O`. -/
def TableFormula (M C O F τ z : ZFSet.{u}) : Prop :=
  ∃ p ∈ C, ∃ q ∈ C, z = pair p q ∧
    ∃ w ∈ M, pair p w ∈ F ∧ DecisionFormula.Member M C O q w τ

structure TableFragment (M : ZFSet.{u}) : Prop extends DecisionFragment M where
  sepTable : ∀ S ∈ M, ∀ C ∈ M, ∀ O ∈ M, ∀ F ∈ M, ∀ τ ∈ M,
    DecisionFormula.Separate M S (TableFormula M C O F τ)

/-- The value selected by the graph on a condition is its actual check name.
This proves absoluteness of the table formula for every set `z`. -/
theorem tableFormula_iff (B : EqFragment M) (hτ : τ ∈ M) {F : ZFSet.{u}}
    (hF : CheckFormula.Covers M P.carrier P.carrier F) (z : ZFSet.{u}) :
    TableFormula M P.carrier P.orderCode F τ z ↔ z ∈ groundMembershipTable P τ := by
  have hc := CheckFormula.correct P B.toGroundBase hF.1
  have hd := (CheckFormula.entry P hc (CheckFormula.canonical P B.toGroundBase hF)).2.2
  constructor
  · rintro ⟨p, hp, q, hq, rfl, w, hw, hgraph, hm⟩
    have he := CheckFormula.value_eq P B.toGroundBase hF.1 hgraph
    subst w
    exact (mem_groundMembershipTable P τ ⟨p, hp⟩ ⟨q, hq⟩).mpr
      ((DecisionFormula.member_iff P B ⟨q, hq⟩ hw hτ).mp hm)
  · intro hz
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod.mp (groundMembershipTable_subset P τ hz)
    have hw := (CheckFormula.entry P hc (hd p hp)).2.1
    exact ⟨p, hp, q, hq, rfl, _, hw, hd p hp,
      (DecisionFormula.member_iff P B ⟨q, hq⟩ hw hτ).mpr
        ((mem_groundMembershipTable P τ ⟨p, hp⟩ ⟨q, hq⟩).mp hz)⟩

/-- Use the graph at the root `P.carrier`, so a single application of
Separation to `P.carrier × P.carrier` supplies the whole ground table. -/
theorem groundMembershipTable_mem (B : TableFragment M) {τ : ZFSet.{u}} (hτ : τ ∈ M) :
    groundMembershipTable P τ ∈ M := by
  obtain ⟨F, hF, hc⟩ := checkGraph P B.toCheckFragment P.carrier_mem
  have hprod := B.prod P.carrier_mem P.carrier_mem
  obtain ⟨D, hD, hd⟩ := B.sepTable _ hprod _ P.carrier_mem _ P.order_mem F hF τ hτ
  suffices D = groundMembershipTable P τ by rwa [← this]
  refine ZFSet.ext fun z => ?_
  rw [← tableFormula_iff P τ B.toEqFragment hτ hc z]
  constructor
  · exact fun hz => ((hd z (P.down hD hz)).mp hz).2
  · intro hz
    have hsub := groundMembershipTable_subset P τ
      ((tableFormula_iff P τ B.toEqFragment hτ hc z).mp hz)
    exact (hd z (P.down hprod hsub)).mpr ⟨hsub, hz⟩

end IUActualGroundForcing

import NewStageList1639
import ThreeMinima1639

/-! §16.3.9 in the Cohen completion over the intermediate universe. All named comparisons use one and the same Boolean algebra. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
open IU.Root IU1638

def NamedStatement (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁) : Prop :=
  let B := AddRO (ℵ_ 3 : Cardinal.{u})
  Nontrivial B ∧
  (∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : B) = ⊥) ∧
  (ℵ_ 2 : Cardinal.{u}) < ℵ_ 3 ∧ ExactPower B NatKey.{u} (ℵ_ 3) ∧
  ExactPower B (Slot (ℵ₁ : Cardinal.{u})) (ℵ_ 4) ∧
  ExactPower B (Slot (ℵ_ 2 : Cardinal.{u})) (ℵ_ 4) ∧
  (∀ A : Name B, ∃ i, clubTruth (coeff (IntervalOrdinal (ℵ_ 2)) A) ≤
    ⨅ x, coeff (IntervalOrdinal (ℵ_ 2)) A (L.ladder i x)) ∧
  WleastTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 (ℵ_ 3) = ⊤ ∧
  (∀ p : B, ⊥ < p → WU p 2 (ℵ_ 2) (ℵ_ 2) 2 = ℵ_ 3 ∧
    ∀ τ, p ≤ WfamilyTruth B 2 (ℵ_ 2) (ℵ_ 2) 2 τ ↔ ℵ_ 3 ≤ τ) ∧
  ThreeTruth (ℵ_ 2) (ℵ_ 3) (ℵ_ 4) B ∧ Prices (ℵ_ 2) (ℵ_ 3) (ℵ_ 4) B

def StageStatement : Prop :=
  let κ := (ℵ_ 2 : Cardinal.{u})
  HypothesisA κ ∧ κ ^ ℵ₀ = κ ∧ (ℵ_ 3 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3 ∧
  (ℵ_ 4 : Cardinal.{u}) ^ κ = ℵ_ 4 ∧ IU1637.cover (ℵ_ 3) κ κ = ℵ_ 3 ∧
  (∀ i : Stage κ, ∃ D : Name (AddStage i),
    (square κ).coversTruth κ (1 : Cardinal.{u}).ord D = ⊤) ∧
  ∀ R : ℕ → AddFull κ, StageList κ R

theorem stage_statement (h : HypothesisA (ℵ_ 2 : Cardinal.{u}))
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4) : StageStatement.{u} := by
  have hk := second_regular.{u}.1
  have hs := successor_power hk h.1
  have hc := ground_cover hk
  rw [succ_two] at hs hc
  refine ⟨h,h.1,hs,theta_power hk hq,hc,fun i => ?_,stage_list hk h⟩
  let : Nontrivial (AddStage i) := stage_nontrivial i
  exact (stage_decoder (B := AddStage i) hk h (stage_density hk i) (stage_ccc i)).2

theorem named_three_levels (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ ℵ₁ = ℵ_ 4)
    (hq : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph))
    (L : IntervalLadderSystem (ℵ_ 2 : Cardinal.{u}) ℵ₁) :
    StageStatement.{u} ∧ NamedStatement L := by
  obtain ⟨nt,card,real,one,two,lad,bin,lists,cmp,sets⟩ := cohen_comparisons ch hp hq G hg L
  have h := prepared ch G hg
  have hk := aleph0_lt_aleph_one.trans first_lt_second.{u}
  have h34 : Order.succ (ℵ_ 2 : Cardinal.{u}) < ℵ_ 4 := by
    rw [succ_two,← succ_three]
    exact Order.lt_succ _
  have cc : (cardinalCollapseTruth (Order.succ (ℵ_ 2 : Cardinal.{u})) :
      AddFull (ℵ_ 2 : Cardinal.{u})) = ⊥ := by
    unfold AddFull
    rw [succ_two]
    exact card _ (hk.le.trans second_lt_third.le)
  have middle := middle_truth hk h cc
  have cp : Comparisons (ℵ_ 2) (ℵ_ 4) (AddFull (ℵ_ 2 : Cardinal.{u})) := by
    unfold AddFull
    rw [succ_two]
    exact cmp
  have pr := prices hk h cp
  unfold AddFull at middle pr
  rw [succ_two] at middle pr
  have wt := whole_truth hk.le h34 sets
  rw [succ_two] at wt
  exact ⟨stage_statement h hq,nt,card,second_lt_third,real,one,two,lad,bin,lists,
    wt middle,pr⟩

end IU1639.NamedGroup.Middle
